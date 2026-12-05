---
id: lesson.grp.extensions.derivations-and-schur-zassenhaus
title: Complements up to conjugacy, the first cohomology group, and Schur–Zassenhaus by averaging
cluster: grp.extensions
state: draft
assumes:
  - id: grp.extensions.extension
    reason: Every theorem is about an extension 1 → A → G → Q → 1 with kernel A and quotient Q; the proof of central-coprime-is-direct concludes an equivalence of extensions in the sense defined there.
  - id: grp.extensions.outer-action
    reason: Item 4 gives the action of Q on an abelian kernel by conjugation by lifts, x·a with ι(x·a) = g ι(a) g^{-1}; it is the module in every statement, and Proof A of the Schur–Zassenhaus theorem uses it to make A a Q-module.
  - id: grp.extensions.two-cocycle
    reason: Q-modules, normalised cochains C^1, cocycles Z^2, coboundaries B^2, the coboundary map d and H^2 are taken from there; the definition of a derivation is compared with dc = 0, and the theorem that |Q| kills cohomology has an H^2 half.
  - id: grp.extensions.section
    reason: The theorem on complements describes every section as x ↦ ι(c(x)) σ(x); Proof B of the Schur–Zassenhaus theorem works with transversals, the images of sections, and item 3 of Proof A uses that a complement meets each coset once.
  - id: grp.extensions.split-extension
    reason: The theorem on complements is stated for a split extension with a chosen homomorphic section σ, whose image σ(Q) is the base complement K_0.
  - id: grp.extensions.split-iff-complement
    reason: The proof of the theorem on complements passes from homomorphic sections to complements through the bijection s ↦ s(Q); Proof A of the Schur–Zassenhaus theorem turns its homomorphic section into a complement in the same way.
  - id: grp.extensions.factor-set
    reason: Proof A of the Schur–Zassenhaus theorem takes the factor set of a normalised section (item 1) and corrects the section by a cochain, which adds its coboundary (item 2).
  - id: grp.extensions.h2-of-cyclic
    reason: The theorem on H^1 of a cyclic group uses the norm N defined there; the solution of Exercise 11 computes H^2 with it, and the remark after the theorem that |Q| kills cohomology uses H^2 = A^Q / N(A) for the trivial action of C_2 on Z and for its action on Q/Z by sign.
  - id: grp.extensions.group-from-cocycle
    reason: The solution of Exercise 11 uses that every normalised 2-cocycle is the factor set of an extension with the given action, to reduce H^2 = 0 to the splitting of every extension.
  - id: grp.extensions.split-iff-class-zero
    reason: The solution of Exercise 11 uses that a split extension has class 0 in H^2, for Q = Z and for S_3 acting on the sum-zero vectors of F_3^3.
  - id: grp.extensions.free-quotient-splits
    reason: The solution of Exercise 11 uses that every extension with quotient Z splits, so that H^2(Z, Z/2) = 0.
  - id: grp.extensions.central-extension
    reason: The theorem on central extensions of coprime orders is about central extensions, whose action is trivial (item 1 there); the solution of Exercise 12 uses item 3, that a group is a central extension of its centre.
  - id: grp.extensions.retraction-gives-direct-product
    reason: Both proofs of central-coprime-is-direct end with it, (c) ⇒ (b) in Proof A and (a) ⇒ (b) in Proof B.
  - id: grp.extensions.transfer-into-central-subgroup
    reason: Proof B of central-coprime-is-direct only, which is off the default route because the transfer comes in the next lesson; Proof A does not use it.
  - id: grp.products.complement
    reason: A complement of a normal subgroup A is a subgroup K with A ∩ K = {e} and AK = G; every theorem of the lesson is about complements.
  - id: grp.products.semidirect-product
    reason: The theorem on complements is read in A ⋊ Q, with product (a, x)(b, y) = (a + x·b, xy), where the complements are graphs of derivations; the examples and Exercises 11, 13 and 14 build semidirect products.
  - id: grp.cosets.lagrange
    reason: Item 3 of the Schur–Zassenhaus theorem and the solutions of Exercises 4, 7 and 13 bound the order of an intersection by two coprime numbers; the theorem that |Q| kills cohomology uses that m·a = 0 in an abelian group of order m.
  - id: grp.cosets.product-formula
    reason: Item 3 of the Schur–Zassenhaus theorem and the solutions of Exercises 7 and 10 compute |AK| = |A||K| / |A ∩ K|.
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 10 counts the conjugates of a complement as the index of its normaliser.
  - id: grp.actions.stabilisers-conjugate
    reason: Proof B of the Schur–Zassenhaus theorem uses that stabilisers of two points of one orbit are conjugate, by the element carrying one point to the other; the solution of Exercise 4 uses it to show that the four point stabilisers of S_4 are conjugate.
  - id: grp.homs.first-isomorphism
    reason: The definition of a derivation identifies B^1 with A / A^Q, and the theorem on cyclic groups identifies H^1 with ker N / (1 − t)A, each as the image of a homomorphism.
  - id: grp.homs.aut-of-cyclic
    reason: The solutions of Exercises 5 and 13 list the actions on a cyclic group of order 3 or 5 through Aut(C_3) ≅ C_2 and Aut(C_5) ≅ C_4.
  - id: grp.solvable.hall-subgroup
    reason: The Schur–Zassenhaus theorem is stated for an abelian normal Hall subgroup, a normal subgroup whose order is prime to its index; the false statement on Hall subgroups uses the definition for a subgroup that is not normal.
  - id: grp.solvable.schur-zassenhaus
    reason: No proof here uses it. The remarks after the theorem and the Connections compare the abelian case proved here with the general theorem, and the false statement on Hall subgroups contrasts the normal case with the case that is not normal.
  - id: grp.solvable.hall-existence
    reason: The false statement on Hall subgroups shows that A_5 is the least witness by giving every Hall subgroup of a solvable group a complement, a Hall subgroup for the complementary primes.
  - id: grp.solvable.order-below-60-solvable
    reason: The same least-witness argument needs every group of order below 60 to be solvable.
  - id: grp.permutations.an-simple
    reason: The false statement on Hall subgroups uses that A_5 is simple to rule out a subgroup of order 15.
  - id: grp.actions.n-factorial
    reason: The same false statement maps A_5 to S_4 by its action on the cosets of a subgroup of index 4.
  - id: grp.zoo.dn
    reason: The opening pair, the solution of Exercise 1 and the solution of Exercise 13 compute in the dihedral groups D_n of order 2n with rotation r and reflection s, s r s^{-1} = r^{-1}.
  - id: grp.zoo.infinite-dihedral
    reason: The solution of Exercise 11 identifies Z ⋊ C_2 with the sign action as the infinite dihedral group.
  - id: grp.sylow.counting
    reason: The solution of Exercise 13 shows that a group of order 20 has a normal Sylow 5-subgroup.
  - id: grp.classification.order-12
    reason: Exercise 5 takes from it the list of the groups of order 12 that have a normal subgroup of order 3.
  - id: grp.products.centre-of-product
    reason: The solution of Exercise 12 computes the centre of a direct product factor by factor.
  - id: grp.classification.order-up-to-7
    reason: The false statement on the converse of the Schur–Zassenhaus theorem shows that D_4 is the least witness by running through the groups of order below 8.
  - id: grp.classification.order-8
    reason: The solution of Exercise 14 tells D_4 from Q_8 among the non-abelian groups of order 8 by their numbers of elements of order 2.
  - id: grp.pgroups.order-p-cubed
    reason: The solution of Exercise 14 places the group it finds among the groups of order p^3.
  - id: grp.zoo.heisenberg-p
    reason: The solution of Exercise 14 identifies the group for odd p with the Heisenberg group of unitriangular matrices over F_p.
  - id: grp.zoo.f20
    reason: The solution of Exercise 13 names the faithful semidirect product C_5 ⋊ C_4 as the Frobenius group of order 20.
  - id: grp.sylow.normal-iff-unique
    reason: The solution of Exercise 5 uses that a normal Sylow 3-subgroup is the only subgroup of order 3.
techniques: [tech.average-over-the-group, tech.choose-a-section-and-measure-its-failure, tech.split-with-a-section, tech.build-a-set-to-act-on, tech.let-the-group-act, tech.bezout-on-exponents, tech.squeeze-by-coprime-divisibility, tech.act-on-normal-subgroup-by-automorphisms, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.tabulate-and-guess, tech.pair-off-with-an-involution]
connections:
  - from: grp.extensions.schur-zassenhaus-abelian-kernel
    rel: specialises
    to: grp.solvable.schur-zassenhaus
    reason: It is the case of an abelian normal Hall subgroup, with conjugacy of complements added; the general existence proof reduces to this case by induction and the Frattini argument.
  - from: grp.extensions.schur-zassenhaus-abelian-kernel
    rel: equivalent-to
    to: grp.solvable.schur-zassenhaus-abelian-case
    reason: The two ids name the same statement (an abelian normal Hall subgroup has a complement, and all its complements are conjugate), planned in two clusters with the same two proofs; the duplication is reported for the orchestrating session to resolve.
  - from: grp.extensions.complements-and-h1
    rel: uses
    to: grp.extensions.split-iff-complement
    reason: Complements correspond to homomorphic sections by s ↦ s(Q), and the theorem finds the homomorphic sections among the sections x ↦ ι(c(x)) σ(x).
  - from: grp.extensions.h1-of-cyclic
    rel: same-idea-as
    to: grp.extensions.h2-of-cyclic
    reason: Both come from the two homomorphisms N and 1 − t of A; H^1 is ker N modulo the image of 1 − t, and H^2 is the kernel of 1 − t (that is A^Q) modulo the image of N, so the roles of kernel and image are exchanged.
  - from: grp.extensions.schur-zassenhaus-abelian-kernel
    rel: uses
    to: grp.extensions.order-kills-cohomology
    reason: Proof A gets existence from H^2 = 0 and conjugacy from H^1 = 0, both by the theorem that |Q| kills cohomology when multiplication by |Q| is bijective on A.
  - from: grp.extensions.central-coprime-is-direct
    rel: uses
    to: grp.extensions.schur-zassenhaus-abelian-kernel
    reason: Proof A takes the complement from the Schur–Zassenhaus theorem and shows it is normal because the kernel is central.
  - from: grp.extensions.central-coprime-is-direct
    rel: uses
    to: grp.extensions.transfer-into-central-subgroup
    reason: Proof B builds a retraction from the transfer g ↦ g^n into the central kernel, inverting its restriction to the kernel, a ↦ na, by coprimality.
checks:
  scripts: [checks/derivations_and_schur_zassenhaus.py]
  attack: {date: 2026-12-05, objections: 12, open: 0, note: "two rounds: round 1 read the whole lesson (8 objections); round 2 read the units changed after round 1 (Exercises 1, 4, 9 and 11, order-kills-cohomology, Proofs A and B of Schur-Zassenhaus, the example in A_4, the Techniques paragraph on pairing off; the front matter for context) (4 objections); the units changed after round 2 were not re-attacked"}
---

# Complements up to conjugacy, the first cohomology group, and Schur–Zassenhaus by averaging

Throughout, $Q$ is a group with identity $e$, and $A$ is a $Q$-module ([[grp.extensions.two-cocycle]]): an abelian group, written additively with zero $0$, on which $Q$ acts by automorphisms, $a \mapsto x \cdot a$. Its *fixed points* are $A^Q = \lbrace a \in A : x \cdot a = a \text{ for all } x \in Q \rbrace$, a subgroup of $A$. An extension of $A$ by $Q$ is written $1 \to A \xrightarrow{\iota} G \xrightarrow{\pi} Q \to 1$, with kernel $A$ and quotient $Q$ ([[grp.extensions.extension]]); some books call the same thing an extension of $Q$ by $A$. The middle group $G$ is written multiplicatively, and the *action* of the extension is given by $\iota(x \cdot a) = g\, \iota(a)\, g^{-1}$ for any $g \in G$ with $\pi(g) = x$ (item 4 of [[grp.extensions.outer-action]]). In particular, for a section $s$,

$$s(x)\, \iota(b) = \iota(x \cdot b)\, s(x) \qquad \text{for all } x \in Q,\ b \in A . \qquad (\dagger)$$

As in [[lesson.grp.extensions.factor-sets]], the steps of the proofs in the Proofs section write $\iota$; elsewhere an element $a \in A$ sometimes stands for $\iota(a)$, and $\iota(A)$ for $A$. The letter $d$ has two uses, as in [[lesson.grp.extensions.factor-sets]]: written alone or before a cochain, as in $dc$, it is the coboundary map of [[grp.extensions.two-cocycle]]; written with an argument or a subscript, as in $d(x)$, $d'$ or $d_a$, it is a derivation. A *complement* of a normal subgroup $N$ of $G$ is a subgroup $K$ with $N \cap K = \lbrace e \rbrace$ and $NK = G$ ([[grp.products.complement]]). The semidirect product $A \rtimes Q$ is the set $A \times Q$ with $(a, x)(b, y) = (a + x \cdot b,\ xy)$ ([[grp.products.semidirect-product]]); it is an extension of $A$ by $Q$ through $a \mapsto (a, e)$ and $(a, x) \mapsto x$, with the given action, and $x \mapsto (0, x)$ is a homomorphic section.

The lesson answers two questions about a split extension with abelian kernel: how many complements does the kernel have, and which of them are conjugate? The answer is a group, $H^1$, built like $H^2$ one degree lower. Then it shows that $H^1$ and $H^2$ vanish when $|Q|$ is invertible on $A$, by averaging over $Q$, and so proves the Schur–Zassenhaus theorem for an abelian kernel.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-reflections-in-d3-and-d4 check=attacked,script -->
**The reflections of a triangle and of a square.**

In the dihedral group $D_n$ of order $2n$ ([[grp.zoo.dn]]), let $r$ be the rotation through a turn of $1/n$ and $s$ a reflection. Then $s r s^{-1} = r^{-1}$, so $s r^j = r^{-j} s$ for every integer $j$, and the elements of $D_n$ are $r^i$ and $r^i s$ for $i \in \mathbb{Z}/n$. Each $r^i s$ is a reflection, of order $2$: $(r^i s)(r^i s) = r^i r^{-i} s s = e$. The rotations $R = \langle r \rangle$ form a normal subgroup of index $2$. A complement of $R$ is a subgroup of order $2$ outside $R$, and every element outside $R$ is some $r^i s$, so the complements of $R$ are the $n$ subgroups $\langle r^i s \rangle = \lbrace e, r^i s \rbrace$, one for each $i \in \mathbb{Z}/n$.

Conjugating by a rotation $r^j$:

$$r^j\, (r^i s)\, r^{-j} = r^{i + j}\, s\, r^{-j} = r^{i + j}\, r^{j}\, s = r^{i + 2j} s .$$

Conjugating by a reflection $r^j s$, which is its own inverse, and using $s r^i s = r^{-i}$:

$$(r^j s)\, (r^i s)\, (r^j s)^{-1} = r^j\, (s r^i s)\, r^j s = r^{j - i + j} s = r^{2j - i} s .$$

*Case 1: the triangle, $n = 3$.* The three complements $\langle s \rangle$, $\langle r s \rangle$, $\langle r^2 s \rangle$. Conjugating $\langle s \rangle$ by $e$, $r$, $r^2$ gives $\langle s \rangle$, $\langle r^2 s \rangle$, $\langle r^4 s \rangle = \langle r s \rangle$. So all three complements are conjugate: one class.

*Case 2: the square, $n = 4$.* The four complements $\langle r^i s \rangle$, $i \in \mathbb{Z}/4$. Conjugation by $r^j$ sends $i$ to $i + 2j$ and conjugation by $r^j s$ sends $i$ to $2j - i$; both keep the parity of $i$. So there are two classes, $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$ (the reflections in the two diagonals, if $s$ is one of them) and $\lbrace \langle r s \rangle, \langle r^3 s \rangle \rbrace$.

**Prompt.** In both cases the complements are labelled by the elements $i$ of the kernel $\mathbb{Z}/n$. What does conjugation do to the label, and what decides how many classes there are? Is conjugating by a reflection ever needed to reach a complement that conjugating by rotations does not reach?

<details>
<summary>What the two cases share</summary>

Write the kernel additively, $\mathbb{Z}/n$, with $r^a$ written $a$. The quotient $D_n / R = \lbrace e, t \rbrace$ acts on it by $t \cdot a = -a$, since $s r^a s^{-1} = r^{-a}$. The complement $\langle r^i s \rangle$ is $\lbrace (0, e), (i, t) \rbrace$ in the notation of $\mathbb{Z}/n \rtimes C_2$: a function $d$ from the quotient to the kernel with $d(e) = 0$ and $d(t) = i$. Conjugating by the rotation $a$ changes $d(t) = i$ to $i + 2a = i + (a - t \cdot a)$. So the classes are the labels modulo the subgroup $2(\mathbb{Z}/n)$ of doubles: one class for $n = 3$, where every label is a double ($1 = 2 \cdot 2$), and two for $n = 4$, where the doubles are the even labels. Exercise 1 does every $n$.

Reflections are never needed. Every element of $D_n$ is a rotation times an element of the complement being conjugated, and an element of a subgroup conjugates the subgroup to itself; indeed $2j - i = i + 2(j - i)$, so conjugating $\langle r^i s \rangle$ by $r^j s$ has the same effect as conjugating by $r^{j - i}$. So the classes of complements are the orbits of the kernel alone, acting on labels by $i \mapsto i + (a - t \cdot a)$. The functions $d$ are the *derivations* of this lesson, the shifts $a - t \cdot a$ are the *principal* ones, and the number of classes is the order of the quotient group $H^1$.

</details>

## Statements

<!-- unit: kind=definition id=grp.extensions.derivation check=attacked -->
**Definition and proposition (derivations, $Z^1$, $B^1$ and $H^1$).** Let $A$ be a $Q$-module.

1. A *derivation*, also called a *crossed homomorphism* or a *$1$-cocycle*, is a function $d : Q \to A$ with

   $$d(xy) = d(x) + x \cdot d(y) \qquad \text{for all } x, y \in Q .$$

   The derivations form a subgroup $Z^1(Q, A)$ of the group of all functions $Q \to A$ under pointwise addition. Every derivation has $d(e) = 0$ and $d(x^{-1}) = -x^{-1} \cdot d(x)$. In the notation of [[grp.extensions.two-cocycle]], the derivations are exactly the normalised $1$-cochains $c$ with $dc = 0$: $Z^1(Q, A)$ is the kernel of the coboundary map $d : C^1(Q, A) \to Z^2(Q, A)$.
2. For $a \in A$, the function $d_a(x) = a - x \cdot a$ is a derivation, the *principal derivation* of $a$. The map $a \mapsto d_a$ is a homomorphism $A \to Z^1(Q, A)$ with kernel $A^Q$. Its image $B^1(Q, A)$ is the group of principal derivations, and $B^1(Q, A) \cong A / A^Q$.
3. The *first cohomology group* is $H^1(Q, A) = Z^1(Q, A) / B^1(Q, A)$. Two derivations in the same coset are *cohomologous*; the coset of $d$ is its class $[d]$. If $Q$ and $A$ are finite, $|Z^1(Q, A)| = |H^1(Q, A)| \cdot [A : A^Q]$.
4. For the trivial action ($x \cdot a = a$ for all $x$, $a$), the derivations are the homomorphisms $Q \to A$, every principal derivation is $0$, and $H^1(Q, A) = Z^1(Q, A) = \operatorname{Hom}(Q, A)$.

Like $H^2$, the group $H^1$ depends on the action, which the notation hides.

<!-- unit: kind=theorem id=grp.extensions.complements-and-h1 check=attacked -->
**Theorem (complements and $H^1$).** Let $E = (G, \iota, \pi)$ be an extension of an abelian group $A$ by $Q$, made a $Q$-module by the action of $E$. Suppose $E$ splits, and fix a homomorphic section $\sigma$ ([[grp.extensions.split-extension]]), whose image $K_0 = \sigma(Q)$ is a complement of $\iota(A)$.

1. For a function $c : Q \to A$, put $\sigma_c(x) = \iota(c(x))\, \sigma(x)$. Every section of $E$ is $\sigma_c$ for exactly one $c$, and $\sigma_c$ is a homomorphism if and only if $c$ is a derivation.
2. For each derivation $d$, the set $K_d = \lbrace \iota(d(x))\, \sigma(x) : x \in Q \rbrace$ is a complement of $\iota(A)$, and every complement of $\iota(A)$ is $K_d$ for exactly one $d \in Z^1(Q, A)$. So $d \mapsto K_d$ is a bijection from $Z^1(Q, A)$ onto the set of complements of $\iota(A)$.
3. For $a \in A$ and $d \in Z^1(Q, A)$: $\ \iota(a)\, K_d\, \iota(a)^{-1} = K_{d + d_a}$.
4. For derivations $d, d'$ the following are equivalent: (a) $K_{d'} = g K_d g^{-1}$ for some $g \in G$; (b) $K_{d'} = \iota(a) K_d \iota(a)^{-1}$ for some $a \in A$; (c) $d' - d \in B^1(Q, A)$.
5. So $K_d \mapsto [d]$ is a well-defined bijection from the set of conjugacy classes of complements of $\iota(A)$ (under conjugation by $G$) onto $H^1(Q, A)$. The class of $K_d$ is $\lbrace K_{d + b} : b \in B^1(Q, A) \rbrace$, with $|B^1(Q, A)|$ members, and there are $|Z^1(Q, A)|$ complements in all.

In $A \rtimes Q$ with $\sigma(x) = (0, x)$, the complement $K_d = \lbrace (d(x), x) : x \in Q \rbrace$ is the graph of $d$. The number of complements is $|Z^1|$, not $|H^1|$ ([[grp.extensions.false-h1-counts-complements]]).

<!-- unit: kind=theorem id=grp.extensions.h1-of-cyclic check=attacked -->
**Theorem ($H^1$ of a finite cyclic group).** Let $Q = \langle t \rangle$ be cyclic of finite order $n$ and $A$ a $Q$-module. As in [[grp.extensions.h2-of-cyclic]], let $N(a) = a + t \cdot a + \cdots + t^{n-1} \cdot a$, and write $(1 - t)A = \lbrace a - t \cdot a : a \in A \rbrace$. Both $N$ and $a \mapsto a - t \cdot a$ are homomorphisms $A \to A$.

1. Every derivation $d$ satisfies $d(t^k) = d(t) + t \cdot d(t) + \cdots + t^{k-1} \cdot d(t)$ for every $k \ge 0$, and $N(d(t)) = 0$.
2. The map $d \mapsto d(t)$ is an isomorphism from $Z^1(Q, A)$ onto $\ker N$, and it carries $B^1(Q, A)$ onto $(1 - t)A$. In particular $(1 - t)A \le \ker N$.
3. Hence $H^1(Q, A) \cong \ker N / (1 - t)A$.

For the trivial action, $N(a) = na$ and $(1 - t)A = 0$, so $H^1(C_n, A) \cong \lbrace a \in A : na = 0 \rbrace$.

<!-- unit: kind=theorem id=grp.extensions.order-kills-cohomology check=attacked -->
**Theorem ($|Q|$ kills cohomology).** Let $Q$ be finite of order $n$ and $A$ a $Q$-module.

1. For every derivation $d$, $\ n \cdot d = d_a$ with $a = \sum_{y \in Q} d(y)$. So $n \cdot H^1(Q, A) = 0$.
2. For every normalised $2$-cocycle $f$, $\ n \cdot f = dc$ with $c(x) = \sum_{z \in Q} f(x, z)$, which is a normalised $1$-cochain. So $n \cdot H^2(Q, A) = 0$.
3. If multiplication by $n$, $a \mapsto na$, is a bijection of $A$, then $H^1(Q, A) = 0$ and $H^2(Q, A) = 0$. Explicitly, $d = d_{a'}$ where $n a' = \sum_y d(y)$, and $f = dc'$ where $n\, c'(x) = \sum_z f(x, z)$.
4. Multiplication by $n$ is a bijection of $A$ whenever $A$ is finite of order prime to $n$.

Each half of item 3, for $H^1$ and for $H^2$, needs both parts of "bijection": onto, to divide by $n$, and one to one, to cancel $n$. Without one to one, the $H^1$ half fails by [[grp.extensions.false-divisible-kernel-kills-h1]], where $C_2$ has the trivial action on $\mathbb{Q}/\mathbb{Z}$ and multiplication by $2$ is onto. The $H^2$ half fails for the other action of $C_2 = \lbrace e, t \rbrace$ on $A = \mathbb{Q}/\mathbb{Z}$, by sign, $t \cdot a = -a$: multiplication by $2$ is still onto, $A^Q = \lbrace a : 2a = 0 \rbrace = \lbrace 0, 1/2 + \mathbb{Z} \rbrace$ and $N(a) = a - a = 0$, so $H^2 \cong A^Q / N(A) \cong \mathbb{Z}/2$ ([[grp.extensions.h2-of-cyclic]]). Without onto it fails by Exercise 11, where $C_2$ acts on $\mathbb{Z}$ by sign, multiplication by $2$ is one to one, and $H^1 \cong \mathbb{Z}/2$; and for $H^2$, by $\mathbb{Z}$ with the trivial action of $C_2$, where $H^2 \cong A^Q / N(A) = \mathbb{Z}/2\mathbb{Z}$ ([[grp.extensions.h2-of-cyclic]]).

<!-- unit: kind=theorem id=grp.extensions.schur-zassenhaus-abelian-kernel check=attacked -->
**Theorem (Schur–Zassenhaus, abelian kernel).** Let $G$ be a finite group and $A$ an abelian normal subgroup of $G$ whose order is prime to its index: $\gcd(|A|, [G : A]) = 1$, that is, $A$ is an abelian normal Hall subgroup ([[grp.solvable.hall-subgroup]]).

1. $A$ has a complement in $G$.
2. Any two complements of $A$ are conjugate in $G$, and indeed conjugate by an element of $A$.
3. The complements of $A$ are exactly the subgroups of $G$ of order $[G : A]$.

The proofs use all four hypotheses (finite, abelian, normal, coprime), and three of them cannot be dropped from the statement. Without coprimality, a complement can fail to exist ($\lbrace 0, 2 \rbrace$ in $\mathbb{Z}/4$, [[grp.extensions.false-every-extension-splits]]) or complements can fail to be conjugate ([[grp.extensions.false-complements-are-conjugate]]). Without normality, a Hall subgroup can have no complement ([[grp.extensions.false-hall-subgroup-has-complement]]). Without finiteness, where coprimality has to be replaced by something, a finite kernel with a torsion-free quotient can have non-conjugate complements ([[grp.extensions.false-coprime-without-finiteness]]). The hypothesis that $A$ is abelian can be dropped, but not by these proofs: existence for any normal Hall subgroup is [[grp.solvable.schur-zassenhaus]], proved by reducing to the abelian case, and conjugacy needs more ([[grp.solvable.schur-zassenhaus-conjugacy]]). The same statement is planned in the cluster on solvable groups as [[grp.solvable.schur-zassenhaus-abelian-case]].

<!-- unit: kind=theorem id=grp.extensions.central-coprime-is-direct check=attacked -->
**Theorem (a central extension of coprime orders is a direct product).** Let $E = (G, \iota, \pi)$ be a central extension of $A$ by $Q$ ([[grp.extensions.central-extension]]), with $A$ and $Q$ finite and $\gcd(|A|, |Q|) = 1$. Then $\iota(A)$ has exactly one complement $K$ in $G$; $K$ is normal, $G$ is the internal direct product of $\iota(A)$ and $K$, and $E$ is equivalent to the direct-product extension $1 \to A \to A \times Q \to Q \to 1$. In particular $G \cong A \times Q$. The complement is $K = \lbrace g \in G : g^{|Q|} = e \rbrace$.

## Proofs

<!-- unit: kind=proof id=grp.extensions.derivation.proof-check-the-identities of=grp.extensions.derivation check=attacked -->
**Proof of the proposition on derivations.**

*Idea.* Every claim is the derivation identity read at a particular pair of elements, together with the fact that each $x$ acts on $A$ by a homomorphism.

*Item 1.* The zero function is a derivation, since $0 = 0 + x \cdot 0$. If $d$ and $d'$ are derivations then, because $x$ acts additively,

$$(d - d')(xy) = d(x) - d'(x) + x \cdot d(y) - x \cdot d'(y) = (d - d')(x) + x \cdot (d - d')(y),$$

so $d - d'$ is a derivation, and the derivations form a subgroup. At $x = y = e$ the identity reads $d(e) = d(e) + e \cdot d(e) = 2 d(e)$, so $d(e) = 0$. At $(x^{-1}, x)$ it reads $0 = d(e) = d(x^{-1}) + x^{-1} \cdot d(x)$, so $d(x^{-1}) = -x^{-1} \cdot d(x)$. The coboundary of a normalised $1$-cochain $c$ is $(dc)(x, y) = c(x) + x \cdot c(y) - c(xy)$ ([[grp.extensions.two-cocycle]]), so $dc = 0$ says exactly that $c$ satisfies the derivation identity; and a derivation is normalised, as just shown. So $Z^1(Q, A)$ is the kernel of $d$ on $C^1(Q, A)$.

*Item 2.* For $a \in A$,

$$d_a(x) + x \cdot d_a(y) = a - x \cdot a + x \cdot a - x \cdot (y \cdot a) = a - (xy) \cdot a = d_a(xy),$$

using $x \cdot (y \cdot a) = (xy) \cdot a$. So $d_a$ is a derivation. Also $d_{a + b}(x) = a + b - x \cdot a - x \cdot b = d_a(x) + d_b(x)$, so $a \mapsto d_a$ is a homomorphism. Its kernel is the set of $a$ with $a - x \cdot a = 0$ for every $x$, which is $A^Q$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), its image $B^1(Q, A)$ is isomorphic to $A / A^Q$.

*Item 3.* $B^1$ is a subgroup of the abelian group $Z^1$, so the quotient is defined. If $Q$ and $A$ are finite, then $Z^1$ is finite, and Lagrange's theorem ([[grp.cosets.lagrange]]) gives $|Z^1| = |H^1| \cdot |B^1| = |H^1| \cdot [A : A^Q]$.

*Item 4.* For the trivial action the identity reads $d(xy) = d(x) + d(y)$, which says $d$ is a homomorphism, and $d_a(x) = a - a = 0$. So $B^1 = 0$ and $H^1 = Z^1 = \operatorname{Hom}(Q, A)$. $\blacksquare$

*Uses.* [[grp.extensions.two-cocycle]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.complements-and-h1.proof-correct-a-homomorphic-section of=grp.extensions.complements-and-h1 check=attacked -->
**Proof of the theorem on complements.**

*Idea.* Every other section is the fixed homomorphic section $\sigma$ moved by a function $c$ into the kernel. Moving a product $\sigma(x)\sigma(y)$ past a kernel element picks up the action, and the result is a homomorphism exactly when $c$ obeys the derivation identity. Conjugating by a kernel element $a$ moves $c$ by $a - x \cdot a$.

*Item 1.* Each $\sigma_c$ is a section, since $\pi(\iota(c(x))\, \sigma(x)) = \pi(\sigma(x)) = x$, as $\pi \circ \iota$ is trivial. Conversely, let $s$ be a section. For each $x$, both $s(x)$ and $\sigma(x)$ lie over $x$, so $s(x)\, \sigma(x)^{-1} \in \ker \pi = \iota(A)$, and since $\iota$ is injective there is exactly one $c(x) \in A$ with $s(x)\, \sigma(x)^{-1} = \iota(c(x))$, that is, $s = \sigma_c$. Now for $x, y \in Q$,

$$\sigma_c(x)\, \sigma_c(y) = \iota(c(x))\, \sigma(x)\, \iota(c(y))\, \sigma(y) = \iota(c(x))\, \iota(x \cdot c(y))\, \sigma(x)\, \sigma(y) = \iota\big(c(x) + x \cdot c(y)\big)\, \sigma(xy),$$

by $(\dagger)$, then because $\iota$ and $\sigma$ are homomorphisms. And $\sigma_c(xy) = \iota(c(xy))\, \sigma(xy)$. Cancelling $\sigma(xy)$ on the right and using that $\iota$ is injective, $\sigma_c(x)\sigma_c(y) = \sigma_c(xy)$ if and only if $c(xy) = c(x) + x \cdot c(y)$. So $\sigma_c$ is a homomorphism for all pairs exactly when $c$ is a derivation.

*Item 2.* By [[grp.extensions.split-iff-complement]], $s \mapsto s(Q)$ is a bijection from the homomorphic sections of $E$ onto the complements of $\iota(A)$. By item 1, $d \mapsto \sigma_d$ is a bijection from $Z^1(Q, A)$ onto the homomorphic sections (it is onto by item 1, and one to one by the uniqueness of $c$). The composite sends $d$ to $\sigma_d(Q) = K_d$.

*Item 3.* For $x \in Q$, using $(\dagger)$ and that $\iota$ is a homomorphism,

$$\iota(a)\, \iota(d(x))\, \sigma(x)\, \iota(a)^{-1} = \iota\big(a + d(x)\big)\, \sigma(x)\, \iota(-a) = \iota\big(a + d(x)\big)\, \iota(-x \cdot a)\, \sigma(x) = \iota\big(d(x) + d_a(x)\big)\, \sigma(x) .$$

As $x$ runs over $Q$ the left side runs over $\iota(a) K_d \iota(a)^{-1}$ and the right side over $K_{d + d_a}$; and $d + d_a$ is a derivation because $Z^1$ is a group containing $d_a$ (proposition on derivations, items 1 and 2).

*Item 4.* (b) ⇒ (a): take $g = \iota(a)$. (a) ⇒ (b): $K_d$ is a complement, so $G = \iota(A) K_d$ and $g = \iota(a)\, k$ with $a \in A$ and $k \in K_d$. Since $K_d$ is a subgroup containing $k$, $k K_d k^{-1} = K_d$, and so $g K_d g^{-1} = \iota(a)\, K_d\, \iota(a)^{-1}$. (b) ⇔ (c): by item 3, (b) says $K_{d'} = K_{d + d_a}$ for some $a \in A$; by the uniqueness in item 2 this says $d' = d + d_a$ for some $a$, that is, $d' - d \in B^1(Q, A)$.

*Item 5.* By item 2 every complement is $K_d$ for exactly one $d$, and by item 4 the relation "conjugate in $G$" on complements corresponds to the relation "$d' - d \in B^1$" on derivations. So the classes of complements correspond bijectively to the cosets of $B^1$ in $Z^1$, which are the elements of $H^1$. The class of $K_d$ is $\lbrace K_{d + b} : b \in B^1 \rbrace$, and these are distinct for distinct $b$ by item 2. $\blacksquare$

*Uses.* [[grp.extensions.outer-action]] (for $(\dagger)$), [[grp.extensions.split-iff-complement]], [[grp.extensions.derivation]], [[grp.products.complement]].
*Packaging.* Direct; item 4 is a cycle of implications.

<!-- unit: kind=proof id=grp.extensions.h1-of-cyclic.proof-value-at-the-generator of=grp.extensions.h1-of-cyclic check=attacked -->
**Proof of the theorem on cyclic groups.**

*Idea.* A derivation is fixed by its value at the generator, and the single relation $t^n = e$ of $Q$ becomes the single condition $N(d(t)) = 0$. In the semidirect product this is the familiar test for lifting a cyclic group: $\iota(a)\, \sigma(t)$ generates a complement exactly when its $n$-th power, which is $\iota(N(a))$, is the identity.

For $k \ge 0$ and $a \in A$ write $N_k(a) = \sum_{i=0}^{k-1} t^i \cdot a$, so that $N_0(a) = 0$, $N_1(a) = a$ and $N_n = N$. Splitting the sum at $i = j$ and using $t^j \cdot (t^i \cdot a) = t^{j+i} \cdot a$ and additivity of the action,

$$N_{j+k}(a) = N_j(a) + t^j \cdot N_k(a) \qquad \text{for all } j, k \ge 0 . \qquad (1)$$

$N$ and $a \mapsto a - t \cdot a$ are homomorphisms because each $t^i$ acts additively.

*Item 1.* Let $d$ be a derivation and $a = d(t)$. By induction on $k$: $d(t^0) = d(e) = 0 = N_0(a)$ (proposition on derivations, item 1), and if $d(t^k) = N_k(a)$ then $d(t^{k+1}) = d(t \cdot t^k) = d(t) + t \cdot d(t^k) = a + t \cdot N_k(a) = N_{k+1}(a)$ by (1) with $j = 1$. Taking $k = n$, $0 = d(e) = d(t^n) = N(a)$.

*Item 2.* The map $d \mapsto d(t)$ is a homomorphism, since addition of derivations is pointwise. It lands in $\ker N$ by item 1. It is one to one, because by item 1 the value $d(t)$ determines $d(t^k)$ for $0 \le k \le n-1$, which is every element of $Q$. It is onto $\ker N$: given $a$ with $N(a) = 0$, (1) with $j = n$ gives $N_{k+n}(a) = N(a) + t^n \cdot N_k(a) = N_k(a)$, so $N_k(a)$ depends only on $k$ modulo $n$, that is, only on $t^k$. So $d(t^k) = N_k(a)$ ($k \ge 0$) defines a function $d : Q \to A$, and by (1),

$$d(t^j t^k) = N_{j+k}(a) = N_j(a) + t^j \cdot N_k(a) = d(t^j) + t^j \cdot d(t^k)$$

for all $j, k \ge 0$, which covers every pair of elements of $Q$. So $d$ is a derivation, with $d(t) = N_1(a) = a$.

Under this isomorphism the principal derivation $d_b$ goes to $d_b(t) = b - t \cdot b$, so $B^1$ goes onto the set of all $b - t \cdot b$, which is $(1 - t)A$. Since $B^1 \le Z^1$, its image $(1 - t)A$ lies in the image $\ker N$ of $Z^1$.

*Item 3.* Composing the isomorphism of item 2 with the quotient map $\ker N \to \ker N / (1 - t)A$ gives a surjective homomorphism $Z^1 \to \ker N / (1 - t)A$ whose kernel is the preimage of $(1 - t)A$, which is $B^1$ by item 2. The first isomorphism theorem ([[grp.homs.first-isomorphism]]) gives $H^1(Q, A) = Z^1 / B^1 \cong \ker N / (1 - t)A$.

For the trivial action every $t^i \cdot a$ is $a$, so $N(a) = na$ and $a - t \cdot a = 0$. $\blacksquare$

*Uses.* [[grp.extensions.derivation]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct; item 1 by induction on $k$.

<!-- unit: kind=proof id=grp.extensions.order-kills-cohomology.proof-sum-the-cocycle-over-one-variable of=grp.extensions.order-kills-cohomology check=attacked -->
**Proof that $|Q|$ kills cohomology.**

*Idea.* Sum the defining identity over its last variable. Left multiplication by a fixed element permutes $Q$, so the sum of a translate is the sum itself, and what is left says that $n$ times the cocycle is a coboundary.

*Item 1.* Let $d$ be a derivation and $a = \sum_{y \in Q} d(y)$, a finite sum in the abelian group $A$, so its value does not depend on the order of the terms. Fix $x$ and add the identities $d(xy) = d(x) + x \cdot d(y)$ over all $y \in Q$:

$$\sum_{y \in Q} d(xy) = n\, d(x) + \sum_{y \in Q} x \cdot d(y) .$$

On the left, $y \mapsto xy$ is a bijection $Q \to Q$, with inverse $y \mapsto x^{-1} y$, so the left side is the sum of $d(z)$ over all $z \in Q$, which is $a$. On the right, $x$ acts by a homomorphism, so $\sum_y x \cdot d(y) = x \cdot a$. Hence $a = n\, d(x) + x \cdot a$, that is, $n\, d(x) = a - x \cdot a = d_a(x)$.

*Item 2.* Let $f$ be a normalised $2$-cocycle and $c(x) = \sum_{z \in Q} f(x, z)$. Then $c(e) = \sum_z f(e, z) = 0$, so $c \in C^1(Q, A)$. Fix $x$ and $y$ and add the cocycle identity $x \cdot f(y, z) + f(x, yz) = f(x, y) + f(xy, z)$ over all $z \in Q$. The four sums are: $\sum_z x \cdot f(y, z) = x \cdot c(y)$, since $x$ acts by a homomorphism; $\sum_z f(x, yz) = c(x)$, since $z \mapsto yz$ is a bijection of $Q$; $\sum_z f(x, y) = n\, f(x, y)$; and $\sum_z f(xy, z) = c(xy)$. So

$$x \cdot c(y) + c(x) = n\, f(x, y) + c(xy), \qquad \text{that is,} \qquad n\, f(x, y) = c(x) + x \cdot c(y) - c(xy) = (dc)(x, y) .$$

*Item 3.* Write $\mu(a) = na$, a homomorphism $A \to A$ because $A$ is abelian, and suppose $\mu$ is a bijection; then $\mu^{-1}$ is a homomorphism too.

For $H^1$: let $d$ be a derivation, $a = \sum_y d(y)$ and $a' = \mu^{-1}(a)$. Since $b \mapsto d_b$ is a homomorphism, $n \cdot d_{a'} = d_{n a'} = d_a = n \cdot d$ by item 1. So $\mu\big((d - d_{a'})(x)\big) = 0$ for every $x$, and since $\mu$ is one to one, $d = d_{a'} \in B^1$.

For $H^2$: let $f$ be a normalised $2$-cocycle, $c$ as in item 2, and $c' = \mu^{-1} \circ c$, which is normalised since $\mu^{-1}(0) = 0$. The coboundary map is a homomorphism ([[grp.extensions.two-cocycle]]), so $n \cdot dc' = d(n c') = dc = n \cdot f$ by item 2. So $\mu\big((f - dc')(x, y)\big) = 0$ for all $x, y$, and $f = dc' \in B^2$.

*Item 4.* Let $|A| = m$ with $\gcd(m, n) = 1$, and choose integers $u, v$ with $um + vn = 1$. Every $a \in A$ has $ma = 0$, since the order of $a$ divides $m$ ([[grp.cosets.lagrange]]). So $a = u(ma) + v(na) = n(va)$, which shows $\mu$ is onto; and if $na = 0$ then $a = u(ma) + v(na) = 0$, which shows $\mu$ is one to one. (Its inverse is $a \mapsto va$.) $\blacksquare$

*Uses.* [[grp.extensions.derivation]], [[grp.extensions.two-cocycle]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set of=grp.extensions.schur-zassenhaus-abelian-kernel check=attacked -->
**Proof A of the Schur–Zassenhaus theorem: average the factor set.**

*Idea.* Choose any transversal of $A$ and measure its failure to be a subgroup by its factor set $f$. Summing $f$ over one variable gives $n f = dc$; dividing $c$ by $n$, which coprimality allows, gives the cochain that corrects the transversal into a complement. For conjugacy, the same division turns any derivation into a principal one.

Let $n = [G : A]$ and $m = |A|$, let $Q = G/A$ with quotient map $\pi$, and let $\iota$ be the inclusion of $A$; then $E = (G, \iota, \pi)$ is an extension of $A$ by $Q$ ([[grp.extensions.extension]]). The group $A$ is written additively in formulas about the module and multiplicatively in $G$; $\iota$ marks the change. Since $A$ is abelian, $A$ is a $Q$-module by $\iota(x \cdot a) = g\, \iota(a)\, g^{-1}$ for any $g$ with $\pi(g) = x$ (item 4 of [[grp.extensions.outer-action]]).

*The line where coprimality is used.* Since $\gcd(m, n) = 1$, multiplication by $n$ is a bijection of $A$ (item 4 of [[grp.extensions.order-kills-cohomology]]). Existence and conjugacy both use this, and nothing else in them uses coprimality. Item 3 uses coprimality separately, through Lagrange's theorem; without it a subgroup of order $[G : A]$ need not be a complement: in $V_4$, a subgroup $A$ of order $2$ has order $[V_4 : A]$ and is not a complement of itself.

*Existence.* Choose a normalised section $s$: an element of each coset of $A$, with $s(e) = e$. Its factor set $f = f_s$ is a normalised $2$-cocycle (item 1 of [[grp.extensions.factor-set]]). By items 2 and 3 of [[grp.extensions.order-kills-cohomology]], the normalised cochain $c'$ with $n\, c'(x) = \sum_{z \in Q} f(x, z)$ satisfies $f = dc'$. Put $s'(x) = \iota(-c'(x))\, s(x)$. By item 2 of [[grp.extensions.factor-set]], $s'$ is a normalised section with factor set $f + d(-c') = f - dc' = 0$, so $s'(x)\, s'(y) = s'(xy)$ for all $x, y$: $s'$ is a homomorphic section. By [[grp.extensions.split-iff-complement]], $K = s'(Q)$ is a complement of $A$.

*Conjugacy.* Let $K$ and $K'$ be complements of $A$. Let $\sigma$ be the homomorphic section with $\sigma(Q) = K$ ([[grp.extensions.split-iff-complement]]) and apply [[grp.extensions.complements-and-h1]] with it: $K = K_0$, and $K' = K_d$ for a derivation $d$. By item 3 of [[grp.extensions.order-kills-cohomology]], $d = d_{a'}$ where $n a' = \sum_{y \in Q} d(y)$. By item 3 of the theorem on complements, $K' = K_{0 + d_{a'}} = \iota(a')\, K\, \iota(a')^{-1}$: $K'$ is conjugate to $K$ by the element $\iota(a')$ of $A$.

*Item 3.* A complement $K$ meets each coset of $A$ in exactly one element (it is the image of a section, [[grp.extensions.split-iff-complement]]), so $|K| = n$. Conversely let $K \le G$ with $|K| = n$. The order of $A \cap K$ divides $m$ and $n$ by Lagrange's theorem ([[grp.cosets.lagrange]]), so it is $1$. By the product formula ([[grp.cosets.product-formula]]), $|AK| = |A||K| / |A \cap K| = mn = |G|$, so $AK = G$ and $K$ is a complement. $\blacksquare$

*Uses.* [[grp.extensions.outer-action]], [[grp.extensions.factor-set]], [[grp.extensions.order-kills-cohomology]], [[grp.extensions.split-iff-complement]], [[grp.extensions.complements-and-h1]], [[grp.cosets.lagrange]], [[grp.cosets.product-formula]].
*Packaging.* Direct and constructive: the complement is $\lbrace \iota(-c'(x))\, s(x) \rbrace$, and the conjugating element is $\iota(a')$.

<!-- unit: kind=proof id=grp.extensions.schur-zassenhaus-abelian-kernel.proof-act-on-classes-of-transversals of=grp.extensions.schur-zassenhaus-abelian-kernel check=attacked -->
**Proof B of the Schur–Zassenhaus theorem: let $G$ act on classes of transversals.**

*Idea.* Let $G$ act on the set of all transversals of $A$ by left multiplication. Measure the difference of two transversals by one element of $A$, and call two transversals equivalent when the difference is $e$. Then $A$ moves the classes by $n$-th powers, which coprimality makes a regular action; so the stabiliser of a class meets every coset of $A$ once, and is a complement.

In this proof $A$ is a subgroup of $G$, written multiplicatively. Let $n = [G : A]$. A *transversal* is a subset $R \subseteq G$ meeting each coset of $A$ in exactly one element ([[grp.extensions.section]]); for a coset $X$, write $r_X$ for the element of $R$ in $X$, and let $\mathcal{T}$ be the set of transversals. Left and right cosets of $A$ coincide, since $A$ is normal.

*(i) The difference.* For $R, S \in \mathcal{T}$ and a coset $X = r_X A$, write $s_X = r_X b$ with $b \in A$; then $s_X r_X^{-1} = r_X b r_X^{-1} \in A$, since $A$ is normal. Define

$$\delta(R, S) = \prod_{X} s_X\, r_X^{-1} \in A,$$

the product over the $n$ cosets $X$. Since $A$ is abelian, the product does not depend on the order of the factors. If $T$ is a third transversal, rearranging in $A$ gives $\delta(R, S)\, \delta(S, T) = \prod_X (t_X s_X^{-1})(s_X r_X^{-1}) = \delta(R, T)$. And $\delta(R, R) = e$, so $\delta(S, R) = \delta(R, S)^{-1}$.

*(ii) $G$ acts, and $\delta$ follows it.* For $g \in G$ and $R \in \mathcal{T}$, the set $gR$ is a transversal: left multiplication by $g$ permutes the cosets of $A$, and $gR \cap gX = g(R \cap X)$ has one element, $g r_X$. So $G$ acts on $\mathcal{T}$ by left multiplication, and the element of $gR$ in the coset $gX$ is $g r_X$. Hence

$$\delta(gR, gS) = \prod_X (g s_X)(g r_X)^{-1} = \prod_X g\, (s_X r_X^{-1})\, g^{-1} = g\, \delta(R, S)\, g^{-1},$$

because conjugation by $g$ is an automorphism of the normal subgroup $A$ and so carries a product to the product of the images.

*(iii) $A$ moves by $n$-th powers.* For $a \in A$, the element $a r_X$ lies in $X$, since $a r_X = r_X (r_X^{-1} a r_X) \in r_X A$. So the element of $aR$ in $X$ is $a r_X$, and $\delta(R, aR) = \prod_X a\, r_X r_X^{-1} = a^n$.

*(iv) Classes.* Write $R \sim S$ when $\delta(R, S) = e$. By (i) this is an equivalence relation; let $\Omega$ be the set of classes $[R]$. By (ii), $\delta(gR, gS) = e$ if and only if $\delta(R, S) = e$, so $g [R] = [gR]$ is a well-defined action of $G$ on $\Omega$.

*The line where coprimality is used.* Since $\gcd(|A|, n) = 1$, the map $a \mapsto a^n$ is a bijection of $A$ (item 4 of [[grp.extensions.order-kills-cohomology]], written multiplicatively).

*(v) $A$ acts regularly on $\Omega$.* Transitively: given $R, S \in \mathcal{T}$, let $b = \delta(R, S)$ and choose $a \in A$ with $a^n = b$. By (i) and (iii), $\delta(aR, S) = \delta(aR, R)\, \delta(R, S) = a^{-n} b = e$, so $a[R] = [S]$. Freely: if $a[R] = [R]$ then $e = \delta(R, aR) = a^n$, and $a = e$ since $a \mapsto a^n$ is one to one.

*Existence.* $\mathcal{T}$ is not empty (choose one element in each coset). Fix $\omega \in \Omega$ and let $H = G_\omega$ be its stabiliser. For $g \in G$, by (v) there is $a \in A$ with $g\omega = a\omega$; then $a^{-1} g \in H$, so $g \in aH$. Hence $G = AH$. And $A \cap H$ is the stabiliser of $\omega$ in $A$, which is $\lbrace e \rbrace$ by (v). So $H$ is a complement of $A$.

*Conjugacy.* Let $K$ be any complement of $A$. It is a transversal. It meets each coset $gA$: write $g = ak$ with $a \in A$, $k \in K$ (as $G = AK$); then $gA = k (k^{-1} a k) A = kA$, so $k \in gA$. It meets each coset at most once: if $k, k' \in K$ lie in one coset, then $k^{-1} k' \in A \cap K = \lbrace e \rbrace$. For $k \in K$, $kK = K$, so $K \le G_{[K]}$. By the existence part, $G_{[K]}$ is also a complement of $A$, hence also a transversal; a transversal contained in another is equal to it, since both meet each coset exactly once. So $K = G_{[K]}$. Now let $K'$ be another complement. By (v), $[K'] = a[K]$ for some $a \in A$, so by the same argument and [[grp.actions.stabilisers-conjugate]],

$$K' = G_{[K']} = G_{a[K]} = a\, G_{[K]}\, a^{-1} = a K a^{-1} .$$

*Item 3* is proved as in Proof A. $\blacksquare$

*Uses.* [[grp.extensions.section]], [[grp.extensions.order-kills-cohomology]] (item 4 only), [[grp.actions.stabilisers-conjugate]], [[grp.products.complement]], and for item 3 [[grp.cosets.lagrange]] and [[grp.cosets.product-formula]].
*Packaging.* Direct; the complement is a point stabiliser.

**Comparing the two proofs.** They are one computation in two packagings, so by the standard of this library one idea. Fix a normalised section $s$ with transversal $R = s(Q)$. For $x \in Q$, the translate $s(x) R$ consists of the elements $s(x) s(y) = \iota(f(x, y))\, s(xy)$, so in additive notation $\delta(R, s(x)R) = \sum_y f(x, y) = c(x)$: Proof B's difference of a transversal and its translate is Proof A's cochain $c$. Every transversal is $\lbrace \iota(b(x))\, s(x) : x \in Q \rbrace$ for some function $b : Q \to A$, and its difference from $R$ is $\sum_x b(x)$, so a class in $\Omega$ is "a section up to the sum of its corrections". The cocycle identity, summed, is hidden in Proof B as the rule $\delta(gR, gS) = g\, \delta(R, S)\, g^{-1}$, and the division by $n$ appears in both at the line marked.

What each shows that the other hides. Proof A writes the complement and the conjugating element down, and splits the work into two general statements, $n H^2 = 0$ and $n H^1 = 0$, each of which holds for any finite $Q$ and any module, and which are reused for Maschke's theorem ([[grp.extensions.maschke]]) and in the cohomology of finite groups generally. Proof B needs no cocycles at all, only a set to act on, so it can be given before cohomology (as the cluster on solvable groups plans); it gets existence and conjugacy from one regular action, and it generalises at once to Gaschütz's theorem (Exercise 15), where the set of transversals is cut down to those built from a complement in an intermediate subgroup. Neither proof of existence or conjugacy uses that $A$ is finite beyond the bijectivity of $a \mapsto a^n$: both go through for an infinite abelian $A$ with $Q$ finite and that map bijective. Both use that $A$ is abelian at the same point: the sum $\sum_z f(x, z)$, or the product $\prod_X s_X r_X^{-1}$, of elements of a non-abelian kernel would depend on the order of the factors, and conjugation by lifts would not even be an action.

<!-- unit: kind=proof id=grp.extensions.central-coprime-is-direct.proof-split-and-the-complement-is-normal of=grp.extensions.central-coprime-is-direct check=attacked -->
**Proof A of the theorem on central extensions: split, and the complement is normal.**

*Idea.* The Schur–Zassenhaus theorem gives a complement, centrality makes every conjugate of it equal to it, and a normal complement is a direct factor.

The subgroup $\iota(A)$ lies in $Z(G)$, so it is abelian and normal, of order $|A|$ and index $|Q|$, which are coprime. By [[grp.extensions.schur-zassenhaus-abelian-kernel]] it has a complement $K$. For $g \in G$ write $g = \iota(a)\, k$ with $a \in A$, $k \in K$; then $g K g^{-1} = \iota(a)\, k K k^{-1}\, \iota(a)^{-1} = \iota(a)\, K\, \iota(a)^{-1} = K$, since $\iota(a)$ is central. So $K$ is normal, and by [[grp.extensions.retraction-gives-direct-product]], (c) ⇒ (b), the extension is equivalent to the direct-product extension, so $G \cong A \times Q$; a normal complement of $\iota(A)$ makes $G$ the internal direct product of $\iota(A)$ and $K$.

*Uniqueness.* The action of a central extension is trivial ([[grp.extensions.central-extension]], item 1), so by item 4 of [[grp.extensions.derivation]] the derivations are the homomorphisms $Q \to A$. A homomorphism $\varphi : Q \to A$ has $\varphi(x)^{|Q|} = \varphi(x^{|Q|}) = e$ in multiplicative notation, so the order of $\varphi(x)$ divides $|Q|$ and $|A|$ ([[grp.cosets.lagrange]]) and is $1$. So $Z^1 = 0$, and by item 2 of [[grp.extensions.complements-and-h1]] there is exactly one complement.

*The complement as a set.* Every $k \in K$ has $k^{|Q|} = e$, since $|K| = |Q|$. Conversely, if $g = \iota(a)\, k$ with $g^{|Q|} = e$, then $\iota(a)$ and $k$ commute, so $e = g^{|Q|} = \iota(a)^{|Q|} k^{|Q|} = \iota(|Q| a)$, and $a = 0$ because multiplication by $|Q|$ is one to one on $A$ (item 4 of [[grp.extensions.order-kills-cohomology]]). So $K = \lbrace g : g^{|Q|} = e \rbrace$. $\blacksquare$

*Uses.* [[grp.extensions.schur-zassenhaus-abelian-kernel]], [[grp.extensions.retraction-gives-direct-product]], [[grp.extensions.central-extension]], [[grp.extensions.derivation]], [[grp.extensions.complements-and-h1]], [[grp.extensions.order-kills-cohomology]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.extensions.central-coprime-is-direct.proof-transfer-into-the-kernel of=grp.extensions.central-coprime-is-direct check=attacked -->
**Proof B of the theorem on central extensions: the transfer is a retraction up to a power.** This proof uses the transfer of [[lesson.grp.extensions.transfer]], the next lesson, and is off the default route.

*Idea.* For a central subgroup of index $n$, the map $g \mapsto g^n$ is a homomorphism into it. On the subgroup itself it is $a \mapsto a^n$, which coprimality inverts; composing with the inverse gives a retraction onto the kernel.

Let $n = |Q| = [G : \iota(A)]$. Since $\iota(A) \le Z(G)$, [[grp.extensions.transfer-into-central-subgroup]] says that $V(g) = g^n$ defines a homomorphism $V : G \to \iota(A)$. On $\iota(A)$, $V(\iota(a)) = \iota(na)$, and $a \mapsto na$ is a bijection of $A$ because $\gcd(|A|, n) = 1$ (item 4 of [[grp.extensions.order-kills-cohomology]]); call its inverse $\nu$, a homomorphism. Then $r = \nu \circ \iota^{-1} \circ V : G \to A$ is a homomorphism with $r(\iota(a)) = \nu(na) = a$, a retraction in the sense of [[grp.extensions.retraction-gives-direct-product]]. By that theorem, (a) ⇒ (b), the extension is equivalent to the direct-product extension, and $\ker r = \lbrace g : g^n = e \rbrace$ is a normal complement of $\iota(A)$. Uniqueness of the complement is proved as in Proof A. $\blacksquare$

*Uses.* [[grp.extensions.transfer-into-central-subgroup]], [[grp.extensions.order-kills-cohomology]], [[grp.extensions.retraction-gives-direct-product]].
*Packaging.* Direct: an explicit retraction.

**Comparing the two proofs.** The ideas differ. Proof A finds a complement by averaging a factor set and then sees that centrality makes it normal; Proof B never looks for a complement, and finds the projection onto the kernel instead, as the $n$-th power map, which is a homomorphism only because of the transfer. Proof B names the complement at once as $\lbrace g : g^n = e \rbrace$ and shows why it is a subgroup, which Proof A reaches only after the fact; but it needs the transfer, a later and harder tool, while Proof A needs only this lesson. Proof B's pattern, a transfer computed as a power map whose kernel is the complement, is the pattern of Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]); Proof A's method extends to abelian kernels that are not central, where the complement is no longer normal.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-averaging-in-a4 check=attacked,script -->
**Example (averaging in $A_4$).** Permutations compose right to left, as everywhere in this library: $\sigma\tau$ means apply $\tau$ first. Every product below depends on this; composed the other way, the same formulas give a different factor set and a different complement (the stabiliser of $2$). Let $G = A_4$ and let $A = V$ be its Klein four-subgroup, of $e$ and the three products of two disjoint transpositions. Its order $4$ and index $3$ are coprime. The quotient $Q = G/V$ is cyclic of order $3$, generated by $t = (1\,2\,3) V$, and its cosets are

$$V,\qquad (1\,2\,3)V = \lbrace (1\,2\,3), (1\,3\,4), (2\,4\,3), (1\,4\,2) \rbrace, \qquad (1\,3\,2)V = \lbrace (1\,3\,2), (2\,3\,4), (1\,4\,3), (1\,2\,4) \rbrace .$$

Choose the normalised section $s(e) = e$, $s(t) = (1\,2\,3)$, $s(t^2) = (1\,2\,4)$; the last lies over $t^2$ by the list. Its factor set $f(x, y) = s(x) s(y) s(xy)^{-1}$, with $V$ written multiplicatively, is $e$ when $x$ or $y$ is $e$, and

$$f(t, t) = (1\,4)(2\,3), \qquad f(t, t^2) = (1\,3)(2\,4), \qquad f(t^2, t) = (1\,4)(2\,3), \qquad f(t^2, t^2) = (1\,3)(2\,4) .$$

For instance $f(t, t) = (1\,2\,3)^2 (1\,2\,4)^{-1} = (1\,3\,2)(1\,4\,2) = (1\,4)(2\,3)$. The "sum over the last variable" is the product $c(x) = f(x, e) f(x, t) f(x, t^2)$: $c(e) = e$ and $c(t) = c(t^2) = (1\,4)(2\,3)\,(1\,3)(2\,4) = (1\,2)(3\,4)$. To divide by $n = 3$, find $c'(x)$ with $c'(x)^3 = c(x)$: every element $v$ of $V$ has $v^2 = e$, so $v^3 = v$ and $c' = c$. The corrected section of Proof A is $s'(x) = c'(x)^{-1} s(x) = c(x)\, s(x)$:

$$s'(t) = (1\,2)(3\,4)\,(1\,2\,3) = (2\,4\,3), \qquad s'(t^2) = (1\,2)(3\,4)\,(1\,2\,4) = (2\,3\,4),$$

and $\lbrace e, (2\,4\,3), (2\,3\,4) \rbrace$ is a subgroup: the stabiliser of the point $1$, one of the four subgroups of order $3$. By the theorem, the other three are its conjugates by the elements of $V$. In Proof B's picture, the transversals of $V$ fall into $|V| = 4$ classes, and their stabilisers in $A_4$ are exactly these four subgroups of order $3$.

<!-- unit: kind=example id=grp.extensions.eg-frobenius-group-of-order-21 check=attacked,script -->
**Example (a group of order $21$).** Let $Q = \langle t \rangle$ of order $3$ act on $A = \mathbb{Z}/7$ by $t \cdot a = 2a$; this is an action since $2^3 = 8 \equiv 1 \pmod 7$. In $G = \mathbb{Z}/7 \rtimes C_3$: $N(a) = a + 2a + 4a = 7a = 0$ for every $a$, so $\ker N = A$ and $|Z^1| = 7$; and $(1 - t)A = \lbrace a - 2a \rbrace = \lbrace -a \rbrace = A$, so $H^1 = 0$ ([[grp.extensions.h1-of-cyclic]]). So $A$ has $7$ complements, all conjugate. They are the subgroups of order $3$, that is, the Sylow $3$-subgroups, and indeed $7 \equiv 1 \pmod 3$ is a possible number of them. The fixed points are $A^Q = \lbrace a : 2a = a \rbrace = \lbrace 0 \rbrace$, and $|B^1| = [A : A^Q] = 7$, as item 3 of [[grp.extensions.derivation]] requires.

<!-- unit: kind=false-statement id=grp.extensions.false-complements-are-conjugate check=attacked,script -->
**False: "all complements of an abelian normal subgroup are conjugate."**

*Why it is tempting.* In the dihedral group of order $6$ the three complements of the rotations are conjugate, and so are the complements in every coprime case.

*Witness.* $V_4 = \lbrace e, a, b, ab \rbrace$ with $A = \langle a \rangle$. The complements of $A$ are $\langle b \rangle$ and $\langle ab \rangle$. The group is abelian, so conjugation fixes every subgroup, and the two complements are not conjugate. In the terms of this lesson, the action is trivial, so $H^1(C_2, C_2) = \operatorname{Hom}(C_2, C_2)$ has order $2$ ([[grp.extensions.derivation]], item 4). No smaller group will do: a group of order $1$, $2$ or $3$ has only the subgroups $\lbrace e \rbrace$ and itself, each with exactly one complement.

*Where the argument fails.* Coprimality: $|A| = 2$ and $[V_4 : A] = 2$. Multiplication by $n = 2$ is the zero map on $A$, so the division in Proof A cannot be made, and in Proof B the map $a \mapsto a^2$ is not one to one, so $A$ does not act freely on the classes of transversals.

<!-- unit: kind=false-statement id=grp.extensions.false-conjugate-complements-need-coprime check=attacked,script -->
**False: "if an abelian normal subgroup has a complement and all its complements are conjugate, then its order is prime to its index."** (The converse of the Schur–Zassenhaus theorem.)

*Why it is tempting.* The witnesses to non-conjugacy so far all have orders that are not coprime.

*Witness.* $D_4$ with $A = \lbrace e, r^2, s, r^2 s \rbrace$, a Klein four-subgroup of index $2$. The elements outside $A$ are $r$, $r^3$ (of order $4$) and $r s$, $r^3 s$ (of order $2$), so the complements are $\langle r s \rangle$ and $\langle r^3 s \rangle$, and $r (r s) r^{-1} = r^3 s$: they are conjugate. In the terms of the lesson: conjugation by $r$ swaps $s$ and $r^2 s$ and fixes $r^2$, so $A \cong \mathbb{F}_2^2$ with the swap $t(x, y) = (y, x)$; then $\ker N = \lbrace (x, y) : (x + y, x + y) = 0 \rbrace = \lbrace 0, (1, 1) \rbrace$ and $(1 - t)A = \lbrace (x + y, x + y) \rbrace = \lbrace 0, (1, 1) \rbrace$, so $H^1 = 0$ ([[grp.extensions.h1-of-cyclic]]) although $\gcd(4, 2) = 2$. No smaller group will do: among the groups of order below $8$ ([[grp.classification.order-up-to-7]]), every one of order $1, 2, 3, 5, 6$ or $7$ has every normal subgroup of order prime to its index, and in order $4$, $C_4$ has no complement to its subgroup of order $2$ while $V_4$ has two non-conjugate complements to each.

*Where the argument fails.* Nowhere: the theorem is an implication, and this is its converse. Coprimality is sufficient for $H^1 = 0$ and $H^2 = 0$, not necessary; here $H^1(C_2, \mathbb{F}_2^2)$ vanishes because $C_2$ permutes a basis of $A$ freely ($A$ is the regular module $\mathbb{F}_2[C_2]$), not because of the orders.

<!-- unit: kind=false-statement id=grp.extensions.false-h1-counts-complements check=attacked,script -->
**False: "an abelian normal subgroup with a complement has $|H^1(Q, A)|$ complements."**

*Why it is tempting.* $H^1$ is "the" invariant of complements, and when the action of $Q$ is trivial, $B^1 = 0$ and the count is right.

*Witness.* $S_3$ with $A = A_3$: there are three complements, the subgroups generated by the three transpositions, but $H^1(C_2, \mathbb{Z}/3) = 0$ for the inversion action (Exercise 1 with $m = 3$). Here $|Z^1| = 3$ and $|B^1| = 3$.

*Where the argument fails.* $H^1$ counts *classes* of complements; the complements themselves are counted by $Z^1$ (item 5 of [[grp.extensions.complements-and-h1]]), and the two counts differ by the factor $|B^1| = [A : A^Q]$, the size of each class.

<!-- unit: kind=false-statement id=grp.extensions.false-hall-subgroup-has-complement check=attacked -->
**False: "every Hall subgroup of a finite group has a complement, normal or not."** Here a complement of a subgroup $H$ that is not normal means a subgroup $K$ with $H \cap K = \lbrace e \rbrace$ and $HK = G$ as sets.

*Why it is tempting.* It is the Schur–Zassenhaus theorem without the word "normal", and in a solvable group it is true.

*Witness.* $G = A_5$ and $H$ a Sylow $2$-subgroup, of order $4$ and index $15$, so a Hall subgroup. A complement $K$ would have $|H||K| / |H \cap K| = 60$ ([[grp.cosets.product-formula]]), so $|K| = 15$ and $[G : K] = 4$. The action of $A_5$ on the four left cosets of $K$ gives a homomorphism $A_5 \to S_4$ ([[grp.actions.n-factorial]]) whose kernel is a normal subgroup contained in $K$, hence proper. $A_5$ is simple ([[grp.permutations.an-simple]]), so the kernel is trivial and $A_5$ embeds in $S_4$, which is impossible since $60 > 24$. No smaller group will do: every group of order below $60$ is solvable ([[grp.solvable.order-below-60-solvable]]), and in a finite solvable group a Hall $\pi$-subgroup $H$ has a complement, namely a Hall $\pi'$-subgroup $K$ ([[grp.solvable.hall-existence]]), since $|H \cap K|$ divides the coprime numbers $|H|$ and $|K|$, and then $|HK| = |H||K| = |G|$.

*Where the argument fails.* Both proofs start from the quotient $G/A$ and the action of it on $A$ by conjugation. If $H$ is not normal, $G/H$ is not a group and there is no extension to work with.

<!-- unit: kind=false-statement id=grp.extensions.false-divisible-kernel-kills-h1 check=attacked -->
**False: "if $Q$ is finite of order $n$ and every element of $A$ is $n$ times an element, then $H^1(Q, A) = 0$."**

*Why it is tempting.* Proof A divides by $n$, and division only needs every element to have an $n$-th part.

*Witness.* $Q = C_2 = \lbrace e, t \rbrace$ with the trivial action on $A = \mathbb{Q}/\mathbb{Z}$. Every element is twice an element: $q + \mathbb{Z} = 2(q/2 + \mathbb{Z})$. But $H^1 = \operatorname{Hom}(C_2, \mathbb{Q}/\mathbb{Z})$ (item 4 of [[grp.extensions.derivation]]) contains the homomorphism $d$ with $d(t) = 1/2 + \mathbb{Z}$, which is not $0$. Correspondingly, in $\mathbb{Q}/\mathbb{Z} \times C_2$ the subgroups $\lbrace (0, e), (0, t) \rbrace$ and $\lbrace (0, e), (1/2, t) \rbrace$ are complements of the first factor, and they are not conjugate because the group is abelian. (Existence survives: $H^2(C_2, \mathbb{Q}/\mathbb{Z}) \cong A / 2A = 0$ by [[grp.extensions.h2-of-cyclic]].)

*Where the argument fails.* At the last step of item 3 of [[grp.extensions.order-kills-cohomology]]. Here $a = d(e) + d(t) = 1/2$, and $a' = 1/4$ has $2a' = a$; but $d_{a'} = 0$ for the trivial action, and $2(d - d_{a'}) = 0$ does not give $d = d_{a'}$, because multiplication by $2$ kills $1/2$: it is onto but not one to one.

<!-- unit: kind=false-statement id=grp.extensions.false-coprime-without-finiteness check=attacked -->
**False: "if $A$ is a finite abelian normal subgroup with a complement, and no element of $G/A$ other than $e$ has finite order, then all complements of $A$ are conjugate."** (A substitute for coprimality when the index is infinite.)

*Why it is tempting.* No element of the quotient has an order sharing a prime with $|A|$, which is what coprimality gives in the finite case.

*Witness.* $G = \mathbb{Z}/2 \times \mathbb{Z}$ and $A = \mathbb{Z}/2 \times \lbrace 0 \rbrace$, with $G/A \cong \mathbb{Z}$. The subgroups $\langle (0, 1) \rangle$ and $\langle (1, 1) \rangle$ both meet $A$ only in $(0, 0)$ (their elements are $(0, k)$ and $(k \bmod 2, k)$) and both add up with $A$ to $G$, so both are complements; $G$ is abelian, so they are not conjugate. In the terms of the lesson, $H^1(\mathbb{Z}, \mathbb{Z}/2) = \operatorname{Hom}(\mathbb{Z}, \mathbb{Z}/2)$ has order $2$.

*Where the argument fails.* Both proofs sum over $Q$ (or over the cosets of $A$) and divide by $n = |Q|$. For $Q$ infinite the sum does not exist and there is no $n$.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.01 form=compute marking=rule level=1 check=attacked -->
**Exercise 1.** Let $m \ge 2$ and let $C_2 = \lbrace e, t \rbrace$ act on $A = \mathbb{Z}/m$ by $t \cdot a = -a$. Find the orders of $Z^1(C_2, A)$, $B^1(C_2, A)$ and $H^1(C_2, A)$. How many subgroups of the dihedral group $D_m$ are generated by a reflection, and into how many conjugacy classes do they fall?

<details>
<summary>Solution</summary>

**Answer.** $|Z^1| = m$, $|B^1| = m / \gcd(2, m)$, $|H^1| = \gcd(2, m)$: so $H^1 = 0$ for $m$ odd and $H^1 \cong \mathbb{Z}/2$ for $m$ even. There are $m$ subgroups generated by a reflection, in one class for $m$ odd and two classes for $m$ even.

By [[grp.extensions.h1-of-cyclic]] with $n = 2$: $N(a) = a + t \cdot a = a - a = 0$ for every $a$, so $\ker N = A$ and $Z^1 \cong A$ has $m$ elements, one for each value $d(t) \in A$. The image $(1 - t)A = \lbrace a - (-a) \rbrace = 2A$ is the subgroup generated by $2$ in $\mathbb{Z}/m$, of order $m / \gcd(2, m)$. So $|H^1| = m / (m / \gcd(2, m)) = \gcd(2, m)$.

In $D_m$ the rotations $R \cong \mathbb{Z}/m$ form a normal subgroup of index $2$, and a reflection $s$ acts on it by inversion, so $D_m \cong \mathbb{Z}/m \rtimes C_2$ with this action ([[grp.zoo.dn]]). Every element outside $R$ is a reflection, of order $2$, so the complements of $R$ are exactly the subgroups generated by one reflection. By [[grp.extensions.complements-and-h1]] there are $|Z^1| = m$ of them, in $|H^1|$ classes. For $m$ even the two classes are $\langle r^i s \rangle$ with $i$ even and with $i$ odd; for the regular $m$-gon with $s$ the reflection in a line through a vertex, these are, for $m \ge 3$, the reflections in lines through two opposite vertices and in lines through the midpoints of two opposite sides.

**Techniques.** None from the registry. The solution applies [[grp.extensions.h1-of-cyclic]] and [[grp.extensions.complements-and-h1]] to a module given in the statement.

**Where else.** The same module has $H^2 \cong \mathbb{Z}/\gcd(2, m)$, which separates the dihedral and dicyclic groups ([[grp.extensions.eg-inverting-cyclic-index-two]]). For $m$ odd the subgroups generated by reflections are the Sylow $2$-subgroups of $D_m$, so their conjugacy is also [[grp.sylow.conjugacy]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false: for every group $Q$, every $Q$-module $A$, every derivation $d : Q \to A$ and every $x \in Q$, $\ d(x^{-1}) = -d(x)$.

<details>
<summary>Solution</summary>

**False.** The correct rule is $d(x^{-1}) = -x^{-1} \cdot d(x)$, from the derivation identity at $(x^{-1}, x)$: $0 = d(e) = d(x^{-1}) + x^{-1} \cdot d(x)$.

*Witness.* $Q = \lbrace e, t \rbrace$ acting on $A = \mathbb{Z}/3$ by $t \cdot a = -a$, and $d(e) = 0$, $d(t) = 1$. This is a derivation: the only identity to check that does not involve $e$ is at $(t, t)$, where $d(t^2) = d(e) = 0$ and $d(t) + t \cdot d(t) = 1 - 1 = 0$. Here $t^{-1} = t$, so $d(t^{-1}) = 1$, while $-d(t) = -1 = 2$ in $\mathbb{Z}/3$. In $S_3 \cong \mathbb{Z}/3 \rtimes C_2$ this says that the element $(1, t)$ is its own inverse: it is a reflection, of order $2$.

The statement is true when $x^{-1}$ fixes $d(x)$, in particular for the trivial action, where derivations are homomorphisms.

**Techniques.** None from the registry. The solution reads the derivation identity at one pair and checks a witness against the definition.

**Where else.** The inverse in the group of a cocycle also carries an action term, $(a, x)^{-1} = (-x^{-1} \cdot a - f(x^{-1}, x), x^{-1})$ ([[grp.extensions.group-from-cocycle]]); with $f = 0$ it is this rule for the graph of a derivation.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $Q$ be a finite group of order $n$, $A$ a $Q$-module, $d$ a derivation, and $a = \sum_{y \in Q} d(y)$. Here is a proof that $n\, d(x) = a - x \cdot a$ for every $x \in Q$, with one step missing. Supply step (4), with its reason.

1. For every $y \in Q$, $\ d(xy) = d(x) + x \cdot d(y)$.
2. Adding these over all $y \in Q$: $\ \sum_{y} d(xy) = n\, d(x) + \sum_{y} x \cdot d(y)$.
3. $\sum_y x \cdot d(y) = x \cdot a$, because $x$ acts on $A$ by a homomorphism.
4. *(missing)*
5. So $a = n\, d(x) + x \cdot a$, that is, $n\, d(x) = a - x \cdot a$.

<details>
<summary>Solution</summary>

**Step (4).** $\sum_{y \in Q} d(xy) = a$.

*Reason.* The map $y \mapsto xy$ is a bijection from $Q$ to $Q$, with inverse $z \mapsto x^{-1} z$. So as $y$ runs once over $Q$, $z = xy$ also runs once over $Q$, and $\sum_y d(xy) = \sum_z d(z) = a$: the two sums have the same terms in a different order, and the order does not matter because addition in $A$ is commutative and associative.

**Techniques.** [[tech.average-over-the-group]]: the invariance of a sum over the group under a shift of the index is the whole content of the step.

**Where else.** The same shift, $z \mapsto yz$, is the $H^2$ half of [[grp.extensions.order-kills-cohomology.proof-sum-the-cocycle-over-one-variable]]; it shows that the averaged projection of [[grp.extensions.maschke]] commutes with the group.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Let $V$ be the subgroup of $S_4$ consisting of $e$ and the three products of two disjoint transpositions. Find all complements of $V$ in $S_4$, and all complements of $V$ in $A_4$. In each case, how many conjugacy classes do they form?

<details>
<summary>Solution</summary>

**Answer.** In $S_4$: the four point stabilisers $\lbrace \sigma : \sigma(i) = i \rbrace$, $i = 1, 2, 3, 4$, each isomorphic to $S_3$; one class. In $A_4$: the four subgroups of order $3$, $\langle (1\,2\,3) \rangle$, $\langle (1\,2\,4) \rangle$, $\langle (1\,3\,4) \rangle$, $\langle (2\,3\,4) \rangle$; one class.

*In $A_4$.* A complement has order $[A_4 : V] = 3$. Conversely a subgroup $K$ of order $3$ meets $V$ in a subgroup whose order divides $3$ and $4$, so in $\lbrace e \rbrace$, and then $|VK| = 12$, so $K$ is a complement. The subgroups of order $3$ are generated by $3$-cycles, two $3$-cycles to each, and $A_4$ has eight $3$-cycles: four subgroups. Since $\gcd(4, 3) = 1$, they form one class by [[grp.extensions.schur-zassenhaus-abelian-kernel]].

*In $S_4$.* A complement $K$ has order $6$, and $K \cong S_4 / V \cong S_3$ by [[grp.extensions.split-iff-complement]], so $K$ has three elements of order $2$. The elements of order $2$ in $S_4$ are the six transpositions and the three elements of $V$; since $K \cap V = \lbrace e \rbrace$, the three involutions of $K$ are transpositions. Two transpositions with no common point multiply to an element of $V$, which $K$ cannot contain; so the three transpositions of $K$ pairwise share a point. Three transpositions pairwise sharing a point either all contain one point $i$, or are the three transpositions on a three-element set. In the first case, say $(1\,2), (1\,3), (1\,4)$, they generate all of $S_4$, more than six elements. So they are the transpositions on $\lbrace a, b, c \rbrace$, which generate the stabiliser of the fourth point, a group of order $6$; hence $K$ is that stabiliser. Conversely each point stabiliser has order $6$ and meets $V$ only in $e$, because no element of $V$ other than $e$ fixes a point; so $|VK| = 24$. The four stabilisers are conjugate, since $S_4$ is transitive on the points ([[grp.actions.stabilisers-conjugate]]).

Here $|V| = 4$ and $[S_4 : V] = 6$ are not coprime, but the complements still form one class: $|Z^1| = 4$ complements and $|B^1| = [V : V^{S_3}] = 4$, since no element of $V$ other than $e$ commutes with every element of a point stabiliser (for instance $(1\,2)(3\,4)$ does not commute with $(1\,3)$, which fixes $4$), so $V^{S_3} = \lbrace e \rbrace$ for the action of $S_3 \cong S_4 / V$, and $H^1(S_3, V) = 0$.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]], in the case of $A_4$: the order of $V \cap K$ divides $3$ and $4$.

**Where else.** [[grp.sylow.conjugacy]] gives the class in $A_4$ again, the subgroups of order $3$ being its Sylow $3$-subgroups. [[grp.extensions.false-conjugate-complements-need-coprime]] is another case where complements are conjugate without coprimality. [[grp.solvable.eg-normal-hall-subgroups-of-small-groups]] lists normal Hall subgroups of small groups with their complements.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Up to isomorphism, exactly four groups of order $12$ have a normal subgroup of order $3$: $C_{12}$, $C_6 \times C_2$, the dihedral group $D_6$, and the dicyclic group $\mathrm{Dic}_3 = \langle a, u : a^3 = u^4 = e,\ u a u^{-1} = a^{-1} \rangle$. In each, how many complements does the normal subgroup of order $3$ have, and in how many conjugacy classes?

<details>
<summary>Solution</summary>

**Answer.** $C_{12}$: $1$. $\ C_6 \times C_2$: $1$. $\ D_6$: $3$. $\ \mathrm{Dic}_3$: $3$. In every case one class.

Let $A$ be the normal subgroup of order $3$ (it is unique, being a normal Sylow $3$-subgroup, [[grp.sylow.normal-iff-unique]]). Its order $3$ is prime to its index $4$, so by [[grp.extensions.schur-zassenhaus-abelian-kernel]] the complements are the subgroups of order $4$, and they form one class. By [[grp.extensions.complements-and-h1]] that class has $|B^1| = [A : A^Q]$ members, where $Q = G/A$ acts on $A$ by conjugation; and if $K$ is one complement, $A^Q$ is the set of elements of $A$ commuting with every element of $K$, since the elements of $K$ are lifts of all the elements of $Q$.

$K$ acts on $A$ by conjugation, through a homomorphism $K \to \operatorname{Aut}(A) \cong C_2$ ([[grp.homs.aut-of-cyclic]]): each element of $K$ fixes $A$ pointwise or inverts it. If $K$ centralises $A$, then $A^Q = A$ and there is $1$ complement. Otherwise some element inverts $A$, it fixes only $e$ in $A$, so $A^Q = \lbrace e \rbrace$ and there are $3$ complements.

In $C_{12}$ and $C_6 \times C_2$ everything commutes: $1$ complement each. In $D_6$, with $A = \langle r^2 \rangle$ for the rotation $r$ of order $6$, a reflection inverts $r^2$: $3$ complements, the three Klein four-subgroups $\lbrace e, r^3, r^i s, r^{i+3} s \rbrace$. In $\mathrm{Dic}_3$, $u$ inverts $a$: $3$ complements, $\langle u \rangle$, $\langle au \rangle$ and $\langle a^2 u \rangle$, each cyclic of order $4$.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]: the complement acts on $A$ through $\operatorname{Aut}(A) \cong C_2$, and whether the image is trivial decides the count.

**Where else.** [[grp.classification.order-12]], where the same homomorphism $K \to \operatorname{Aut}(C_3)$ sorts the groups; [[grp.sylow.counting]], where these counts are the numbers of Sylow $2$-subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** Let $p$ be a prime. True or false: in $C_p \times C_p$, every subgroup of order $p$ has exactly $p$ complements, and no two of them are conjugate.

<details>
<summary>Solution</summary>

**True.**

Let $G = C_p \times C_p$ and $A$ a subgroup of order $p$. A complement has order $p^2 / p = p$. Two distinct subgroups of order $p$ meet only in $e$, since their intersection is a subgroup of each, of order dividing $p$ and less than $p$; and then their product has $p^2$ elements, so is $G$. So the complements of $A$ are the subgroups of order $p$ other than $A$. Every element other than $e$ has order $p$, and each subgroup of order $p$ contains $p - 1$ of them, so there are $(p^2 - 1)/(p - 1) = p + 1$ subgroups of order $p$ and $p$ complements of $A$. $G$ is abelian, so conjugation fixes every subgroup, and no two complements are conjugate.

In the terms of the lesson: the action of $G/A$ on $A$ is trivial, so $Z^1 = H^1 = \operatorname{Hom}(C_p, C_p)$, of order $p$, and $B^1 = 0$ (item 4 of [[grp.extensions.derivation]]).

**Techniques.** None from the registry. The solution counts subgroups of order $p$ and reads off the action.

**Where else.** [[grp.extensions.false-complements-are-conjugate]] is the case $p = 2$. Counting the subgroups of order $p$ in $C_p^2$ as $(p^2 - 1)/(p - 1)$ is the count of lines in a plane over $\mathbb{F}_p$, as in [[grp.linear.order-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.07 form=true-false marking=rule level=2 check=attacked -->
**Exercise 7.** Let $G$ be a finite group with a normal Sylow $p$-subgroup $P$ that is abelian. True or false: any two subgroups of $G$ of order $[G : P]$ are conjugate in $G$.

<details>
<summary>Solution</summary>

**True.**

Let $|P| = p^a$ and $m = [G : P]$, which is prime to $p$ because $P$ is a Sylow $p$-subgroup. Let $K \le G$ with $|K| = m$. The order of $P \cap K$ divides $p^a$ and $m$ by Lagrange's theorem ([[grp.cosets.lagrange]]), so it is $1$; then $|PK| = |P||K| = |G|$ by the product formula ([[grp.cosets.product-formula]]), so $PK = G$ and $K$ is a complement of $P$. So the subgroups of order $m$ are exactly the complements of $P$, and since $P$ is abelian, normal, and of order prime to its index, [[grp.extensions.schur-zassenhaus-abelian-kernel]] makes them all conjugate.

The hypothesis "abelian" is not needed for the conclusion: a $p$-group is solvable, and conjugacy of complements of a solvable normal Hall subgroup is [[grp.solvable.schur-zassenhaus-conjugacy]]. But it is needed for this lesson's proof.

**Techniques.** [[tech.squeeze-by-coprime-divisibility]]: the order of $P \cap K$ divides two coprime numbers.

**Where else.** Item 3 of [[grp.extensions.schur-zassenhaus-abelian-kernel]] is the same squeeze; [[grp.products.crt]] and [[grp.foundations.commuting-coprime-orders]] use it for elements.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** Here is a "proof" that the subgroup $A = \lbrace 0, 2 \rbrace$ of $C_4 = \mathbb{Z}/4$ has a complement. Exactly one step is wrong. Which, and why?

1. $A$ is abelian and normal. Let $Q = C_4 / A = \lbrace e, t \rbrace$ with $t = 1 + A$; the action of $Q$ on $A$ is trivial, since $C_4$ is abelian.
2. Take the normalised section $s(e) = 0$, $s(t) = 1$.
3. Its factor set has $f(t, t) = s(t) + s(t) - s(e) = 2$, the non-zero element of $A$, and $f = 0$ at the other pairs.
4. Put $c(x) = \sum_{z} f(x, z)$, so $c(e) = 0$ and $c(t) = f(t, e) + f(t, t) = 2$. Then $2 f = dc$.
5. Let $c'$ be the normalised cochain with $2\, c'(x) = c(x)$ for every $x$; then $f = dc'$.
6. The section $s'(x) = s(x) - c'(x)$ has factor set $f - dc' = 0$, so it is a homomorphism, and its image is a complement of $A$.

<details>
<summary>Solution</summary>

**Step 5.** There is no such $c'$: it would need $c'(t) \in A$ with $2\, c'(t) = 2$, but $A = \lbrace 0, 2 \rbrace$ has order $2$, so $2b = 0$ for both $b \in A$. Multiplication by $n = |Q| = 2$ is the zero map of $A$, not a bijection, because $\gcd(|A|, |Q|) = 2$. (And the conclusion is false: the only element of order $2$ in $C_4$ is $2$, which lies in $A$.)

The other steps are correct. Step 3: $s(t) + s(t) = 2 = f(t, t) + s(e)$. Step 4 is item 2 of [[grp.extensions.order-kills-cohomology]], and here both sides vanish: $2 f(t, t) = 4 = 0$ and $(dc)(t, t) = c(t) + c(t) - c(e) = 4 = 0$. Step 6 would follow from step 5 by item 2 of [[grp.extensions.factor-set]].

**Techniques.** None from the registry. Each step is tested against the statement it cites; the failing step is the division that [[tech.average-over-the-group]] needs.

**Where else.** [[grp.extensions.false-every-extension-splits]] is this extension; [[grp.extensions.false-complements-are-conjugate]] shows the same failure of the division in the conjugacy half.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $E = (G, \iota, \pi)$ be an extension of an abelian group $A$ by $Q$ with a homomorphic section $\sigma$, and for a derivation $d$ let $K_d = \lbrace \iota(d(x))\, \sigma(x) : x \in Q \rbrace$. The lines below prove: *if $K_{d'} = g K_d g^{-1}$ for some $g \in G$, then $d' - d \in B^1(Q, A)$.* Put the lines that belong in order; two lines do not belong.

- A. Hence $K_{d'} = \iota(a)\, K_d\, \iota(a)^{-1}$.
- B. So for each $y \in Q$ the element of $K_{d'}$ lying over $y$ is $\iota(a)\, \iota(d(y))\, \sigma(y)\, \iota(a)^{-1} = \iota\big(d(y) + a - y \cdot a\big)\, \sigma(y)$.
- C. Write $g = \iota(a)\, k$ with $a \in A$ and $k \in K_d$, which is possible because $\iota(A) K_d = G$.
- D. Since $k \in K_d$ and $K_d$ is a subgroup, $k K_d k^{-1} = K_d$.
- E. The only element of $K_{d'}$ over $y$ is $\iota(d'(y))\, \sigma(y)$, and $\iota$ is injective, so $d'(y) = d(y) + d_a(y)$ for every $y$.
- F. So $d' - d = d_a \in B^1(Q, A)$.
- X. Since $A$ is abelian, $\iota(a)$ commutes with every element of $K_d$.
- Y. Hence $K_{d'} = K_d$ and $d' = d$.

<details>
<summary>Solution</summary>

**Answer.** C, D, A, B, E, F. Lines X and Y do not belong.

C introduces $a$ and $k$; D uses $k$; A combines C and D: $g K_d g^{-1} = \iota(a)\, k K_d k^{-1}\, \iota(a)^{-1} = \iota(a) K_d \iota(a)^{-1}$. B computes the conjugate found in A, element by element, using $\sigma(y)\, \iota(-a) = \iota(-y \cdot a)\, \sigma(y)$. E compares B with the definition of $K_{d'}$, and F restates E.

X is false in general: $\iota(a)$ commutes with $\iota(A)$, but conjugating $\sigma(y)$ by it gives $\iota(a - y \cdot a)\, \sigma(y)$, which differs from $\sigma(y)$ unless $y$ fixes $a$. In $S_3$ with $A = A_3$, the rotation $r$ does not commute with the reflection $s$. Y would follow from X and is false: in $S_3$ the three complements are conjugate and distinct.

**Techniques.** None from the registry. The lines are the proof of item 4 of [[grp.extensions.complements-and-h1]], (a) ⇒ (c), and ordering them follows which line introduces what.

**Where else.** Reducing conjugation by any element to conjugation by a kernel element, because the rest of the element lies in the subgroup being conjugated, is used again in Proof A of [[grp.extensions.central-coprime-is-direct]], in Exercise 10(a) ([[x.grp.extensions.derivations-and-schur-zassenhaus.10]]) and in [[grp.sylow.frattini-argument]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $A$ be an abelian normal subgroup of a group $G$ with a complement $K$, and let $C_A(K) = \lbrace a \in A : ak = ka \text{ for all } k \in K \rbrace$.

(a) Prove that the normaliser of $K$ is $N_G(K) = C_A(K)\, K$.
(b) If $G$ is finite, prove that $K$ has exactly $[A : C_A(K)]$ conjugates in $G$.
(c) Deduce that if $G$ is finite and $\gcd(|A|, [G : A]) = 1$, then $A$ has exactly $[A : C_A(K)]$ complements.

<details>
<summary>Solution</summary>

Let $Q = G/A$ and $\pi$ the quotient map. $K$ is a complement, so $\sigma = (\pi|_K)^{-1}$ is a homomorphic section with $\sigma(Q) = K$ ([[grp.extensions.split-iff-complement]]); in the notation of [[grp.extensions.complements-and-h1]], $K = K_0$.

(a) For $a \in A$, item 3 of that theorem gives $a K a^{-1} = K_{d_a}$, and by item 2 this equals $K_0$ exactly when $d_a = 0$, that is, when $x \cdot a = a$ for every $x \in Q$. Since $x \cdot a = \sigma(x)\, a\, \sigma(x)^{-1}$ and $\sigma(x)$ runs over $K$, this says that $a$ commutes with every element of $K$. So $A \cap N_G(K) = C_A(K)$. Now let $g \in G$ and write $g = a k$ with $a \in A$, $k \in K$ (as $G = AK$). Since $k$ normalises $K$, $g K g^{-1} = a K a^{-1}$, so $g \in N_G(K)$ if and only if $a \in N_G(K)$, that is, $a \in C_A(K)$. Hence $N_G(K) = C_A(K)\, K$.

(b) Let $G$ act on its subgroups by conjugation. The orbit of $K$ is the set of its conjugates, and its stabiliser is $N_G(K)$, so by [[grp.actions.orbit-stabiliser]] the number of conjugates is $|G| / |N_G(K)|$. Since $C_A(K) \cap K \le A \cap K = \lbrace e \rbrace$, the product formula ([[grp.cosets.product-formula]]) gives $|N_G(K)| = |C_A(K)|\, |K|$, while $|G| = |A|\, |K|$. So the number is $|A| / |C_A(K)| = [A : C_A(K)]$.

(c) By [[grp.extensions.schur-zassenhaus-abelian-kernel]], every complement of $A$ is conjugate to $K$, so the complements are the conjugates of $K$, and (b) counts them. $\blacksquare$

In the terms of the lesson, $C_A(K) = A^Q$, and (b) is item 5 of [[grp.extensions.complements-and-h1]] with $|B^1| = [A : A^Q]$ from [[grp.extensions.derivation]]; the exercise reaches it by counting an orbit instead.

**Techniques.** [[tech.let-the-group-act]]: $G$ acts on its subgroups by conjugation, and the number of conjugates is the index of a stabiliser.

**Where else.** The number of conjugates of a subgroup is the index of its normaliser in [[x.grp.actions.orbit-stabiliser.09]], and the number of Sylow $p$-subgroups is $[G : N_G(P)]$ in [[grp.sylow.counting]]. Exercise 5 applies (c) to the groups of order $12$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.11 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 11.** Find a group $Q$ and a $Q$-module $A$ with $H^2(Q, A) = 0$ and $H^1(Q, A) \ne 0$. For your example, find all complements of $A$ in $A \rtimes Q$ and their conjugacy classes.

<details>
<summary>Solution</summary>

**Answer.** $Q = C_2 = \lbrace e, t \rbrace$ acting on $A = \mathbb{Z}$ by $t \cdot a = -a$. Then $H^1 \cong \mathbb{Z}/2$ and $H^2 = 0$. The middle group $\mathbb{Z} \rtimes C_2$ is the infinite dihedral group; the complements of $\mathbb{Z}$ are $K_k = \lbrace (0, e), (k, t) \rbrace$ for $k \in \mathbb{Z}$, in two classes, $k$ even and $k$ odd.

*$H^1$.* By [[grp.extensions.h1-of-cyclic]] with $n = 2$: $N(a) = a + t \cdot a = 0$ for all $a$, so $\ker N = \mathbb{Z}$, and $(1 - t)\mathbb{Z} = \lbrace a + a \rbrace = 2\mathbb{Z}$. So $H^1 \cong \mathbb{Z}/2\mathbb{Z}$.

*$H^2$.* By [[grp.extensions.h2-of-cyclic]], $H^2 \cong A^Q / N(A)$. Here $A^Q = \lbrace a : -a = a \rbrace = \lbrace 0 \rbrace$ in $\mathbb{Z}$, so $H^2 = 0$: every extension of $\mathbb{Z}$ by $C_2$ with this action splits.

*Complements.* $A \rtimes Q$ has product $(a, x)(b, y) = (a + x \cdot b, xy)$; it acts on $\mathbb{Z}$ by $(a, e) : z \mapsto z + a$ and $(a, t) : z \mapsto a - z$, faithfully, as the group of all maps $z \mapsto \pm z + a$: the infinite dihedral group ([[grp.zoo.infinite-dihedral]]). By [[grp.extensions.complements-and-h1]], the complements are the graphs $K_d$ of the derivations $d$, and $d \mapsto d(t) = k$ identifies $Z^1$ with $\mathbb{Z}$; so the complements are $K_k = \lbrace (0, e), (k, t) \rbrace$, and indeed $(k, t)^2 = (k - k, e) = (0, e)$. Two are conjugate exactly when their labels differ by an element of $(1 - t)\mathbb{Z} = 2\mathbb{Z}$. Geometrically, $(k, t)$ is the reflection of the integer line in the point $k/2$: the two classes are the reflections in integer points and in the midpoints between them.

*Why the answer uses an infinite module.* If $Q$ is finite cyclic and $A$ is finite, then $|H^1(Q, A)| = |H^2(Q, A)|$, by [[x.grp.extensions.factor-sets.13]] combined with item 3 of [[grp.extensions.h1-of-cyclic]]; so with a finite cyclic $Q$ and a finite module, $H^2 = 0$ forces $H^1 = 0$, and an example with $Q$ finite cyclic needs an infinite module. This says nothing about a $Q$ that is infinite or not cyclic, and there finite modules do occur. For $Q = \mathbb{Z}$ with the trivial action on $A = \mathbb{Z}/2$, $H^1 = \operatorname{Hom}(\mathbb{Z}, \mathbb{Z}/2)$ has order $2$ (item 4 of [[grp.extensions.derivation]]), and $H^2 = 0$: every normalised $2$-cocycle is the factor set of an extension with the given action ([[grp.extensions.group-from-cocycle]]), every extension with quotient $\mathbb{Z}$ splits ([[grp.extensions.free-quotient-splits]]), and a split extension has class $0$ ([[grp.extensions.split-iff-class-zero]]). Its two complements are those of [[grp.extensions.false-coprime-without-finiteness]]. An example with $A$ and $Q$ both finite follows.

*A finite example.* Let $Q = S_3$ act on $\mathbb{F}_3^3$ by permuting coordinates: $x \cdot v$ is the vector whose coordinate at place $x(i)$ is $v_i$. This is a left action, $(xy) \cdot v = x \cdot (y \cdot v)$, because permutations compose right to left in this library ($xy$ applies $y$ first); composed the other way, the same formula would give a right action. Permuting coordinates keeps the sum of the coordinates, so $W = \lbrace v \in \mathbb{F}_3^3 : v_1 + v_2 + v_3 = 0 \rbrace$, of order $9$, is a $Q$-module. It contains the line $L = \lbrace (a, a, a) \rbrace$, since $3a = 0$, and every permutation fixes each vector of $L$. Write $\rho = (1\,2\,3)$ and $\tau = (1\,2)$.

$H^1(S_3, W) \ne 0$. Let $w_0 = (1, 0, 0)$ and $d(x) = x \cdot w_0 - w_0$. The coordinates of $d(x)$ sum to $1 - 1 = 0$, so $d$ takes values in $W$, and $d$ is a derivation, being the principal derivation of $-w_0$ in the module $\mathbb{F}_3^3$ (item 2 of [[grp.extensions.derivation]]). Suppose $d = d_b$ with $b \in W$. Then $x \cdot w_0 - w_0 = b - x \cdot b$, that is, $x \cdot (w_0 + b) = w_0 + b$, for every $x$; a vector fixed by every permutation of its coordinates is some $(c, c, c)$, whose coordinates sum to $3c = 0$, while those of $w_0 + b$ sum to $1 + 0 = 1$. So $d$ is not principal, and $[d] \ne 0$.

$H^2(S_3, W) = 0$. By [[grp.extensions.group-from-cocycle]] and [[grp.extensions.split-iff-class-zero]], as above, it is enough that every extension $1 \to W \xrightarrow{\iota} G \xrightarrow{\pi} S_3 \to 1$ with this action splits.

1. *Every lift of $\rho$ has order $3$.* Fix $g_0$ with $\pi(g_0) = \rho$; every lift of $\rho$ is $g = \iota(w)\, g_0$ with $w \in W$. By $(\dagger)$ applied twice, $g^3 = \iota(w + \rho \cdot w + \rho^2 \cdot w)\, g_0^3$, and each coordinate of $w + \rho \cdot w + \rho^2 \cdot w$ is $w_1 + w_2 + w_3 = 0$. So every lift of $\rho$ has the same cube $z = g_0^3$, which lies in $\iota(W)$ since $\rho^3 = e$, and which commutes with $g_0$; so $z = \iota(z_0)$ with $\rho \cdot z_0 = z_0$, and $z_0 \in L$, since a vector fixed by the cyclic shift has equal coordinates. The same computation with $\rho^2$, also a cyclic shift, shows that every lift of $\rho^{-1} = \rho^2$ has one common cube $z'$. Now $g_0^{-1}$ lifts $\rho^{-1}$, so $z' = z^{-1}$. And for a lift $u$ of $\tau$, $u g_0 u^{-1}$ lifts $\tau \rho \tau^{-1} = \rho^{-1}$, so $z' = u z u^{-1} = \iota(\tau \cdot z_0) = z$, since $\tau$ fixes $L$. Hence $z = z^{-1}$, so $z^2 = e$, and $z = e$ because $W$ has odd order. No lift of $\rho$ lies in $\iota(W)$, so each has order $3$.
2. *A lift of $\tau$ of order $2$.* The preimage $\pi^{-1}(\langle \tau \rangle)$ has order $18$, and $\iota(W)$ is an abelian normal subgroup of it of order $9$ and index $2$. By [[grp.extensions.schur-zassenhaus-abelian-kernel]] it has a complement $\lbrace e, u \rbrace$, and $\pi(u) = \tau$.
3. *A lift of $\rho$ inverted by $u$.* For a lift $g$ of $\rho$ put $\varphi(g) = u g^{-1} u^{-1}$, a lift of $\tau \rho^{-1} \tau = \rho$. Since $u^2 = e$, $\varphi(\varphi(g)) = u u g u^{-1} u^{-1} = g$. So $\varphi$ pairs off the $9$ lifts of $\rho$, and since $9$ is odd, some lift $g$ is paired with itself: $u g u^{-1} = g^{-1}$.
4. *The complement.* Let $K = \langle g, u \rangle$. From $u g = g^{-1} u$, $g^3 = e$ and $u^2 = e$, every element of $K$ is $g^i u^j$ with $0 \le i \le 2$ and $0 \le j \le 1$, so $|K| \le 6$. And $\pi(K)$ contains $\rho$ and $\tau$, which generate $S_3$, so $|K| = 6$ and $\pi$ maps $K$ bijectively onto $S_3$. Hence $K \cap \iota(W) = \lbrace e \rbrace$ and $\iota(W) K = G$: $K$ is a complement, and the extension splits.

*The complements.* For each $w \in \mathbb{F}_3^3$, the function $d^w(x) = x \cdot w - w$ takes values in $W$ and is a derivation, as shown for $w_0$ above. Since $d^w - d^{w'} = d^{w - w'}$, two vectors give the same derivation exactly when $x \cdot (w - w') = w - w'$ for every $x$, that is, when $w - w' \in L$; so the $27$ vectors give $9$ derivations. And $d^v$ is principal in $W$ exactly when $v \in W$: if $v \in W$, then $d^v = d_{-v}$ with $-v \in W$; if $d^v = d_b$ with $b \in W$, then $x \cdot (v + b) = v + b$ for every $x$, so $v + b \in L \subseteq W$ and $v \in W$. So $d^w$ and $d^{w'}$ are cohomologous exactly when $w$ and $w'$ have the same coordinate sum, and the $9$ derivations fall into $3$ classes of $3$. That there are no other derivations is not shown here: the script finds $|Z^1(S_3, W)| = 9$, by counting the complements of $W$ in $W \rtimes S_3$, a group of order $54$, and again by linear algebra over $\mathbb{F}_3$. With that count, the complements are the $9$ graphs $\lbrace (x \cdot w - w,\ x) : x \in S_3 \rbrace$, one for each $w$ modulo $L$, and two are conjugate exactly when their vectors $w$ have the same coordinate sum: $3$ classes of $3$, so $|H^1(S_3, W)| = 3$ and $|B^1| = [W : W^{S_3}] = 9 / 3$, as $W^{S_3} = L$. The script checks this list of complements and classes, and confirms $H^2 = 0$ by solving the cocycle identity as linear equations over $\mathbb{F}_3$.

**Techniques.** [[tech.test-against-infinite-groups]]: with $Q$ finite cyclic no finite module can work, so the search tries $\mathbb{Z}$ with the sign action. [[tech.pair-off-with-an-involution]], in the finite example: $g \mapsto u g^{-1} u^{-1}$ pairs off the nine lifts of $\rho$, and a lift paired with itself is inverted by $u$.

**Where else.** [[grp.extensions.false-divisible-kernel-kills-h1]] and [[grp.extensions.false-coprime-without-finiteness]] are other infinite modules where a finite pattern breaks. In the answer splitting comes from $A^Q = 0$, not from a free quotient as in [[grp.extensions.free-quotient-splits]]. [[grp.actions.eg-p-equals-two-by-inverses]], the case $p = 2$ of [[grp.actions.cauchy]], pairs off the elements of a group by $x \mapsto x^{-1}$ as the finite example pairs off lifts.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group whose centre $Z(G)$ has order prime to $[G : Z(G)]$. Prove that $G \cong Z(G) \times G/Z(G)$ and that $G/Z(G)$ has trivial centre. Give an example in which $G$ is not abelian and $Z(G) \ne \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

By item 3 of [[grp.extensions.central-extension]], the inclusion of $Z = Z(G)$ and the quotient map make $G$ a central extension of $Z$ by $G/Z$. Their orders are coprime, so by [[grp.extensions.central-coprime-is-direct]] $Z$ has a normal complement $K$, and $G$ is the internal direct product of $Z$ and $K$, with $K \cong G/Z$ (the quotient map restricted to $K$ is an isomorphism, [[grp.extensions.split-iff-complement]]). So $G \cong Z \times G/Z$.

The centre of a direct product is the product of the centres ([[grp.products.centre-of-product]]), so $Z(G) = Z(Z) \times Z(K) = Z \times Z(K)$ inside $Z \times K$. But $Z(G) = Z = Z \times \lbrace e \rbrace$. Comparing, $Z(K) = \lbrace e \rbrace$, and so $G/Z \cong K$ has trivial centre. $\blacksquare$

*Example.* $G = S_3 \times C_5$. Its centre is $\lbrace e \rbrace \times C_5$, since $S_3$ has trivial centre, of order $5$ and index $6$.

The coprimality cannot be dropped: in $D_4$ the centre has order $2$ and index $4$, and $D_4 / Z(D_4) \cong V_4$ has non-trivial centre.

**Techniques.** None from the registry. The solution applies [[grp.extensions.central-coprime-is-direct]] and computes a centre factor by factor.

**Where else.** [[grp.extensions.eg-groups-over-their-centres]] lists groups as central extensions of their centres; [[grp.cosets.quotient-by-centre-cyclic]] is another restriction on $G/Z(G)$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Prove that every group of order $20$ is a semidirect product $C_5 \rtimes K$ with $|K| = 4$, and that there are exactly five groups of order $20$ up to isomorphism. Tell them apart by an invariant.

<details>
<summary>Solution</summary>

*The shape.* Let $|G| = 20$ and let $P$ be a Sylow $5$-subgroup. The number of Sylow $5$-subgroups is $1$ modulo $5$ and divides $4$ ([[grp.sylow.counting]]), so it is $1$, and $P \cong C_5$ is normal. Its order $5$ is prime to its index $4$, so by [[grp.extensions.schur-zassenhaus-abelian-kernel]] it has a complement $K$, of order $4$, and all complements are conjugate. (A Sylow $2$-subgroup is such a complement too, by the squeeze of item 3.) So $G = PK$ with $P \cap K = \lbrace e \rbrace$, and $G \cong C_5 \rtimes_\varphi K$, where $\varphi : K \to \operatorname{Aut}(C_5)$ is conjugation ([[grp.extensions.split-iff-complement]]). Here $\operatorname{Aut}(C_5) \cong (\mathbb{Z}/5)^\times = \lbrace 1, 2, 3, 4 \rbrace$, cyclic of order $4$ generated by $2$ ([[grp.homs.aut-of-cyclic]]), and $K$ is $C_4$ or $V_4$.

*Changing $\varphi$ by an automorphism of $K$.* If $\alpha \in \operatorname{Aut}(K)$, then $(n, h) \mapsto (n, \alpha(h))$ is an isomorphism $C_5 \rtimes_{\varphi \circ \alpha} K \to C_5 \rtimes_\varphi K$: it is a bijection, and it carries the product $(n\, \varphi(\alpha(h))(m),\ hk)$ to $(n\, \varphi(\alpha(h))(m),\ \alpha(h)\alpha(k))$, the product of $(n, \alpha(h))$ and $(m, \alpha(k))$.

*$K = C_4 = \langle u \rangle$.* $\varphi$ is fixed by $\varphi(u) \in \lbrace 1, 2, 3, 4 \rbrace$. $\varphi(u) = 1$ gives $C_5 \times C_4 \cong C_{20}$. $\varphi(u) = 4 = -1$ gives the dicyclic group $\mathrm{Dic}_5$, in which $u$ inverts $C_5$ and $u^2$ is central. $\varphi(u) = 2$ and $\varphi(u) = 3$ give isomorphic groups, by the remark with $\alpha(u) = u^{-1}$, since $3 = 2^{-1}$ in $(\mathbb{Z}/5)^\times$; this is the Frobenius group $F_{20}$, the maps $z \mapsto \lambda z + \beta$ of $\mathbb{F}_5$ ([[grp.zoo.f20]]).

*$K = V_4$.* Every element of $V_4$ has order at most $2$, so $\varphi(V_4) \le \lbrace 1, 4 \rbrace$. $\varphi$ trivial gives $C_5 \times V_4 \cong C_{10} \times C_2$. A non-trivial $\varphi$ has a kernel of order $2$, one of the three subgroups of order $2$; $\operatorname{Aut}(V_4)$ permutes the three non-identity elements in every way, so any two such $\varphi$ differ by an automorphism of $V_4$, and all give one group: $C_5 \rtimes V_4 \cong D_5 \times C_2$, the dihedral group $D_{10}$ of order $20$.

*Five different groups.* $C_{20}$ is cyclic, $C_{10} \times C_2$ is abelian and not cyclic, and the other three are not abelian. They have $1$ ($\mathrm{Dic}_5$), $5$ ($F_{20}$) and $11$ ($D_{10}$) elements of order $2$: in $\mathrm{Dic}_5$ the only one is $u^2$; in $F_{20}$ the maps $z \mapsto -z + \beta$; in $D_{10}$ the ten reflections and the rotation by half a turn. $\blacksquare$

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]: the complement acts on the normal $C_5$ through $\operatorname{Aut}(C_5) \cong C_4$, and the image decides the group.

**Where else.** [[grp.classification.order-4p]] is the same classification for every prime $p$; [[grp.classification.order-12]] is the case $p = 3$, where the Sylow $3$-subgroup need not be normal; [[grp.solvable.pair-groups-of-order-20-and-42]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.14 form=explore marking=judged level=3 check=attacked -->
**Exercise 14.** Let $p$ be a prime, let $A = \mathbb{F}_p^2$ (column vectors), and let $Q = \langle t \rangle$ of order $p$ act on $A$ by $t (x, y) = (x + y, y)$. Let $G = A \rtimes Q$, of order $p^3$.

(a) For $p = 2$ and $p = 3$, count the complements of $A$ in $G$ and their conjugacy classes.
(b) Find and prove a formula for every $p$.
(c) Explain the difference between $p = 2$ and odd $p$, and identify $G$ in each case.

<details>
<summary>Solution</summary>

**Answer.** For $p = 2$: $2$ complements, $1$ class. For odd $p$: $p^2$ complements, in $p$ classes of $p$.

*The module.* $t^k (x, y) = (x + ky, y)$, by induction on $k$, so the action has order $p$. The norm is $N(x, y) = \sum_{k=0}^{p-1} (x + ky, y) = \big(px + \tbinom{p}{2} y,\ py\big) = \big(\tbinom{p}{2} y,\ 0\big)$ in $\mathbb{F}_p^2$, and $(1 - t)(x, y) = (x, y) - (x + y, y) = (-y, 0)$.

*(a) and (b).* By [[grp.extensions.h1-of-cyclic]] and [[grp.extensions.complements-and-h1]], the number of complements is $|\ker N|$ and the number of classes is $|\ker N| / |(1 - t)A|$. The image $(1 - t)A = \lbrace (c, 0) \rbrace$ always has $p$ elements. For $p$ odd, $p$ divides $\binom{p}{2} = p(p - 1)/2$, so $N = 0$, $\ker N = A$ has $p^2$ elements, and there are $p^2$ complements in $p$ classes. For $p = 2$, $\binom{2}{2} = 1$, so $N(x, y) = (y, 0)$, $\ker N = \lbrace (x, 0) \rbrace$ has $2$ elements, and there are $2$ complements in $1$ class. For $p = 3$: $9$ complements, $3$ classes.

*A check by counting elements.* Multiplying out, $(a, t)^p = (a + t \cdot a + \cdots + t^{p-1} \cdot a,\ t^p) = (N(a), e)$. For $p$ odd, $N = 0$; and every element $(a, t^k)$ with $k \not\equiv 0$ generates the same subgroup as some $(a', t)$ (a suitable power of it), so all $p^3 - p^2$ elements outside $A$ have order $p$. They lie in subgroups of order $p$ meeting $A$ only in $e$, $p - 1$ in each: $(p^3 - p^2)/(p - 1) = p^2$ complements, as found. For $p = 2$, $(a, t)^2 = (N(a), e)$ is the identity only for the two $a$ in $\ker N$, so exactly two elements outside $A$ have order $2$.

*(c).* The difference is whether $p$ divides $\binom{p}{2}$, that is, whether $p$ is odd. For $p = 2$, $G$ has order $8$ and is not abelian ($t$ moves $(0, 1)$). Of the two non-abelian groups of order $8$ ([[grp.classification.order-8]]), $Q_8$ has only one element of order $2$, while $G$ has at least three, the non-identity elements of $A$; so $G \cong D_4$, with $A$ a Klein four-subgroup, as in [[grp.extensions.false-conjugate-complements-need-coprime]]. For $p$ odd, $G$ is not abelian and every element other than $e$ has order $p$: it is the Heisenberg group of unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$ ([[grp.zoo.heisenberg-p]], [[grp.pgroups.order-p-cubed]]).

A reader might go on to a Jordan block of any size $k \le p$ (size more than $p$ gives an action of order more than $p$). Writing $J = t - 1$, the polynomial identity $1 + x + \cdots + x^{p-1} = (x - 1)^{p-1}$ over $\mathbb{F}_p$ gives $N = J^{p-1}$, which is $0$ exactly when $k < p$. So for $k < p$ there are $p^k$ complements in $p$ classes, and at $k = p$, where $A$ is the regular module $\mathbb{F}_p[C_p]$, the complements form one class: $H^1 = 0$. The case $p = 2$ of this exercise is the case $k = p$.

**Techniques.** [[tech.tabulate-and-guess]]: compute $p = 2, 3$, guess that the answer depends on $\binom{p}{2}$ modulo $p$, then prove it.

**Where else.** [[grp.pgroups.order-p-cubed]] sorts the groups of order $p^3$ by the same distinction between $p = 2$ and odd $p$; [[grp.extensions.h2-of-cyclic]] computes the matching $H^2 = A^Q / N(A)$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.derivations-and-schur-zassenhaus.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $G$ be a finite group, $A$ an abelian normal subgroup, and $H$ a subgroup with $A \le H \le G$ and $\gcd(|A|, [G : H]) = 1$. Prove that if $A$ has a complement in $H$, then $A$ has a complement in $G$. (This is Gaschütz's theorem. Note that $|A|$ need not be prime to $[G : A]$.)

<details>
<summary>Solution</summary>

Let $K$ be a complement of $A$ in $H$, so $H = AK = KA$ (as $A$ is normal) and $A \cap K = \lbrace e \rbrace$. Let $m = [G : H]$, which is prime to $|A|$.

*The set.* Let $\mathcal{S}$ be the set of subsets of $G$ of the form $S = r_1 K \cup \cdots \cup r_m K$, where $r_1, \dots, r_m$ is a left transversal of $H$ in $G$ (one element in each left coset of $H$). $\mathcal{S}$ is not empty.

*Each $S \in \mathcal{S}$ is a transversal of $A$.* Let $gA$ be a coset of $A$. Then $g \in r_i H$ for exactly one $i$, and $g = r_i h$ with $h = k a$ ($k \in K$, $a \in A$), so $gA = r_i k A$ and $r_i k \in S \cap gA$. If $r_i k$ and $r_j k'$ lie in the same coset of $A$, they lie in the same coset of $H \ge A$, so $i = j$, and then $k^{-1} k' \in A \cap K = \lbrace e \rbrace$.

*The difference, coset of $H$ by coset of $H$.* Let $S, S' \in \mathcal{S}$ and let $Y$ be a left coset of $H$. The elements of $S$ in $Y$ form one coset $uK$, and those of $S'$ in $Y$ form one coset $u'K$. Since $u, u' \in Y$, $u' = uh$ with $h \in H = AK$, say $h = a k_0$ with $a \in A$, $k_0 \in K$; so $u'K = u a K$. For $k \in K$, the element of $S'$ in the coset $ukA$ is $u a k$, because $u a k = u k (k^{-1} a k) \in ukA$; and $(u a k)(u k)^{-1} = u a u^{-1}$, an element of $A$ that does not depend on $k$. Also it does not depend on the choice of $u$ in $uK$: replacing $u$ by $u k_1$ replaces $a$ by $k_1^{-1} a k_1$ (since $u a K = u k_1 (k_1^{-1} a k_1) K$), and $u k_1 (k_1^{-1} a k_1) (u k_1)^{-1} = u a u^{-1}$. So each coset $Y$ of $H$ gives a well-defined element $b_Y = s' s^{-1} \in A$, for any $s \in S \cap Y$ and the $s' \in S'$ in the same coset of $A$. Put

$$\delta(S, S') = \prod_{Y \in G/H} b_Y \in A .$$

As in Proof B of [[grp.extensions.schur-zassenhaus-abelian-kernel]]: $\delta(S, S')\, \delta(S', S'') = \delta(S, S'')$ and $\delta(S, S) = e$, by taking matching elements $s, s', s''$ in one coset of $A$; $G$ acts on $\mathcal{S}$ by left multiplication, since $g r_1, \dots, g r_m$ is again a left transversal of $H$, and $\delta(gS, gS') = g\, \delta(S, S')\, g^{-1}$, since the matching pairs in $gY$ are $gs, gs'$; and for $a \in A$, the element of $aS$ in the coset $sA$ is $as$, so every $b_Y$ is $a$ and $\delta(S, aS) = a^m$.

*Conclusion.* Since $\gcd(|A|, m) = 1$, $a \mapsto a^m$ is a bijection of $A$ (item 4 of [[grp.extensions.order-kills-cohomology]]). Exactly as in Proof B, the classes of $\mathcal{S}$ under "$\delta(S, S') = e$" carry an action of $G$ on which $A$ acts regularly, and the stabiliser $L$ of one class satisfies $G = AL$ and $A \cap L = \lbrace e \rbrace$. So $L$ is a complement of $A$ in $G$. $\blacksquare$

The proof needs coprimality only for $m = [G : H]$ because the difference is taken once per coset of $H$, not once per coset of $A$: within a coset of $H$, all $|K|$ differences are equal. Taking $H = A$ and $K = \lbrace e \rbrace$ gives back the existence half of the Schur–Zassenhaus theorem.

**Techniques.** [[tech.build-a-set-to-act-on]]: the transversals built from a complement in $H$ are the set tailored to the conclusion. [[tech.bezout-on-exponents]]: $m$-th roots in $A$ exist and are unique.

**Where else.** Proof B of [[grp.extensions.schur-zassenhaus-abelian-kernel]] is the case $H = A$. The same theorem is proved by restriction and corestriction in the cohomology of finite groups. [[grp.nilpotent.abelian-normal-complemented]] gives a different sufficient condition for an abelian normal subgroup to have a complement: that its intersection with the Frattini subgroup is $\lbrace e \rbrace$.

</details>

## Techniques in this lesson

**[[tech.average-over-the-group]]: sum over the group, shift the index, divide by the order.** Used in both items of [[grp.extensions.order-kills-cohomology.proof-sum-the-cocycle-over-one-variable]] (sum over the last variable and reindex), and through it in Proof A of [[grp.extensions.schur-zassenhaus-abelian-kernel]]; in Proof B the product of differences over all cosets is the same sum; Exercise 3 is the reindexing step, and Exercise 8 the division that fails. Where else: [[grp.extensions.maschke]], where a projection is averaged; [[grp.abelian.dual-group]].

**[[tech.choose-a-section-and-measure-its-failure]]: pick representatives and record how far they are from a homomorphism.** Used in Proof A of [[grp.extensions.schur-zassenhaus-abelian-kernel]] and in [[grp.extensions.eg-averaging-in-a4]], where the factor set is measured and then averaged away; in [[grp.extensions.complements-and-h1]] the measuring stick is a fixed homomorphic section and the failure is the cochain $c$. Where else: [[grp.extensions.factor-set]]; [[grp.extensions.transfer]].

**[[tech.split-with-a-section]]: build a homomorphism back from $Q$ by lifting generators and checking relations.** Used in [[grp.extensions.h1-of-cyclic]]: a derivation, that is a homomorphic section $x \mapsto \iota(d(x))\sigma(x)$, is fixed by the lift of the generator $t$, and the relation $t^n = e$ becomes $N(d(t)) = 0$. Where else: [[grp.extensions.free-quotient-splits]]; [[grp.products.internal-semidirect-product]].

**[[tech.build-a-set-to-act-on]]: construct a set whose orbits or fixed points are the objects sought.** Used in Proof B of [[grp.extensions.schur-zassenhaus-abelian-kernel]] (classes of transversals, whose stabilisers are the complements) and in Exercise 15 (transversals built from a complement in an intermediate subgroup). Where else: [[grp.actions.cauchy]]; [[grp.sylow.existence]].

**[[tech.let-the-group-act]]: turn a question into one about an orbit and a stabiliser.** Used in Proof B of [[grp.extensions.schur-zassenhaus-abelian-kernel]] (a point stabiliser is the complement, and stabilisers of points of one orbit are conjugate) and in Exercise 10 (conjugates of a complement counted as an orbit). Where else: [[grp.actions.orbit-stabiliser]]; [[grp.sylow.conjugacy]].

**[[tech.bezout-on-exponents]]: use $1 = um + vn$ to divide by $n$ in a group of order $m$.** Used in item 4 of [[grp.extensions.order-kills-cohomology]], which every coprime argument of the lesson goes through, and in Exercise 15. Where else: [[grp.foundations.order-of-power]]; Exercise 5 of [[lesson.grp.extensions.factor-sets]] ([[x.grp.extensions.factor-sets.05]]).

**[[tech.squeeze-by-coprime-divisibility]]: an order dividing two coprime numbers is $1$.** Used in item 3 of [[grp.extensions.schur-zassenhaus-abelian-kernel]] and in Exercises 4 and 7, to show that a subgroup of the right order is a complement. Where else: [[grp.products.crt]]; [[grp.foundations.commuting-coprime-orders]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: let a complement act on the normal subgroup and read off the image in its automorphism group.** Used in Exercises 5 and 13. Where else: [[grp.classification.order-12]]; [[grp.classification.order-4p]].

**[[tech.test-against-infinite-groups]]: check whether a pattern found by counting survives in an infinite group.** Used in [[grp.extensions.false-divisible-kernel-kills-h1]] ($\mathbb{Q}/\mathbb{Z}$), [[grp.extensions.false-coprime-without-finiteness]] ($\mathbb{Z}/2 \times \mathbb{Z}$) and Exercise 11 ($\mathbb{Z}$ with the sign action, the infinite dihedral group). Where else: [[grp.extensions.free-quotient-splits]]; [[grp.zoo.infinite-dihedral]].

**[[tech.search-the-small-groups-first]]: run through the small groups in turn.** Used in the least-order claims of [[grp.extensions.false-complements-are-conjugate]] and [[grp.extensions.false-conjugate-complements-need-coprime]]. Where else: [[grp.zoo.counterexamples]].

**[[tech.tabulate-and-guess]]: compute small cases and look for the pattern.** Used in Exercise 14. Where else: [[grp.classification.order-up-to-15]].

**[[tech.pair-off-with-an-involution]]: pair the elements of a finite set by a map that is its own inverse; if the set is odd, some element is paired with itself.** Used in the finite example of Exercise 11, where $g \mapsto u g^{-1} u^{-1}$ pairs off the nine lifts of a $3$-cycle and a lift paired with itself is inverted by $u$. Where else: [[grp.actions.eg-p-equals-two-by-inverses]], the case $p = 2$ of [[grp.actions.cauchy]], which pairs each element with its inverse; [[grp.foundations.order-of-element]].

Exercises 1, 2, 6, 8, 9 and 12 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** The action of an extension with abelian kernel ([[grp.extensions.outer-action]]), sections and the bijection between homomorphic sections and complements ([[grp.extensions.section]], [[grp.extensions.split-iff-complement]]), and from [[lesson.grp.extensions.factor-sets]] the cochains, the coboundary map, factor sets and the norm of a cyclic group ([[grp.extensions.two-cocycle]], [[grp.extensions.factor-set]], [[grp.extensions.h2-of-cyclic]]). Proof B of the Schur–Zassenhaus theorem uses only actions and stabilisers ([[grp.actions.stabilisers-conjugate]]).
- **What it is the same idea as.** [[grp.extensions.factor-set]] is the same construction one degree higher. There a section is changed by any cochain $c$, which adds $dc$ to its factor set, and $H^2 = Z^2 / B^2$ classifies extensions; here a homomorphic section is changed by a cochain with $dc = 0$, a derivation, and $H^1 = Z^1 / B^1$ classifies complements up to conjugacy. For a cyclic group the two are computed by the same two maps $N$ and $1 - t$ with kernel and image exchanged ([[grp.extensions.h1-of-cyclic]], [[grp.extensions.h2-of-cyclic]]). [[grp.extensions.maschke]] is the averaging of [[grp.extensions.order-kills-cohomology]] applied to a projection of vector spaces.
- **What it specialises.** [[grp.extensions.schur-zassenhaus-abelian-kernel]] is the abelian case of [[grp.solvable.schur-zassenhaus]], and the general existence proof reduces to it; it is the same statement as the planned [[grp.solvable.schur-zassenhaus-abelian-case]], with the same two proofs.
- **What uses it.** [[grp.extensions.central-coprime-is-direct]] here; the proof that a group with all Sylow subgroups cyclic is metacyclic splits $G$ over $G'$ by it ([[grp.extensions.all-sylow-cyclic]]); Hall's theorems in solvable groups ([[grp.solvable.hall-existence]]). [[grp.extensions.burnside-normal-complement]] produces a normal complement by the transfer, in the pattern of Proof B of [[grp.extensions.central-coprime-is-direct]].
- **What it is easily confused with.** The number of complements with the number of classes ($|Z^1|$ against $|H^1|$); coprimality with the vanishing of $H^1$ (coprimality is sufficient, not necessary); the normal case with the case that is not normal. Each is a false statement above with a witness.
- No connection outside group theory was looked for, beyond the remark that $H^1$ and $H^2$ are the first two cohomology groups of $Q$, which reach far beyond group theory.

## Check record

Written on 5 December 2026, and attacked twice on the same day (rounds 1 and 2 below; round 2 read only the units changed after round 1). Every unit is marked `attacked`; the units whose every concrete claim the script asserts are also marked `script`.

**Script.** `checks/derivations_and_schur_zassenhaus.py` builds every group by its multiplication table (permutation groups, and semidirect products from an explicit action), finds complements as actual subgroups, sorts them into conjugacy classes, and compares the counts with $|Z^1|$ and $|Z^1| / |B^1|$ computed from the module, where derivations are enumerated from their values on generators. It asserts every concrete claim of the units marked `script`: the opening pair (the conjugation formulas $r^{i+2j} s$ and $r^{2j-i} s$, the three and four complements, the one and two classes and the parity classes); the example in $A_4$ (the cosets, the factor set, $c$, the corrected section and that it is the stabiliser of $1$; that composing left to right instead gives the factor set $f(t, t) = (1\,3)(2\,4)$ and the stabiliser of $2$; and, for Proof B's picture, that the transversals fall into four classes whose stabilisers are the complements); the example of order $21$; the false statements on conjugacy in $V_4$ (with the groups of order $1$ to $3$), on the converse in $D_4$ (with every group of order below $8$) and on counting by $H^1$ in $S_3$; and the answers of Exercises 2, 4 (with the fact that no element of $V$ other than $e$ commutes with a whole point stabiliser), 5 and 8.

It also checks instances only, which do not earn the mark: the theorem on cyclic groups for every $\mathbb{Z}/m$ with $m \le 12$ and every action of $C_n$, $n \le 6$, by a unit ($|Z^1| = |\ker N|$, $|B^1| = |(1 - t)A|$); the theorem that $|Q|$ kills cohomology on four modules (with the explicit $a$ and $c$, over every cocycle and derivation), and for the remark after it, on $\mathbb{Q}/\mathbb{Z}$ with the sign action of $C_2$, that on all fractions of denominator at most $24$ the fixed points are $0$ and $1/2$, the norm is $0$, and multiplication by $2$ is onto and not one to one; Proof B's construction on $A_4$ over $V_4$ and $S_3$ over $A_3$ ($\delta(R, aR) = a^n$, $\delta(gR, gS) = g\, \delta(R, S)\, g^{-1}$, $|A|$ classes, stabilisers equal to the complements); the theorem on central extensions for $S_3 \times C_5$ (the complement is $\lbrace g : g^6 = e \rbrace$); the false statement on $A_5$ (no subgroup of order $15$; the least-order claim is argued from cited theorems, not checked); the finite part of the false statement on $\mathbb{Q}/\mathbb{Z}$; Exercise 1 for $2 \le m \le 12$; Exercise 6 for $p = 2, 3, 5, 7$; Exercise 7 for four groups; Exercise 10 for five pairs; for Exercise 11, the finite example ($W^{S_3} = L$, the norms of the two $3$-cycles vanish on $W$, the derivation $x \cdot w_0 - w_0$ is not principal, $9$ complements in $3$ classes in $W \rtimes S_3$, that these are the graphs of $x \mapsto x \cdot w - w$ for the $27$ vectors $w \in \mathbb{F}_3^3$, with equal graphs exactly when $w - w' \in L$ and conjugate graphs exactly when the coordinate sums agree, that $x \mapsto x \cdot v - v$ is principal in $W$ exactly when $v \in W$, every lift of $\rho$ of order $3$, an odd number of lifts of $\rho$ inverted by each involution over $\tau$, and $|Z^1| = 9$, $|B^1| = 3$, $H^2 = 0$ by linear algebra over $\mathbb{F}_3$, after the same linear algebra is tested on three modules with known answers), and that $|H^1| = |H^2| = 3$ for the cyclic group of order $3$ on $W$, but not the infinite answer; Exercise 12 for $S_3 \times C_5$; Exercise 13 for the five groups (their invariants, the isomorphism between the two faithful actions of $C_4$, and the three actions of $V_4$), but not that every group of order $20$ is among them; Exercise 14 for $p = 2, 3, 5$, with its closing remark on Jordan blocks of size $k \le p$ for the same primes; and Exercise 15 for $S_4$ over $V_4$ with $H$ a Sylow $2$-subgroup. The definition, the theorems, the proofs and the remaining false statements and exercises carry `attacked` without `script`: they are general statements that no finite check covers, arguments with no concrete claim, or claims about infinite groups.

### Attack round 1 (5 December 2026)

The attacker read the whole lesson: the front matter, the introduction, every unit (the pair, the definition, the five theorems, the eight proofs with both comparisons, the two examples, the six false statements and Exercises 1 to 15), the Techniques, the Connections and this record. It re-derived the proofs and solutions by hand and recomputed the concrete claims by brute force in its own scripts (groups by multiplication table, and $H^1$ and $H^2$ over $\mathbb{F}_p$ by linear algebra), including Proof B's construction on $A_4$ and on $S_4 \supseteq D_4 \supseteq V$, the involution counts of Exercise 13 and the counts of Exercise 14 for $p = 2, 3, 5$. It raised eight objections: two *errors*, one *unclear* and five *nits*. All eight were checked and accepted; all are fixed, and none is open.

1. [[x.grp.extensions.derivations-and-schur-zassenhaus.11]], error: the paragraph "Why no smaller example" claimed that no smaller example exists, but its argument covers only a finite cyclic $Q$; finite examples exist with $Q$ not cyclic ($S_3$ on the sum-zero vectors of $\mathbb{F}_3^3$, order $54$) or infinite ($\mathbb{Z}/2$ with the trivial action of $\mathbb{Z}$), and the Techniques line suggested that finite modules fail. *Fixed:* the claim of minimality is dropped. The paragraph now says only what its argument gives (with $Q$ finite cyclic and $A$ finite, $|H^1| = |H^2|$, so the module must be infinite), and adds both examples. For $\mathbb{Z}$ on $\mathbb{Z}/2$ it cites the splitting of extensions with free quotient. For $S_3$ on $W$ it proves $H^1 \ne 0$ (the derivation $x \cdot w_0 - w_0$ is not principal) and $H^2 = 0$ (every extension splits: all lifts of $\rho$ share one cube, which must be $e$; Schur–Zassenhaus gives an involution $u$ over $\tau$; pairing off the nine lifts of $\rho$ by $g \mapsto u g^{-1} u^{-1}$ gives one inverted by $u$). The script checks the example by brute force, including $9$ complements in $3$ classes and $H^2 = 0$, as the attacker found. The Techniques line is corrected and [[tech.pair-off-with-an-involution]] is added. No claim is made about the least order of a finite example.
2. [[grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set]], error: "Both halves of the proof use this, and nothing else uses coprimality" was false, since item 3 uses $\gcd(m, n) = 1$ directly through Lagrange's theorem. *Fixed:* the line now says that existence and conjugacy use the bijectivity and nothing else in them uses coprimality, and that item 3 uses coprimality separately, with the attacker's witness ($A$ of order $2$ in $V_4$), which the script asserts. The same imprecision in the comparison after Proof B ("neither proof uses that $A$ is finite beyond …") is narrowed to the proofs of existence and conjugacy.
3. [[grp.extensions.eg-averaging-in-a4]], unclear: every product of permutations depends on the composition convention, which the example did not state. *Fixed:* the example now says that permutations compose right to left, as in the whole library (`lessons/FORMAT.md`, section 9), and that composing the other way gives a different factor set and the stabiliser of $2$. The script asserts the variant too.
4. [[grp.extensions.order-kills-cohomology]], nit: the remark that item 3 needs both halves of "bijection" cited a witness only for one to one. *Fixed:* the remark now cites Exercise 11 ($C_2$ on $\mathbb{Z}$ by sign) for onto in the $H^1$ half, and $\mathbb{Z}$ with the trivial action of $C_2$, with $H^2 \cong \mathbb{Z}/2\mathbb{Z}$, for the $H^2$ half.
5. [[x.grp.extensions.derivations-and-schur-zassenhaus.09]], nit: "Where else" said that Proof B of the Schur–Zassenhaus theorem reduces conjugation by any element to conjugation by a kernel element; it does not. *Fixed:* it now points to Proof A of [[grp.extensions.central-coprime-is-direct]] and Exercise 10(a), keeping the Frattini argument.
6. [[x.grp.extensions.derivations-and-schur-zassenhaus.04]], nit: "no element of $V$ other than $e$ commutes with all of $S_3$" mixed an element of $V$ with elements of the quotient $S_4 / V$. *Fixed:* it now says that no such element commutes with every element of a point stabiliser, with an instance, so that $V^{S_3} = \lbrace e \rbrace$ for the action of $S_4 / V$; the script asserts it.
7. [[x.grp.extensions.derivations-and-schur-zassenhaus.01]], nit: the geometric sentence about lines through vertices and midpoints makes no sense for $m = 2$. *Fixed:* it is restricted to $m \ge 3$.
8. Front matter, nit: the reasons for `grp.extensions.split-extension` and `grp.extensions.section` named uses the text does not make, and the reason for `grp.actions.stabilisers-conjugate` omitted Exercise 4. *Fixed:* the three reasons now name the actual uses. The new solution of Exercise 11 also adds the assumes `grp.extensions.group-from-cocycle`, `grp.extensions.split-iff-class-zero` and `grp.extensions.free-quotient-splits`, and the reason for `grp.extensions.h2-of-cyclic` now covers the remark after the theorem that $|Q|$ kills cohomology.

Changed after round 1: [[x.grp.extensions.derivations-and-schur-zassenhaus.11]] (the paragraph on infinite modules, the finite example, Techniques and Where else); [[grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set]] (the coprimality line); [[grp.extensions.schur-zassenhaus-abelian-kernel.proof-act-on-classes-of-transversals]] (the comparison paragraph after it); [[grp.extensions.eg-averaging-in-a4]]; [[grp.extensions.order-kills-cohomology]]; Exercises 1, 4 and 9; the front matter (assumes reasons, three new assumes, the technique list); and the Techniques section (a paragraph on [[tech.pair-off-with-an-involution]]). All of these were re-attacked in round 2.

### Attack round 2 (5 December 2026)

The second attacker read the units changed after round 1, with the front matter, the introduction with $(\dagger)$, this record and the round-1 report for context. Units examined: [[x.grp.extensions.derivations-and-schur-zassenhaus.11]] (the whole unit: Answer, $H^1$, $H^2$, Complements, the paragraph on infinite modules, the finite example with steps 1 to 4 and the script sentence, Techniques, Where else); [[x.grp.extensions.derivations-and-schur-zassenhaus.01]], [[x.grp.extensions.derivations-and-schur-zassenhaus.04]] and [[x.grp.extensions.derivations-and-schur-zassenhaus.09]]; [[grp.extensions.order-kills-cohomology]] (the statement and the remark after it); [[grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set]]; [[grp.extensions.schur-zassenhaus-abelian-kernel.proof-act-on-classes-of-transversals]] with the comparison after it; [[grp.extensions.eg-averaging-in-a4]]; and the paragraph on [[tech.pair-off-with-an-involution]] in the Techniques section, with that section's closing sentence. It rebuilt $W \rtimes S_3$ by its multiplication table, enumerated $Z^1$, counted and classified the complements by brute force, computed $Z^2$ and $B^2$ over $\mathbb{F}_3$, and recomputed the example in $A_4$ under both conventions. It found all eight round-1 objections resolved and the proof of the finite example correct line by line, and raised four objections: one *unclear* and three *nits*. All four were checked and accepted; all are fixed, and none is open.

1. [[grp.extensions.order-kills-cohomology]], nit: the remark gave a witness for "one to one" only in the $H^1$ half, and that witness's own parenthesis says $H^2$ vanishes there, so a reader could think the $H^2$ half needs only "onto". *Fixed:* the remark adds the attacker's witness, $C_2$ acting on $\mathbb{Q}/\mathbb{Z}$ by sign, where multiplication by $2$ is onto, $A^Q = \lbrace 0, 1/2 + \mathbb{Z} \rbrace$, $N = 0$ and $H^2 \cong \mathbb{Z}/2$ by [[grp.extensions.h2-of-cyclic]] (checked: $2a = 0$ and $-a = a$ both mean $a \in \lbrace 0, 1/2 \rbrace$, and $a + (-a) = 0$). It also says that the earlier witness has the trivial action. The script samples the new witness; the front-matter reason for [[grp.extensions.h2-of-cyclic]] names it.
2. [[x.grp.extensions.derivations-and-schur-zassenhaus.11]], unclear: "with a cyclic $Q$, $H^2 = 0$ forces $H^1 = 0$" dropped the word "finite", and $Q = \mathbb{Z}$ on $\mathbb{Z}/2$, given next, is a cyclic counterexample to the sentence as written. *Fixed:* it now reads "with a finite cyclic $Q$ and a finite module", and concludes that an example with $Q$ finite cyclic needs an infinite module.
3. [[x.grp.extensions.derivations-and-schur-zassenhaus.11]], nit: the exercise asks for all complements and their classes, and for the finite example the text gave only the script's count. *Fixed:* a paragraph now lists them: the graphs of $x \mapsto x \cdot w - w$, $w \in \mathbb{F}_3^3$, equal exactly when $w - w' \in L$, conjugate exactly when the coordinate sums agree, with both facts proved by hand. The attacker's remark that this proves $|H^1| = 3$ by hand is not taken over: the hand argument gives $9$ derivations in $3$ classes, and that there are no others rests on the script's count $|Z^1| = 9$; the text says so. The script asserts the list and the classes.
4. Techniques section ([[tech.pair-off-with-an-involution]]) and the Where else of [[x.grp.extensions.derivations-and-schur-zassenhaus.11]], nit: both cited [[grp.actions.cauchy]] as pairing off by an involution, but its proofs act by $C_p$ on $p$-tuples, by the class equation, and on subsets. *Fixed:* checked in the actions cluster, where pairing with inverses is the example [[grp.actions.eg-p-equals-two-by-inverses]], the case $p = 2$; both places now cite that example as the case $p = 2$ of Cauchy's theorem. The same citation of [[grp.actions.cauchy]] stood in [[lesson.grp.extensions.transfer]], where the orchestrating session of this cluster corrected it in the same way, and stands in the technique registry, which belongs to others; a request to correct it is in this cluster's proposals.

Changed after round 2, and so not re-attacked: [[grp.extensions.order-kills-cohomology]] (the remark after the theorem); [[x.grp.extensions.derivations-and-schur-zassenhaus.11]] (the paragraph on infinite modules, a new paragraph listing the complements of the finite example, and Where else); the Techniques section (the Where else of [[tech.pair-off-with-an-involution]]); the front matter (the reason for [[grp.extensions.h2-of-cyclic]], and `checks.attack`); and this record. No unit is disputed.
