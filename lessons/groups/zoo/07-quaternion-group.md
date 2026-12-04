---
id: lesson.grp.zoo.quaternion-group
title: The quaternion group Q_8
cluster: grp.zoo
state: draft
assumes:
  - id: grp.cosets.lagrange
    reason: The proof of the subgroup lattice lists subgroups by their possible orders 1, 2, 4, 8, and the generators theorem uses that a subgroup strictly containing one of order 4 has order 8.
  - id: grp.cosets.index-two-normal
    reason: Proof A of the Hamiltonian property shows that the three subgroups of order 4 are normal because they have index 2.
  - id: grp.cosets.centre
    reason: The centre is computed in an example, and Proof A of the Hamiltonian property uses that a subgroup inside the centre is normal.
  - id: grp.cosets.dedekind-group
    reason: The Hamiltonian property of Q_8 is stated in the terms defined there, a group all of whose subgroups are normal.
  - id: grp.cosets.quotient-group
    reason: The central quotient Q_8 / Z(Q_8) is identified as a Klein four-group, and Exercise 9 lists every quotient of Q_8.
  - id: grp.free.presentation
    reason: The generators theorem shows that a group given by two generators and three relations is Q_8, and the first proof of the automorphism count defines automorphisms by images of generators through that presentation.
  - id: grp.homs.inner-automorphisms
    reason: The automorphism theorem identifies the inner automorphisms with the central quotient, using Inn(G) isomorphic to G / Z(G).
  - id: grp.actions.orbit-stabiliser
    reason: The proof of the permutation-degree theorem turns a trivial stabiliser into an orbit of 8 points.
  - id: grp.permutations.cayley
    reason: The permutation-degree theorem says Q_8 does embed in S_8, by the regular action.
  - id: grp.zoo.d4
    reason: The pair, the comparison theorem and two false statements set Q_8 beside the symmetries of the square, whose centre, classes and subgroups are taken from there.
  - id: grp.zoo.v4
    reason: The central quotient is recognised as a Klein four-group, a group of order 4 in which every element squares to the identity.
  - id: grp.linear.order-of-gl
    reason: Proof B of the automorphism theorem uses that GL_2(F_3) has 48 elements.
  - id: grp.classification.order-8
    reason: Exercise 4(c) uses that the non-abelian groups of order 8 are D_4 and Q_8.
  - id: grp.pgroups.unique-subgroup-of-order-p
    reason: A false statement shows that the theorem there needs p odd, with Q_8 as the witness for p = 2.
  - id: grp.products.complement
    reason: The false statement about semidirect products shows that no non-trivial subgroup of Q_8 has a complement.
techniques: [tech.search-the-small-groups-first, tech.count-elements-by-order, tech.distinguish-by-an-invariant, tech.rewrite-to-a-normal-form, tech.pin-down-a-map-by-generator-images, tech.define-on-generators-and-check-relations, tech.realise-inside-a-concrete-group, tech.identify-by-a-faithful-action-and-order, tech.act-on-lines, tech.rule-out-a-complement-by-element-orders, tech.let-the-group-act, tech.compare-sizes-to-force-equality]
connections:
  - from: grp.zoo.q8
    rel: specialises
    to: grp.zoo.dicn
    reason: Q_8 is the dicyclic group of order 8; the lesson on dicyclic groups shows this from the presentation a^4 = e, a^2 = b^2, b a b^-1 = a^-1 proved here.
  - from: grp.zoo.q8-hamiltonian
    rel: illuminates
    to: grp.cosets.dedekind-group
    reason: Q_8 is the smallest non-abelian group all of whose subgroups are normal, so it separates "every subgroup is normal" from "abelian".
  - from: grp.zoo.q8-versus-d4
    rel: contrasts-with
    to: grp.zoo.d4
    reason: The two non-abelian groups of order 8 share order, class sizes, centre and central quotient, and differ in the number of involutions (1 against 5) and of subgroups (6 against 10).
  - from: grp.zoo.false-unique-subgroup-of-order-p-means-cyclic
    rel: contrasts-with
    to: grp.pgroups.unique-subgroup-of-order-p
    reason: The theorem holds for odd p; Q_8 has one subgroup of order 2 and is not cyclic.
  - from: grp.zoo.q8-automorphisms
    rel: uses
    to: grp.zoo.gl2-f3
    reason: Proof B realises Q_8 as a normal subgroup of GL_2(F_3), and conjugation gives Aut(Q_8) as GL_2(F_3) modulo its scalars.
  - from: grp.zoo.q8
    rel: illuminates
    to: grp.zoo.sl2-f3
    reason: Q_8 is the set of elements of SL_2(F_3) with fourth power the identity, a normal subgroup with quotient of order 3 (Proof B and Exercise 14).
checks:
  scripts: [checks/q8.py]
  attack: {date: 2026-12-04, objections: 0, open: 0, note: "not yet attacked"}
---

# The quaternion group $Q_8$

Throughout, $I$ is the $2 \times 2$ identity matrix and $i$ is a square root of $-1$ in $\mathbb{C}$. The group $Q_8$ is first met here as eight explicit complex matrices, so that every claim can be checked by multiplying. Its letters $1, -1, i, j, k$, the names Hamilton gave to the units of the quaternions, appear in the exercises. The dihedral group $D_4$ of order $8$ is the group of symmetries of a square ([[grp.zoo.d4]]), with $r$ a quarter turn and $s$ a reflection.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-q8-and-d4 check=script -->
**Two non-abelian groups of order 8, put through the same three tests.**

*Case 1: eight matrices.* Let

$$A = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad C = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix},$$

and consider the eight matrices $\pm I, \pm A, \pm B, \pm C$ under matrix multiplication. Multiplying out gives $A^2 = B^2 = C^2 = -I$ and $AB = C$ but $BA = -C$; the whole table is constructed below ([[grp.zoo.q8-multiplication]]).

- *Centre.* $-I$ commutes with every matrix. None of $\pm A, \pm B, \pm C$ commutes with everything, since $AB \ne BA$, $AC \ne CA$ and $BC \ne CB$. So the centre is $\lbrace I, -I \rbrace$.
- *Central quotient.* There are four cosets of the centre, $\lbrace \pm I \rbrace$, $\lbrace \pm A \rbrace$, $\lbrace \pm B \rbrace$, $\lbrace \pm C \rbrace$. Every matrix squares to $I$ or $-I$, so every coset squares to the identity coset: the quotient is a group of order $4$ in which every element squares to the identity.
- *Solutions of $X^2 = I$.* Only $I$ and $-I$. The other six square to $-I$.

*Case 2: the symmetries of a square.* Label the corners $1, 2, 3, 4$ anticlockwise; $r = (1\,2\,3\,4)$ and $s = (2\,4)$, and the eight symmetries are $e, r, r^2, r^3, s, rs, r^2 s, r^3 s$.

- *Centre.* $r^2$, the half turn, commutes with every symmetry; $r$ does not commute with $s$, and no reflection commutes with $r$. So the centre is $\lbrace e, r^2 \rbrace$.
- *Central quotient.* Four cosets, $\lbrace e, r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$. Every symmetry squares to $e$ or $r^2$, so again the quotient has order $4$ and every element squares to the identity.
- *Solutions of $x^2 = e$.* Six: $e$, $r^2$ and the four reflections.

**Prompt.** The first two tests give the same answers for both groups. Does the third? What does that say about whether the two groups are isomorphic, and about how much the centre and the central quotient together determine a group?

<details>
<summary>What the two cases share</summary>

Both groups have order $8$, a centre of order $2$, and a central quotient of order $4$ in which every element squares to the identity, that is a Klein four-group ([[grp.zoo.v4]]). The third test separates them: an isomorphism carries solutions of $x^2 = e$ to solutions of $x^2 = e$, and there are $2$ in the first group and $6$ in the second. So the groups are not isomorphic, although each is built from a central subgroup of order $2$ with the same quotient. Knowing a normal subgroup and its quotient does not determine the group; the matrix group is the one in which the extension is "as twisted as possible", with only one element of order $2$. This is [[grp.zoo.q8-versus-d4]].

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.q8 check=script -->
**Definition (the quaternion group).** Let $A$, $B$, $C$ be the complex matrices

$$A = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad C = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}.$$

The *quaternion group* is the set

$$Q_8 = \lbrace I, -I, A, -A, B, -B, C, -C \rbrace$$

of eight distinct matrices, with matrix multiplication. That it is a group is the next theorem. Any group isomorphic to it is also called a quaternion group and written $Q_8$; in the abstract group the elements are often written $1, -1, i, -i, j, -j, k, -k$, with $i, j, k$ in the places of $A, B, C$. Each of the eight matrices has determinant $1$.

<!-- unit: kind=theorem id=grp.zoo.q8-multiplication check=script -->
**Theorem (the multiplication of $Q_8$).**

1. $A^2 = B^2 = C^2 = -I$, and $ABC = -I$.
2. $AB = C$, $BC = A$, $CA = B$, while $BA = -C$, $CB = -A$, $AC = -B$.
3. $-I$ commutes with every $2 \times 2$ matrix, and for all matrices $X, Y$: $(-X)Y = X(-Y) = -(XY)$ and $(-X)(-Y) = XY$.
4. $Q_8$ is closed under multiplication and under inverses, so it is a subgroup of $GL_2(\mathbb{C})$ of order $8$. Its identity is $I$; $I$ and $-I$ are their own inverses, and the inverse of each of $\pm A, \pm B, \pm C$ is its negative.
5. Its full multiplication table, row times column, is:

| $\cdot$ | $I$ | $-I$ | $A$ | $-A$ | $B$ | $-B$ | $C$ | $-C$ |
|---|---|---|---|---|---|---|---|---|
| $I$ | $I$ | $-I$ | $A$ | $-A$ | $B$ | $-B$ | $C$ | $-C$ |
| $-I$ | $-I$ | $I$ | $-A$ | $A$ | $-B$ | $B$ | $-C$ | $C$ |
| $A$ | $A$ | $-A$ | $-I$ | $I$ | $C$ | $-C$ | $-B$ | $B$ |
| $-A$ | $-A$ | $A$ | $I$ | $-I$ | $-C$ | $C$ | $B$ | $-B$ |
| $B$ | $B$ | $-B$ | $-C$ | $C$ | $-I$ | $I$ | $A$ | $-A$ |
| $-B$ | $-B$ | $B$ | $C$ | $-C$ | $I$ | $-I$ | $-A$ | $A$ |
| $C$ | $C$ | $-C$ | $B$ | $-B$ | $-A$ | $A$ | $-I$ | $I$ |
| $-C$ | $-C$ | $C$ | $-B$ | $B$ | $A$ | $-A$ | $I$ | $-I$ |

A rule that remembers item 2: write $A, B, C$ round a circle in that order. The product of two of them taken in the circle's order is the third; taken against it, minus the third.

<!-- unit: kind=theorem id=grp.zoo.q8-generators check=script -->
**Theorem (generators and a presentation).**

1. Any two of $A$, $B$, $C$ generate $Q_8$. More generally, if $x, y \in Q_8$ have order $4$ and $y \notin \langle x \rangle$, then $\langle x, y \rangle = Q_8$.
2. No single element generates $Q_8$: the orders of its elements are $1$ ($I$), $2$ ($-I$) and $4$ (the other six). So each of $\lbrace A, B \rbrace$, $\lbrace B, C \rbrace$, $\lbrace A, C \rbrace$ is a minimal generating set: it generates, and no proper subset does.
3. $Q_8$ has the presentation

$$Q_8 \cong \langle a, b \mid a^4 = e,\ a^2 = b^2,\ b a b^{-1} = a^{-1} \rangle ,$$

by an isomorphism sending $a \mapsto A$ and $b \mapsto B$. Every element of the presented group is $a^m b^n$ for exactly one pair with $0 \le m < 4$ and $0 \le n < 2$.

<!-- unit: kind=theorem id=grp.zoo.q8-subgroup-lattice check=script -->
**Theorem (the subgroups of $Q_8$).** $Q_8$ has exactly six subgroups:

$$\lbrace I \rbrace, \quad \lbrace \pm I \rbrace, \quad \lbrace \pm I, \pm A \rbrace = \langle A \rangle, \quad \lbrace \pm I, \pm B \rbrace = \langle B \rangle, \quad \lbrace \pm I, \pm C \rbrace = \langle C \rangle, \quad Q_8 .$$

$-I$ is the only element of order $2$, and it lies in every subgroup other than $\lbrace I \rbrace$. Ordered by inclusion, the subgroups form a chain $\lbrace I \rbrace < \lbrace \pm I \rbrace$, then three incomparable subgroups of order $4$, each containing $\lbrace \pm I \rbrace$, then $Q_8$; any two of the subgroups of order $4$ meet in $\lbrace \pm I \rbrace$ and together generate $Q_8$.

<!-- unit: kind=theorem id=grp.zoo.q8-hamiltonian check=script -->
**Theorem ($Q_8$ is Hamiltonian).** Every subgroup of $Q_8$ is normal, and $Q_8$ is not abelian. In the language of [[grp.cosets.dedekind-group]], $Q_8$ is a non-abelian group all of whose subgroups are normal. Stronger: for all $g, x \in Q_8$, the conjugate $g x g^{-1}$ is $x$ or $x^{-1}$.

<!-- unit: kind=theorem id=grp.zoo.q8-classes-and-centre check=script -->
**Theorem (classes, centre, derived subgroup, central quotient).**

1. The conjugacy classes of $Q_8$ are $\lbrace I \rbrace$, $\lbrace -I \rbrace$, $\lbrace A, -A \rbrace$, $\lbrace B, -B \rbrace$, $\lbrace C, -C \rbrace$; so the class sizes are $1, 1, 2, 2, 2$.
2. The centre is $Z(Q_8) = \lbrace I, -I \rbrace$.
3. Every commutator $x y x^{-1} y^{-1}$ is $I$ or $-I$, and $ABA^{-1}B^{-1} = -I$; so the derived subgroup is $\lbrace I, -I \rbrace$ as well.
4. The central quotient $Q_8 / Z(Q_8)$ is a Klein four-group.

<!-- unit: kind=theorem id=grp.zoo.q8-versus-d4 check=script -->
**Theorem ($Q_8$ and $D_4$).** $Q_8$ and $D_4$ both have order $8$, class sizes $1, 1, 2, 2, 2$, a centre of order $2$ and a central quotient isomorphic to $V_4$. They are not isomorphic: $Q_8$ has one element of order $2$ and $D_4$ has five; $Q_8$ has six subgroups and $D_4$ has ten.

<!-- unit: kind=theorem id=grp.zoo.q8-automorphisms check=script -->
**Theorem (the automorphisms of $Q_8$).**

1. For each ordered pair $(x, y)$ of elements of order $4$ with $y \ne \pm x$ there is exactly one automorphism of $Q_8$ with $A \mapsto x$ and $B \mapsto y$, and every automorphism arises in this way. So $\operatorname{Aut}(Q_8)$ has $6 \times 4 = 24$ elements.
2. The inner automorphisms are the identity and the three maps that fix one of $A, B, C$ and negate the other two. They form a Klein four-group, isomorphic to $Q_8 / Z(Q_8)$.
3. Every automorphism permutes the three subgroups $\langle A \rangle, \langle B \rangle, \langle C \rangle$ of order $4$. This gives a homomorphism from $\operatorname{Aut}(Q_8)$ onto $S_3$ whose kernel is the group of inner automorphisms.
4. $\operatorname{Aut}(Q_8) \cong S_4$.

<!-- unit: kind=theorem id=grp.zoo.q8-minimal-permutation-degree check=script -->
**Theorem (the smallest permutation representation).** If $Q_8$ acts faithfully on a set $X$, then some point of $X$ has trivial stabiliser, so some orbit has exactly $8$ points and $|X| \ge 8$. Consequently $Q_8$ is not isomorphic to a subgroup of $S_n$ for any $n < 8$. It is isomorphic to a subgroup of $S_8$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.q8-multiplication.proof-multiply-the-matrices of=grp.zoo.q8-multiplication check=script -->
**Proof of the multiplication theorem.**

*Idea.* Nine products of $A, B, C$ by one another are computed by hand. Every other entry of the table follows from them by moving minus signs, because $-I$ is central.

*The nine products.* Multiplying rows by columns, with $i^2 = -1$:

$$\begin{aligned}
A^2 &= \begin{pmatrix} i^2 & 0 \\ 0 & (-i)^2 \end{pmatrix} = -I, &
B^2 &= \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix} = -I, &
C^2 &= \begin{pmatrix} i^2 & 0 \\ 0 & i^2 \end{pmatrix} = -I, \\
AB &= \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} = C, &
BC &= \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix} = A, &
CA &= \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} = B, \\
BA &= \begin{pmatrix} 0 & -i \\ -i & 0 \end{pmatrix} = -C, &
CB &= \begin{pmatrix} -i & 0 \\ 0 & i \end{pmatrix} = -A, &
AC &= \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} = -B .
\end{aligned}$$

For instance, the top-right entry of $CA$ is $0 \cdot 0 + i \cdot (-i) = 1$ and its bottom-left entry is $i \cdot i + 0 \cdot 0 = -1$. Then $ABC = (AB)C = C^2 = -I$. This proves items 1 and 2.

*Signs.* $-I$ is the scalar matrix $(-1)I$, and a scalar matrix commutes with every matrix. For any $X, Y$, $(-X)Y = ((-I)X)Y = (-I)(XY) = -(XY)$, and $X(-Y) = X(-I)Y = (-I)XY = -(XY)$ because $-I$ commutes with $X$. Applying both, $(-X)(-Y) = XY$. This is item 3.

*The table.* Every element of $Q_8$ is $\varepsilon X$ with $\varepsilon \in \lbrace 1, -1 \rbrace$ and $X \in \lbrace I, A, B, C \rbrace$. By item 3, $(\varepsilon X)(\delta Y) = \varepsilon\delta\, (XY)$. The products $XY$ with $X$ or $Y$ equal to $I$ are immediate, and the other nine are listed above. So every product of two elements of $Q_8$ is $\pm$ one of $I, A, B, C$, that is, lies in $Q_8$; and the table in item 5 is filled in by this rule. For example the entry in row $-B$, column $C$ is $(-1)(BC) = -A$.

*Inverses.* From the table, $I \cdot I = I$ and $(-I)(-I) = I$; for $X \in \lbrace A, B, C \rbrace$, $X(-X) = -X^2 = -(-I) = I$ and likewise $(-X)X = I$. So every element of $Q_8$ has its inverse in $Q_8$: $\pm I$ are their own inverses and the inverse of $\pm X$ is $\mp X$. The eight matrices are invertible (determinant $1$), so $Q_8$ is a subset of $GL_2(\mathbb{C})$ containing $I$ and closed under products and inverses, a subgroup by the subgroup test ([[grp.foundations.subgroup]]). This is item 4. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]].
*Packaging.* Direct: computation, then a sign rule that reduces 64 products to 9.

<!-- unit: kind=proof id=grp.zoo.q8-generators.proof-normal-form-from-the-relations of=grp.zoo.q8-generators check=script -->
**Proof of the generators theorem.**

*Idea.* Two elements of order $4$ that are not $\pm$ each other already give $-I$ and their product, and so all eight elements. For the presentation, the relations let every word be pushed into the shape $a^m b^n$; there are at most eight such shapes, and the matrices show that all eight are different.

*Item 1.* $\langle A, B \rangle$ contains $A$, $B$, $AB = C$ and $A^2 = -I$, so it contains the negatives $-A = (-I)A$, $-B$, $-C$ and $I$: all eight elements. In the same way $\langle B, C \rangle \ni BC = A$ and $\langle A, C \rangle \ni CA = B$, and each contains $-I$ as a square. For the general form: $\langle x \rangle$ has order $4$; $\langle x, y \rangle$ contains $\langle x \rangle$ and also $y \notin \langle x \rangle$, so its order is greater than $4$. By Lagrange's theorem ([[grp.cosets.lagrange]]) its order divides $8$, so it is $8$, and $\langle x, y \rangle = Q_8$.

*Item 2.* By the table, $(-I)^2 = I$ and every $\pm X$ with $X \in \lbrace A, B, C \rbrace$ squares to $-I \ne I$ and has fourth power $I$. So the orders are as stated, a cyclic subgroup has at most $4$ elements, and no single element generates. With item 1 this shows each listed pair is a minimal generating set.

*Item 3.* Let $G$ be the group presented by generators $a, b$ and relations $a^4 = e$, $a^2 = b^2$, $bab^{-1} = a^{-1}$ ([[grp.free.presentation]]).

*Step 1: $G$ has at most $8$ elements.* From the relations, $b^4 = (b^2)^2 = (a^2)^2 = a^4 = e$, so $a^{-1} = a^3$ and $b^{-1} = b^3$; hence every element of $G$ is a product of copies of $a$ and $b$, with no inverses needed. From $bab^{-1} = a^{-1}$ we get $ba = a^{-1} b$. Let $S$ be the set of the eight words $a^m b^n$ with $0 \le m < 4$ and $0 \le n < 2$. $S$ contains $e = a^0 b^0$. Multiplying an element of $S$ on the right by a generator stays in $S$:

- $a^m b^0 \cdot a = a^{m+1}$, and $a^m b \cdot a = a^m (ba) = a^m a^{-1} b = a^{m-1} b$;
- $a^m b^0 \cdot b = a^m b$, and $a^m b \cdot b = a^m b^2 = a^m a^2 = a^{m+2}$;

with exponents of $a$ read modulo $4$, as $a^4 = e$ allows. By induction on the length of a product of generators, every such product lies in $S$, so $G = S$ and $|G| \le 8$.

*Step 2: a homomorphism onto $Q_8$.* The matrices satisfy the relations: $A^4 = (-I)^2 = I$, $A^2 = -I = B^2$, and $BAB^{-1} = BA(-B) = -(BA)B = CB = -A = A^{-1}$, using item 2 of [[grp.zoo.q8-multiplication]]. So there is a homomorphism $\theta \colon G \to Q_8$ with $\theta(a) = A$ and $\theta(b) = B$ ([[grp.free.presentation]]). Its image is a subgroup containing $A$ and $B$, which is $Q_8$ by item 1.

*Step 3.* $\theta$ maps $G$, of at most $8$ elements, onto $Q_8$, of $8$ elements. So $|G| = 8$ and $\theta$ is a bijection, an isomorphism. The eight words of $S$ are then distinct, since $|S| \ge |G| = 8$ and $S$ has at most eight words. $\blacksquare$

*Uses.* [[grp.zoo.q8-multiplication]], [[grp.cosets.lagrange]], [[grp.free.presentation]].
*Packaging.* Direct. Step 1 is an induction on word length; Step 3 compares sizes.

<!-- unit: kind=proof id=grp.zoo.q8-subgroup-lattice.proof-list-by-order of=grp.zoo.q8-subgroup-lattice check=script -->
**Proof of the subgroup list.**

*Idea.* Sort the possible subgroups by order. There is only one element of order $2$, so there is no room for a subgroup of order $4$ that is not cyclic.

By Lagrange's theorem ([[grp.cosets.lagrange]]) a subgroup $H$ of $Q_8$ has order $1$, $2$, $4$ or $8$. By item 2 of [[grp.zoo.q8-generators]], $-I$ is the only element of order $2$.

- *Order $1$ or $8$:* $\lbrace I \rbrace$ and $Q_8$.
- *Order $2$:* a group of order $2$ is $\lbrace I, t \rbrace$ with $t$ of order $2$, so $t = -I$.
- *Order $4$:* a group of order $4$ is cyclic or has three elements of order $2$ ([[grp.zoo.v4]]). The second is impossible here. So $H = \langle x \rangle$ with $x$ of order $4$, that is $x \in \lbrace \pm A, \pm B, \pm C \rbrace$. Since $\langle -X \rangle = \langle X^{-1} \rangle = \langle X \rangle$, there are three such subgroups, and $\langle X \rangle = \lbrace I, X, X^2, X^3 \rbrace = \lbrace I, X, -I, -X \rbrace$.

That is six subgroups. Every $x \ne I$ in $Q_8$ has $x = -I$ or $x^2 = -I$, so a subgroup containing some $x \ne I$ contains $-I$. Two distinct subgroups of order $4$ meet in a subgroup containing $-I$ that is not of order $4$, which is $\lbrace \pm I \rbrace$; they generate a subgroup strictly containing one of order $4$, which is $Q_8$ by Lagrange's theorem. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.q8-generators]], [[grp.zoo.v4]].
*Packaging.* Direct: a case split on the order.

<!-- unit: kind=proof id=grp.zoo.q8-hamiltonian.proof-index-two-or-central of=grp.zoo.q8-hamiltonian check=script -->
**Proof A that every subgroup of $Q_8$ is normal: index two or central.**

*Idea.* Go through the six subgroups of [[grp.zoo.q8-subgroup-lattice]]; each is normal for a reason that has nothing to do with $Q_8$ in particular.

$\lbrace I \rbrace$ and $Q_8$ are normal in any group. $\lbrace \pm I \rbrace$ lies in the centre, since $-I$ commutes with every matrix; a subgroup $H$ inside the centre is normal, because $g h g^{-1} = h g g^{-1} = h$ for $h \in H$ ([[grp.cosets.centre]]). Each of $\langle A \rangle, \langle B \rangle, \langle C \rangle$ has $4$ elements, so index $2$, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]). Finally $AB = C \ne -C = BA$, so $Q_8$ is not abelian. $\blacksquare$

*Uses.* [[grp.zoo.q8-subgroup-lattice]], [[grp.cosets.centre]], [[grp.cosets.index-two-normal]].
*Packaging.* Direct: a case check over the list of subgroups.

<!-- unit: kind=proof id=grp.zoo.q8-hamiltonian.proof-conjugates-are-the-element-or-its-inverse of=grp.zoo.q8-hamiltonian check=script -->
**Proof B: every conjugate of an element is the element or its inverse.**

*Idea.* Any two elements of $Q_8$ either commute or anticommute. So conjugating $x$ gives $x$ or $-x$, and $-x$ is $x^{-1}$ whenever the two differ. A subgroup contains the inverses of its elements, so it is closed under conjugation. No list of subgroups is needed.

Let $g, x \in Q_8$. If $g$ or $x$ is $\pm I$, then $g$ and $x$ commute (item 3 of [[grp.zoo.q8-multiplication]]) and $g x g^{-1} = x$. Otherwise $g = \varepsilon X$ and $x = \delta Y$ with signs $\varepsilon, \delta$ and $X, Y \in \lbrace A, B, C \rbrace$. If $X = Y$ then $g = \pm x$ commutes with $x$, and $g x g^{-1} = x$. If $X \ne Y$, item 2 of [[grp.zoo.q8-multiplication]] gives $XY = -YX$, and moving the signs out (item 3) gives $gx = -xg$. Then $g x g^{-1} = -x g g^{-1} = -x$. Since $x^2 = -I$, $x \cdot (-x) = -x^2 = I$, so $-x = x^{-1}$. In every case $g x g^{-1} \in \lbrace x, x^{-1} \rbrace$.

Now let $H \le Q_8$, $g \in Q_8$, $h \in H$. Then $g h g^{-1}$ is $h$ or $h^{-1}$, and both lie in $H$. So $g H g^{-1} \subseteq H$ for every $g$, and $H$ is normal ([[grp.cosets.normal-subgroup]]). As in Proof A, $AB \ne BA$. $\blacksquare$

*Uses.* [[grp.zoo.q8-multiplication]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct: an elementwise statement, then a one-line consequence for subgroups.

**Comparing the two proofs.** Proof A needs the complete list of subgroups and two general facts (central subgroups and subgroups of index $2$ are normal); it says nothing about why $Q_8$ in particular is Hamiltonian, since $D_4$ also has a centre of order $2$ and three subgroups of index $2$, and the difference lies entirely in the five subgroups of order $2$ that $D_4$ has and $Q_8$ lacks. Proof B needs no list and proves more: every inner automorphism sends each element to itself or its inverse, so every cyclic subgroup is normal, and through cyclic subgroups every subgroup. Proof B is the one that generalises: the same elementwise check shows that $Q_8 \times C_2$ is Hamiltonian (Exercise 11), where a list of subgroups would be long. The two ideas are different: one checks subgroups, the other checks elements.

<!-- unit: kind=proof id=grp.zoo.q8-classes-and-centre.proof-conjugate-by-the-generators of=grp.zoo.q8-classes-and-centre check=script -->
**Proof of the classes, centre, derived subgroup and central quotient.**

*Idea.* Proof B above confines every class to $\lbrace x, x^{-1} \rbrace$; one conjugation in each case shows the class is that whole set.

*Classes.* $\pm I$ commute with everything, so each is a class on its own. For $X \in \lbrace A, B, C \rbrace$, the class of $X$ lies in $\lbrace X, X^{-1} \rbrace = \lbrace X, -X \rbrace$ by [[grp.zoo.q8-hamiltonian.proof-conjugates-are-the-element-or-its-inverse]], and it is all of that set because $X$ anticommutes with some $Y \in \lbrace A, B, C \rbrace$, $Y \ne X$, giving $Y X Y^{-1} = -X$. The class of $-X$ is the same set.

*Centre.* An element is central exactly when its class has one element ([[grp.cosets.centre]]). So $Z(Q_8) = \lbrace I, -I \rbrace$. The example [[grp.zoo.eg-q8-centre]] reaches this directly.

*Derived subgroup.* For $x, y \in Q_8$, $x y x^{-1} y^{-1} = (x y x^{-1}) y^{-1}$, and $x y x^{-1} \in \lbrace y, y^{-1} \rbrace$, so the commutator is $y y^{-1} = I$ or $y^{-1} y^{-1} = y^{-2}$, which is $I$ or $-I$ by item 2 of [[grp.zoo.q8-generators]]. And $A B A^{-1} B^{-1} = AB(-A)(-B) = ABAB = C \cdot C = -I$. So the commutators are exactly $I$ and $-I$, and the subgroup they generate is $\lbrace \pm I \rbrace$ ([[grp.solvable.derived-subgroup]]).

*Central quotient.* $Q_8 / Z(Q_8)$ has $8/2 = 4$ elements ([[grp.cosets.quotient-group]]). For $x \in Q_8$, $x^2 \in \lbrace I, -I \rbrace = Z(Q_8)$, so $(x Z(Q_8))^2 = x^2 Z(Q_8)$ is the identity coset. A group of order $4$ in which every element squares to the identity is a Klein four-group ([[grp.zoo.v4]]). $\blacksquare$

*Uses.* [[grp.zoo.q8-hamiltonian.proof-conjugates-are-the-element-or-its-inverse]], [[grp.zoo.q8-generators]], [[grp.cosets.centre]], [[grp.cosets.quotient-group]], [[grp.solvable.derived-subgroup]], [[grp.zoo.v4]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.q8-versus-d4.proof-count-involutions of=grp.zoo.q8-versus-d4 check=script -->
**Proof that $Q_8 \not\cong D_4$: count the involutions.**

*Idea.* An isomorphism preserves the order of every element, so the number of elements of order $2$ is the same in isomorphic groups. Here it is $1$ against $5$.

*What they share.* For $Q_8$: [[grp.zoo.q8-classes-and-centre]]. For $D_4$, with $r$ a quarter turn and $s$ a reflection ([[grp.zoo.d4]]): the classes are $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$; the centre is $\lbrace e, r^2 \rbrace$; and every element squares to $e$ or $r^2$, so the central quotient has order $4$ and exponent $2$, a Klein four-group.

*What differs.* If $\varphi \colon G \to H$ is an isomorphism and $x \in G$, then $x^n = e$ if and only if $\varphi(x)^n = e$, so $x$ and $\varphi(x)$ have the same order, and $\varphi$ restricts to a bijection between the elements of order $2$. In $Q_8$ only $-I$ has order $2$ (item 2 of [[grp.zoo.q8-generators]]). In $D_4$ the five elements $r^2, s, rs, r^2 s, r^3 s$ have order $2$: $r^2$ is a half turn, and the other four are reflections. So no isomorphism exists. The count of subgroups gives a second invariant: the six of [[grp.zoo.q8-subgroup-lattice]] against the ten of $D_4$ (one trivial, five of order $2$, three of order $4$, and $D_4$). $\blacksquare$

*Uses.* [[grp.zoo.q8-classes-and-centre]], [[grp.zoo.q8-generators]], [[grp.zoo.q8-subgroup-lattice]], [[grp.zoo.d4]].
*Packaging.* Contradiction in one line: an isomorphism would match five elements with one.

<!-- unit: kind=proof id=grp.zoo.q8-automorphisms.proof-count-ordered-generating-pairs of=grp.zoo.q8-automorphisms check=script -->
**Proof A of the automorphism theorem: count generating pairs, then rotate a cube.**

*Idea.* An automorphism is fixed by the images of $A$ and $B$; those images must be a pair of elements of order $4$ that are not $\pm$ each other, and every such pair satisfies the defining relations. That gives $24$. To recognise the group, attach to $\pm A, \pm B, \pm C$ the six unit vectors $\pm e_1, \pm e_2, \pm e_3$ of space: multiplication of two non-parallel ones becomes the cross product, and the automorphisms become the rotations of a cube.

*Item 1, at most $24$.* An automorphism $\varphi$ is determined by $\varphi(A)$ and $\varphi(B)$, since $A$ and $B$ generate ([[grp.zoo.q8-generators]]) and a homomorphism is determined on generators. $\varphi$ preserves orders, so $\varphi(A)$ is one of the $6$ elements of order $4$. $\varphi(B)$ has order $4$ and is not in $\langle \varphi(A) \rangle = \lbrace \pm I, \pm \varphi(A) \rbrace$, because $B \notin \langle A \rangle$ and $\varphi$ is injective; that leaves $4$ choices. So there are at most $6 \times 4 = 24$ automorphisms.

*Item 1, each of the $24$ pairs occurs.* Let $x, y$ have order $4$ with $y \ne \pm x$. Then $x^4 = I$; $x^2 = -I = y^2$; and $x, y$ anticommute (Proof B of [[grp.zoo.q8-hamiltonian]]), so $y x y^{-1} = -x = x^{-1}$. These are the relations of the presentation in [[grp.zoo.q8-generators]], so there is a homomorphism $Q_8 \to Q_8$ sending $A \mapsto x$ and $B \mapsto y$ ([[grp.free.presentation]]). Its image contains $x$ and $y$, so it is $Q_8$ by item 1 of [[grp.zoo.q8-generators]]. A surjective map from a set of $8$ elements to itself is a bijection, so this homomorphism is an automorphism. Hence $|\operatorname{Aut}(Q_8)| = 24$.

*Item 2.* Conjugation by $g$, the map $x \mapsto g x g^{-1}$, is the identity exactly when $g \in Z(Q_8) = \lbrace \pm I \rbrace$, and $g, -g$ give the same map. So there are $4$ inner automorphisms, given by $g = I, A, B, C$, and $\operatorname{Inn}(Q_8) \cong Q_8 / Z(Q_8)$, a Klein four-group by [[grp.zoo.q8-classes-and-centre]] ([[grp.homs.inner-automorphisms]]). Conjugation by $A$ fixes $A$ and sends $B \mapsto -B$, $C \mapsto -C$, since $A$ anticommutes with $B$ and $C$; likewise for $B$ and $C$.

*Item 3.* An automorphism $\varphi$ sends a subgroup of order $4$ to a subgroup of order $4$, so it permutes the three of [[grp.zoo.q8-subgroup-lattice]], and composing automorphisms composes the permutations. The kernel consists of the $\varphi$ with $\varphi(A) = \pm A$ and $\varphi(B) = \pm B$ (then $\varphi(C) = \varphi(A)\varphi(B) = \pm C$ automatically): four choices of signs, and these are the four inner automorphisms of item 2. The image has $24 / 4 = 6$ elements, so it is all of $S_3$.

*Item 4.* Assign to each element of order $4$ a vector in $\mathbb{R}^3$: $v(\pm A) = \pm e_1$, $v(\pm B) = \pm e_2$, $v(\pm C) = \pm e_3$, where $e_1, e_2, e_3$ is the standard basis. For $x, y$ of order $4$ with $y \ne \pm x$,

$$v(xy) = v(x) \times v(y) ,$$

the cross product. For $x = A$, $y = B$ this reads $v(C) = e_1 \times e_2 = e_3$; the cases $BC = A$ and $CA = B$ are $e_2 \times e_3 = e_1$ and $e_3 \times e_1 = e_2$; reversing the order negates both sides ($BA = -C$ and $e_2 \times e_1 = -e_3$); and putting a sign on $x$ or $y$ negates both sides again.

For $\varphi \in \operatorname{Aut}(Q_8)$, let $M_\varphi$ be the linear map with $M_\varphi e_1 = v(\varphi(A))$, $M_\varphi e_2 = v(\varphi(B))$ and $M_\varphi e_3 = v(\varphi(C))$. Because $\varphi(C) = \varphi(A)\varphi(B)$, the displayed rule gives $M_\varphi e_3 = M_\varphi e_1 \times M_\varphi e_2$. So $M_\varphi$ sends the standard basis to an orthonormal basis $u, w, u \times w$ whose vectors are among $\pm e_1, \pm e_2, \pm e_3$: it is a signed permutation matrix of determinant $1$, a rotation carrying the cube $[-1, 1]^3$ to itself. By linearity $M_\varphi v(x) = v(\varphi(x))$ for all six $x$ of order $4$. Hence $M_{\varphi\psi} v(x) = v(\varphi\psi(x)) = M_\varphi M_\psi v(x)$, so $\varphi \mapsto M_\varphi$ is a homomorphism; it is injective because $M_\varphi$ determines $\varphi(A)$ and $\varphi(B)$. Signed permutation matrices number $3! \cdot 2^3 = 48$, and negating one column changes the sign of the determinant, so $24$ have determinant $1$; the image has $24$ elements, so it is all of them.

These $24$ rotations permute the four long diagonals of the cube, the lines through $d_1 = (1,1,1)$, $d_2 = (1,1,-1)$, $d_3 = (1,-1,1)$, $d_4 = (-1,1,1)$. Suppose a rotation $M$ fixes each of the four lines, so $M d_t = \varepsilon_t d_t$ with $\varepsilon_t = \pm 1$. Since $d_1 = d_2 + d_3 + d_4$, applying $M$ gives $\varepsilon_1 (d_2 + d_3 + d_4) = \varepsilon_2 d_2 + \varepsilon_3 d_3 + \varepsilon_4 d_4$, and $d_2, d_3, d_4$ are linearly independent, so all $\varepsilon_t$ are equal to $\varepsilon_1$ and $M = \varepsilon_1 I$; determinant $1$ forces $M = I$. So the action on the four diagonals is faithful, embedding a group of order $24$ in $S_4$, which has order $24$; the embedding is onto. Therefore $\operatorname{Aut}(Q_8) \cong S_4$. $\blacksquare$

*Uses.* [[grp.zoo.q8-generators]], [[grp.zoo.q8-hamiltonian]], [[grp.zoo.q8-subgroup-lattice]], [[grp.zoo.q8-classes-and-centre]], [[grp.free.presentation]], [[grp.homs.inner-automorphisms]].
*Packaging.* Direct. Item 1 is an upper bound by counting candidates, then existence for each candidate; item 4 builds an injective homomorphism and compares sizes twice.

<!-- unit: kind=proof id=grp.zoo.q8-automorphisms.proof-conjugation-inside-gl2-f3 of=grp.zoo.q8-automorphisms check=script -->
**Proof B of items 1 and 4: let $GL_2(\mathbb{F}_3)$ conjugate a copy of $Q_8$.**

*Idea.* Find a copy of $Q_8$ inside $GL_2(\mathbb{F}_3)$ that is normal there. Conjugation then gives automorphisms without checking any relation, and the group of automorphisms comes out as $GL_2(\mathbb{F}_3)$ modulo scalars, which acts faithfully on the four lines of $\mathbb{F}_3^2$.

*A normal copy.* Work over $\mathbb{F}_3$, writing $2 = -1$. Let $Q$ be the set of $g \in SL_2(\mathbb{F}_3)$ with $g^4 = I$. If $g \in SL_2(\mathbb{F}_3)$ has $g^2 = I$ and $g \ne \pm I$, then $g$ has minimal polynomial $t^2 - 1$, so eigenvalues $1$ and $-1$ and determinant $-1$, a contradiction; so the elements of order dividing $2$ are $\pm I$. Now let $g \in Q$ with $g \ne \pm I$. Its square $g^2$ has determinant $1$ and $(g^2)^2 = I$, so $g^2 = \pm I$; and $g^2 = I$ would force $g = \pm I$ by what was just shown. So $g^2 = -I$. By the Cayley–Hamilton theorem $g^2 - (\operatorname{tr} g) g + I = 0$ for $g$ of determinant $1$, so $g^2 = -I$ exactly when $(\operatorname{tr} g)\, g = 0$, that is when $\operatorname{tr} g = 0$. The matrices of trace $0$ and determinant $1$ are $\begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ with $bc = -1 - a^2$. For $a = 0$, $bc = 2$: two choices of $(b, c)$. For $a = \pm 1$, $bc = -2 = 1$: two choices each. So $Q$ has $2 + 6 = 8$ elements. Conjugation by any $h \in GL_2(\mathbb{F}_3)$ preserves determinant and fourth powers, so it maps $Q$ to itself: $Q$ is normal in $GL_2(\mathbb{F}_3)$.

*$Q$ is a copy of $Q_8$.* Take $A_3 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and $B_3 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, both of determinant $1$ and trace $0$, so both in $Q$. Then $A_3^2 = B_3^2 = -I$, and $B_3 A_3 B_3^{-1} = -A_3 = A_3^{-1}$ (direct multiplication: $A_3 B_3 = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix} = -B_3 A_3$). By [[grp.zoo.q8-generators]] there is a homomorphism from $Q_8$ onto $\langle A_3, B_3 \rangle$ with $A \mapsto A_3$, $B \mapsto B_3$. Its image has more than $4$ elements, since $B_3 \notin \lbrace \pm I, \pm A_3 \rbrace$, and its order divides $8$, so it is injective. The image consists of elements of determinant $1$ and fourth power $I$, so it lies in $Q$, and both have $8$ elements: $\langle A_3, B_3 \rangle = Q \cong Q_8$.

*Conjugation.* Each $h \in GL_2(\mathbb{F}_3)$ gives an automorphism $q \mapsto h q h^{-1}$ of $Q$, and $h \mapsto$ (this automorphism) is a homomorphism $GL_2(\mathbb{F}_3) \to \operatorname{Aut}(Q)$. Its kernel is the set of $h$ commuting with $A_3$ and $B_3$. Commuting with $A_3$ forces $h = \begin{pmatrix} x & y \\ -y & x \end{pmatrix}$; then $h B_3 = B_3 h$ compares top-left entries $x - y$ and $x + y$, so $y = 0$ (as $2y = 0$ and $2$ is invertible), and $h = xI$ is scalar. So the kernel is $\lbrace I, -I \rbrace$. $GL_2(\mathbb{F}_3)$ has $48$ elements ([[grp.linear.order-of-gl]]), so the image has $24$. Proof A's upper bound says $\operatorname{Aut}(Q)$ has at most $24$ elements, so every automorphism of $Q$ is conjugation by some $h$, and

$$\operatorname{Aut}(Q_8) \cong GL_2(\mathbb{F}_3) / \lbrace \pm I \rbrace .$$

*The quotient is $S_4$.* $GL_2(\mathbb{F}_3)$ permutes the four lines of $\mathbb{F}_3^2$, spanned by $(1,0)$, $(0,1)$, $(1,1)$, $(1,-1)$. A matrix fixing every line has $(1,0)$ and $(0,1)$ as eigenvectors, so it is diagonal, $\operatorname{diag}(x, y)$; it sends $(1,1)$ to $(x, y)$, on the same line only if $x = y$. So the kernel of this action is the scalars $\lbrace \pm I \rbrace$, and $GL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$ embeds in $S_4$. Both have order $24$, so it is $S_4$. $\blacksquare$

*Uses.* [[grp.zoo.q8-generators]], the upper bound in [[grp.zoo.q8-automorphisms.proof-count-ordered-generating-pairs]], [[grp.linear.order-of-gl]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct: realise, conjugate, compute the kernel, compare sizes.

**Comparing the two proofs of the automorphism theorem.** Both take the upper bound $24$ from counting where the generators can go, so on item 1 they share half an idea. They differ in how they produce automorphisms and in how they recognise $S_4$. Proof A produces each of the $24$ automorphisms by checking the defining relations for its pair of images; Proof B uses the presentation once, to recognise one copy of $Q_8$ inside $GL_2(\mathbb{F}_3)$, and then gets all the automorphisms at once from conjugation, because that copy is normal. Proof A recognises $S_4$ through geometry (the cross product and the cube's diagonals) and shows why the answer is the rotation group of a cube: an automorphism must preserve the "right-hand rule" $AB = C$. Proof B recognises $S_4$ as $PGL_2(\mathbb{F}_3)$ acting on four lines, and it generalises: whenever a group sits as a normal subgroup with small centraliser in a larger group, conjugation gives a lower bound on its automorphism group.

<!-- unit: kind=proof id=grp.zoo.q8-minimal-permutation-degree.proof-every-nontrivial-stabiliser-contains-minus-one of=grp.zoo.q8-minimal-permutation-degree check=script -->
**Proof of the permutation-degree theorem.**

*Idea.* $-I$ lies in every non-trivial subgroup. If every stabiliser were non-trivial, $-I$ would fix every point, and the action would not be faithful.

Let $Q_8$ act faithfully on $X$: the only element fixing every point of $X$ is $I$. Suppose every point $x \in X$ had a non-trivial stabiliser $G_x$. By [[grp.zoo.q8-subgroup-lattice]] each $G_x$ contains $-I$, so $-I$ fixes every point, contradicting faithfulness. So some $x$ has $G_x = \lbrace I \rbrace$, and by the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) its orbit has $|Q_8| / |G_x| = 8$ points. Hence $|X| \ge 8$.

An injective homomorphism $Q_8 \to S_n$ is a faithful action on $n$ points, so $n \ge 8$. For $n = 8$, $Q_8$ acts faithfully on its own eight elements by left multiplication, which gives an embedding in $S_8$ ([[grp.permutations.cayley]]). $\blacksquare$

*Uses.* [[grp.zoo.q8-subgroup-lattice]], [[grp.actions.orbit-stabiliser]], [[grp.permutations.cayley]].
*Packaging.* Contradiction, then a count.

The same argument works for any group with a unique minimal subgroup, that is, a non-trivial subgroup contained in every other non-trivial subgroup: such a group has a regular orbit in every faithful action. A second proof by a different idea is not known to the writer of this lesson; Exercise 8 puts this one in order.

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-q8-centre check=script -->
**Example (the centre of $Q_8$, directly).** An element $z$ is central when $zg = gz$ for every $g$. From [[grp.zoo.q8-multiplication]], $AB = C$ and $BA = -C$, so $AB \ne BA$: neither $A$ nor $B$ is central. Likewise $AC = -B \ne B = CA$, so $C$ is not central. A sign does not change whether two matrices commute, since $(-X)Y = -(XY)$ and $Y(-X) = -(YX)$; so none of $\pm A, \pm B, \pm C$ is central. $I$ is central, and $-I = (-1)I$ is a scalar matrix, which commutes with every matrix. So

$$Z(Q_8) = \lbrace I, -I \rbrace .$$

Two non-commuting pairs, $(A, B)$ and $(A, C)$, were enough to exclude all six non-scalar elements.

<!-- unit: kind=example id=grp.zoo.eg-q8-hasse-diagram check=script -->
**Example (the subgroup lattice, drawn).** Writing $1$ for $\lbrace I \rbrace$ and $Z$ for $\lbrace \pm I \rbrace$, the Hasse diagram of [[grp.zoo.q8-subgroup-lattice]], each line joining a subgroup to one just above it, is

```
              Q8
           /  |  \
       <A>   <B>   <C>
           \  |  /
               Z
               |
               1
```

Every subgroup is normal ([[grp.zoo.q8-hamiltonian]]), so the lattice of normal subgroups is the same picture. The part of the diagram from $Z$ upwards is the lattice of $V_4$, one bottom, three middles, one top: that is the correspondence between subgroups of $Q_8$ containing $Z$ and subgroups of $Q_8 / Z \cong V_4$ ([[grp.homs.correspondence]]). The extra bottom step happens because every non-trivial subgroup contains $Z$.

<!-- unit: kind=false-statement id=grp.zoo.false-all-subgroups-normal-implies-abelian check=script -->
**False: "a group all of whose subgroups are normal is abelian."**

*Why it is tempting.* The converse is true: in an abelian group $g h g^{-1} = h$, so every subgroup is normal. And in the first non-abelian groups met, $S_3$ and $D_n$, some subgroup of order $2$ generated by a reflection is not normal.

*Witness.* $Q_8$: every subgroup is normal by [[grp.zoo.q8-hamiltonian]], and $AB = C \ne -C = BA$.

*Where the argument fails.* The natural argument says: $\langle x \rangle$ is normal, so $y x y^{-1} \in \langle x \rangle$, so $yxy^{-1} = x$. The last step fails: normality only puts $y x y^{-1}$ somewhere in $\langle x \rangle$, and in $Q_8$ it lands on $x^{-1}$, for example $B A B^{-1} = -A = A^{-1}$. The theorem of Dedekind and Baer says this is the only way it can fail: a non-abelian group with all subgroups normal contains a copy of $Q_8$.

<!-- unit: kind=false-statement id=grp.zoo.false-class-equation-determines-the-group check=script -->
**False: "two groups of the same order with the same class sizes are isomorphic."**

*Why it is tempting.* The class equation records the centre and the size of every centraliser, which looks like most of the structure of a group, and it does separate $S_3$ from $C_6$ and $D_4$ from the abelian groups of order $8$.

*Witness.* $Q_8$ and $D_4$: both have order $8$ and classes of sizes $1, 1, 2, 2, 2$, and they are not isomorphic ([[grp.zoo.q8-versus-d4]]).

*Where the argument fails.* Class sizes say how many elements each element commutes with, not what orders the elements have. Isomorphic groups share both; here the second differs (one involution against five).

<!-- unit: kind=false-statement id=grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup check=script -->
**False: "every quotient of a finite group is isomorphic to a subgroup of it."**

*Why it is tempting.* It holds in every finite abelian group, and in the dihedral groups and symmetric groups met first, where the quotient often sits inside the group as a complement (for instance $S_n / A_n \cong \langle (1\,2) \rangle$).

*Witness.* $Q_8 / Z(Q_8)$ is a Klein four-group ([[grp.zoo.q8-classes-and-centre]]). A Klein four-group has three elements of order $2$, and $Q_8$ has only one, so no subgroup of $Q_8$ is a Klein four-group; indeed its subgroups of order $4$ are all cyclic ([[grp.zoo.q8-subgroup-lattice]]).

*Where the argument fails.* A quotient $G/N$ is isomorphic to a subgroup when $N$ has a complement $H$ (then $H \to G/N$, $h \mapsto hN$, is an isomorphism). Here a complement to $Z(Q_8)$ would be a subgroup of order $4$ missing $-I$, and every non-trivial subgroup contains $-I$.

<!-- unit: kind=false-statement id=grp.zoo.false-unique-subgroup-of-order-p-means-cyclic check=script -->
**False: "a finite $p$-group with only one subgroup of order $p$ is cyclic."**

*Why it is tempting.* It is true for every odd prime $p$ ([[grp.pgroups.unique-subgroup-of-order-p]]), and true for abelian $2$-groups, where a non-cyclic group contains a copy of $C_2 \times C_2$ and so three subgroups of order $2$.

*Witness.* $p = 2$ and $Q_8$: its only subgroup of order $2$ is $\lbrace \pm I \rbrace$ ([[grp.zoo.q8-subgroup-lattice]]), and it is not cyclic, since its elements have order at most $4$ ([[grp.zoo.q8-generators]]).

*Where the argument fails.* For odd $p$ the proof finds, in a non-cyclic $p$-group, a subgroup $C_p \times C_p$, which has $p + 1$ subgroups of order $p$. For $p = 2$ that step fails, and $Q_8$ is where it first fails: a non-cyclic group of order $8$ with no subgroup $C_2 \times C_2$. For $p = 2$ the correct statement allows the generalised quaternion groups besides the cyclic ones.

<!-- unit: kind=false-statement id=grp.zoo.false-nonabelian-group-is-a-semidirect-product check=script -->
**False: "every non-abelian group is a semidirect product of two proper subgroups."**

*Why it is tempting.* The first non-abelian groups all are: $S_3 = A_3 \rtimes \langle (1\,2) \rangle$, $D_n = \langle r \rangle \rtimes \langle s \rangle$, $A_4 = V_4 \rtimes C_3$, $S_n = A_n \rtimes C_2$.

*Witness.* $Q_8$. A semidirect product decomposition needs a normal subgroup $N \ne 1$ and a subgroup $H \ne 1$ with $N \cap H = 1$ and $NH = Q_8$ ([[grp.products.complement]]). By [[grp.zoo.q8-subgroup-lattice]] every non-trivial subgroup contains $-I$, so any two non-trivial subgroups meet in at least $\lbrace \pm I \rbrace$, and no $N$ has a complement. In particular $Q_8$ is not a direct product of two proper subgroups either.

*Where the argument fails.* In each tempting example the complement is generated by an element whose order is small enough to avoid $N$ (a reflection, a $3$-cycle). In $Q_8$ a complement to any $N \ne 1$ would need an element of order $2$ outside $N$, and the only element of order $2$ lies in every non-trivial subgroup.

## Exercises

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.01 form=compute marking=rule level=1 check=script -->
**Exercise 1.** A group has eight elements $1, -1, i, -i, j, -j, k, -k$, where $1$ is the identity, $-1$ commutes with every element, $(-1)^2 = 1$, $-x$ means $(-1)x$, and

$$i^2 = j^2 = k^2 = ijk = -1 .$$

From these rules alone, work out $ij$, $jk$, $ki$, $ji$, $kj$, $ik$, and then write out the full multiplication table.

<details>
<summary>Solution</summary>

**Answer.** $ij = k$, $jk = i$, $ki = j$, $ji = -k$, $kj = -i$, $ik = -j$, and the table (row times column) is:

| $\cdot$ | $1$ | $-1$ | $i$ | $-i$ | $j$ | $-j$ | $k$ | $-k$ |
|---|---|---|---|---|---|---|---|---|
| $1$ | $1$ | $-1$ | $i$ | $-i$ | $j$ | $-j$ | $k$ | $-k$ |
| $-1$ | $-1$ | $1$ | $-i$ | $i$ | $-j$ | $j$ | $-k$ | $k$ |
| $i$ | $i$ | $-i$ | $-1$ | $1$ | $k$ | $-k$ | $-j$ | $j$ |
| $-i$ | $-i$ | $i$ | $1$ | $-1$ | $-k$ | $k$ | $j$ | $-j$ |
| $j$ | $j$ | $-j$ | $-k$ | $k$ | $-1$ | $1$ | $i$ | $-i$ |
| $-j$ | $-j$ | $j$ | $k$ | $-k$ | $1$ | $-1$ | $-i$ | $i$ |
| $k$ | $k$ | $-k$ | $j$ | $-j$ | $-i$ | $i$ | $-1$ | $1$ |
| $-k$ | $-k$ | $k$ | $-j$ | $j$ | $i$ | $-i$ | $1$ | $-1$ |

*Inverses first.* From $i^2 = -1$ and $(-1)^2 = 1$: $i \cdot (-i) = -i^2 = 1$, so $i^{-1} = -i$; likewise $j^{-1} = -j$ and $k^{-1} = -k$.

*The six products.*

- Multiply $ijk = -1$ on the right by $k^{-1} = -k$: $ij = (-1)(-k) = k$.
- Multiply $ijk = -1$ on the left by $i^{-1} = -i$: $jk = (-i)(-1) = i$.
- Multiply $ij = k$ on the left by $i^{-1} = -i$: $j = -ik$, so $ik = -j$.
- Multiply $ij = k$ on the right by $j^{-1} = -j$: $i = -kj$, so $kj = -i$.
- Multiply $jk = i$ on the left by $j^{-1} = -j$: $k = -ji$, so $ji = -k$.
- Finally $ki = k(jk) = (kj)k = (-i)k = -(ik) = j$, using $jk = i$, then $kj = -i$, then $ik = -j$.

*The table.* Since $-1$ commutes with everything, $(\pm x)(\pm y) = \pm\pm\, xy$, so each entry is a sign times one of the products just found, or a square, or a product with $\pm 1$.

**Techniques.** None from the registry. Each product is obtained by multiplying a known relation by an inverse on one side.

**Where else.** The same table, with $A, B, C$ in place of $i, j, k$, is item 5 of [[grp.zoo.q8-multiplication]], where it was computed from matrices instead of derived from relations; the rules of this exercise are a presentation of $Q_8$ equivalent to the one in [[grp.zoo.q8-generators]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.02 form=compute marking=rule level=1 check=script -->
**Exercise 2.** How many elements $x$ of $Q_8$ satisfy $x^2 = I$? How many satisfy $x^2 = -I$? How many satisfy $x^4 = I$? Give the number of elements of each order.

<details>
<summary>Solution</summary>

**Answer.** $x^2 = I$: $2$ elements ($\pm I$). $x^2 = -I$: $6$ elements ($\pm A, \pm B, \pm C$). $x^4 = I$: all $8$. Orders: one element of order $1$, one of order $2$, six of order $4$.

From [[grp.zoo.q8-multiplication]], $I^2 = (-I)^2 = I$ and $(\pm X)^2 = X^2 = -I$ for $X \in \lbrace A, B, C \rbrace$. Then $x^4 = (x^2)^2 \in \lbrace I^2, (-I)^2 \rbrace = \lbrace I \rbrace$. So $-I$ has order $2$, and the six others have order $4$ (their square is not $I$, their fourth power is).

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The count $1, 1, 6$ is the invariant that separates $Q_8$ from $D_4$ ([[grp.zoo.q8-versus-d4]]); compare the counts for $C_8$, $C_4 \times C_2$ and $C_2^3$ in [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.03 form=compute marking=rule level=2 check=script -->
**Exercise 3.** In the letters of Exercise 1, list all the subgroups of $Q_8$ and draw the Hasse diagram of the subgroups under inclusion. For each pair of distinct subgroups of order $4$, give their intersection and the subgroup they generate. Is the lattice distributive, that is, does $H \cap (K \vee L) = (H \cap K) \vee (H \cap L)$ hold for all subgroups $H, K, L$, where $\vee$ means the subgroup generated?

<details>
<summary>Solution</summary>

**Answer.** Six subgroups: $1$, $\langle -1 \rangle = \lbrace \pm 1 \rbrace$, $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$, $\langle j \rangle = \lbrace \pm 1, \pm j \rbrace$, $\langle k \rangle = \lbrace \pm 1, \pm k \rbrace$, $Q_8$. The Hasse diagram:

```
              Q8
           /  |  \
       <i>   <j>   <k>
           \  |  /
             <-1>
               |
               1
```

Any two of $\langle i \rangle, \langle j \rangle, \langle k \rangle$ meet in $\langle -1 \rangle$ and generate $Q_8$. The lattice is not distributive.

*The list.* By Lagrange's theorem a subgroup has order $1, 2, 4$ or $8$. The only element of order $2$ is $-1$ (Exercise 2), so the only subgroup of order $2$ is $\langle -1 \rangle$. A group of order $4$ is cyclic or contains three elements of order $2$; the second cannot happen, so a subgroup of order $4$ is generated by one of $\pm i, \pm j, \pm k$, and $\langle x \rangle = \langle -x \rangle$ since $-x = x^{-1}$. That gives three.

*The covering relations.* $1 \subset \langle -1 \rangle$, with nothing strictly between (orders $1$ and $2$). Each $\langle x \rangle$ of order $4$ contains $x^2 = -1$, so contains $\langle -1 \rangle$, with nothing between. Each $\langle x \rangle \subset Q_8$, with nothing between because a subgroup strictly between would have order strictly between $4$ and $8$ and dividing $8$.

*Meets and joins.* $\langle i \rangle \cap \langle j \rangle = \lbrace \pm 1 \rbrace$ by reading off the lists. $\langle i, j \rangle$ contains $ij = k$ and so all eight elements. Likewise for the other two pairs.

*Not distributive.* Take $H = \langle i \rangle$, $K = \langle j \rangle$, $L = \langle k \rangle$. Then $K \vee L = Q_8$, so $H \cap (K \vee L) = \langle i \rangle$; but $H \cap K = H \cap L = \langle -1 \rangle$, so $(H \cap K) \vee (H \cap L) = \langle -1 \rangle \ne \langle i \rangle$.

*Why the top looks like $V_4$.* The subgroups containing $\langle -1 \rangle$ correspond to the subgroups of $Q_8 / \langle -1 \rangle$, a Klein four-group, whose lattice is a bottom, three middles and a top. Every non-trivial subgroup contains $-1$, so the whole lattice is that of $V_4$ with one more step at the bottom.

**Techniques.** [[tech.count-elements-by-order]]: the subgroups of order $2$ and $4$ are found from the elements of each order.

**Where else.** The same sorting finds the ten subgroups of $D_4$ ([[grp.zoo.d4]]) and the subgroups of the other groups of order $8$ ([[grp.classification.order-8]]); the correspondence used in the last paragraph is [[grp.homs.correspondence]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.04 form=true-false marking=rule level=2 check=script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) Every subgroup of $Q_8$ is normal in $Q_8$.
(b) A group in which every subgroup is normal is abelian.
(c) A non-abelian group of order $8$ in which every subgroup is normal is isomorphic to $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Let $H \le Q_8$, $g \in Q_8$, $h \in H$. If $g$ or $h$ is $\pm 1$, or $g = \pm h$, then $g$ and $h$ commute and $g h g^{-1} = h$. Otherwise $g$ and $h$ are $\pm$ two different letters among $i, j, k$, and from the table of Exercise 1 they anticommute, $gh = -hg$; so $g h g^{-1} = -h = h^{-1}$, using $h^2 = -1$. In every case $g h g^{-1} \in \lbrace h, h^{-1} \rbrace \subseteq H$. So $H$ is normal.

(b) False, with witness $Q_8$: by (a) every subgroup is normal, and $ij = k \ne -k = ji$.

(c) True. Up to isomorphism the non-abelian groups of order $8$ are $D_4$ and $Q_8$ ([[grp.classification.order-8]]). In $D_4$ the subgroup $\lbrace e, s \rbrace$ generated by a reflection is not normal: $r s r^{-1} = r^2 s \ne s$. So the group must be $Q_8$, and by (a) $Q_8$ does have the property.

**Techniques.** [[tech.search-the-small-groups-first]] for (b): the smallest non-abelian groups, $S_3$ and $D_4$, fail the hypothesis, and $Q_8$ is the next one tried.

**Where else.** The same search produces the witnesses of [[grp.zoo.false-class-equation-determines-the-group]] and [[grp.zoo.false-unique-subgroup-of-order-p-means-cyclic]]; the property in (a) is the subject of [[grp.cosets.dedekind-group]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.05 form=example-hunt marking=rule level=2 check=script -->
**Exercise 5.** Find two groups $G$ and $H$ that are not isomorphic, with normal subgroups $N \trianglelefteq G$ and $M \trianglelefteq H$ such that $N \cong M$ and $G / N \cong H / M$. Can you make $N$ and $M$ central?

<details>
<summary>Solution</summary>

**Answer.** $G = Q_8$, $N = Z(Q_8) = \lbrace \pm I \rbrace$, and $H = D_4$, $M = Z(D_4) = \lbrace e, r^2 \rbrace$. Both subgroups are central, of order $2$, and both quotients are Klein four-groups.

$N$ and $M$ both have order $2$, so both are cyclic of order $2$ and isomorphic. By [[grp.zoo.q8-classes-and-centre]], $Q_8 / N$ is a Klein four-group. In $D_4$, every element squares to $e$ or $r^2$ (rotations $r^m$ square to $r^{2m}$, reflections to $e$), so $D_4/M$ has order $4$ and every element squares to the identity: a Klein four-group too. And $Q_8 \not\cong D_4$ because they have $1$ and $5$ elements of order $2$.

A simpler answer without centrality: $G = C_4$, $H = C_2 \times C_2$, with $N$ and $M$ of order $2$; both quotients have order $2$. These are abelian, so the subgroups are central as well. The pair of the answer shows the phenomenon survives in non-abelian groups with the same centre and central quotient.

**Techniques.** [[tech.distinguish-by-an-invariant]]: the number of elements of order $2$ separates the two groups.

**Where else.** This is why classifying groups needs more than a normal subgroup and a quotient; see [[grp.classification.order-8]], and the extension problem in [[grp.products.semidirect-product]], where $Q_8$ is the non-split case.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.06 form=find-flaw marking=rule level=2 check=none -->
**Exercise 6.** The following argument claims to show that a group in which every subgroup is normal is abelian. Exactly one step is wrong. Which, and why?

> Let $x, y \in G$.
> (1) The cyclic subgroup $\langle x \rangle$ is normal in $G$, by hypothesis.
> (2) So $y x y^{-1} \in \langle x \rangle$.
> (3) Conjugation by $y$ is an automorphism of $G$, so $y x y^{-1}$ has the same order as $x$.
> (4) Hence $y x y^{-1}$ generates $\langle x \rangle$, being an element of $\langle x \rangle$ of the same order as $x$.
> (5) The generator of $\langle x \rangle$ is $x$, so $y x y^{-1} = x$.
> (6) So $yx = xy$. As $x, y$ were arbitrary, $G$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

A cyclic group of order $n$ has $\varphi(n)$ generators, not one: $\langle x \rangle$ is also generated by $x^{-1}$, and by every $x^m$ with $m$ coprime to the order. Step (4) is correct and only puts $y x y^{-1}$ among those generators. In $Q_8$, with $x = A$ and $y = B$, $B A B^{-1} = -A = A^{-1}$, which generates $\langle A \rangle$ and is not $A$.

Step (5) is correct only when $x$ is the sole generator of $\langle x \rangle$, which happens when $x$ has order $1$ or $2$. So the argument does prove that a group in which every element has order at most $2$ is abelian, a fact with a shorter proof ([[grp.foundations.exponent-two-abelian]]).

**Techniques.** None from the registry. Each step is tested against what the previous one gives.

**Where else.** The false statement [[grp.zoo.false-all-subgroups-normal-implies-abelian]]; the count of generators of a cyclic group is in [[grp.foundations.subgroups-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.07 form=fill-step marking=rule level=1 check=none -->
**Exercise 7.** Supply the missing step, with its reason.

> Let $x, y \in Q_8$ have order $4$, with $y \notin \langle x \rangle$. Then $\langle x \rangle$ has $4$ elements, and $\langle x, y \rangle$ contains $\langle x \rangle$ and $y$. $\underline{\qquad\qquad}$ Hence $\langle x, y \rangle = Q_8$.

<details>
<summary>Solution</summary>

**Answer.** "So $\langle x, y \rangle$ has more than $4$ elements; its order divides $8$ by Lagrange's theorem, so it is $8$."

$\langle x, y \rangle$ contains the $4$ elements of $\langle x \rangle$ and also $y$, which is not one of them, so it has at least $5$ elements. A subgroup of a group of order $8$ has order $1, 2, 4$ or $8$ ([[grp.cosets.lagrange]]); the only one of these that is at least $5$ is $8$. A subgroup with as many elements as the group is the group.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same step shows that the rotations of $D_n$ together with any one reflection generate $D_n$ ([[grp.zoo.dn]]), and that a subgroup properly containing a subgroup of index $p$ is the whole group ([[grp.cosets.index-multiplicative]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.08 form=order-lines marking=rule level=2 check=none -->
**Exercise 8.** The lines below, in the right order, prove that $Q_8$ is not isomorphic to a subgroup of $S_7$. One line does not belong. Give the order and name the line that does not belong.

- **A.** Then $-I$ lies in the stabiliser of every point, since every non-trivial subgroup of $Q_8$ contains $-I$.
- **B.** So some point $x$ has trivial stabiliser, and its orbit has $|Q_8| / 1 = 8$ points.
- **C.** Suppose $Q_8$ is isomorphic to a subgroup of $S_n$; then $Q_8$ acts faithfully on a set $X$ of $n$ points.
- **D.** So $-I$ acts as the identity on $X$, contradicting faithfulness.
- **E.** Since $Q_8$ is not abelian, no point of $X$ is fixed by all of $Q_8$.
- **F.** Hence $n = |X| \ge 8$, and $n = 7$ is impossible.
- **G.** Suppose, for a contradiction, that every point of $X$ has a non-trivial stabiliser.

<details>
<summary>Solution</summary>

**Answer.** C, G, A, D, B, F. Line E does not belong.

C sets up the faithful action. G is the assumption for the contradiction; A applies the subgroup lattice ([[grp.zoo.q8-subgroup-lattice]]) to each stabiliser; D reaches the contradiction, since a faithful action has no element other than the identity that fixes every point. B is the conclusion of the contradiction together with the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), and F reads off the size of $X$.

Line E is false: a non-abelian group can fix points in a faithful action. For instance $Q_8$ acting on its own $8$ elements by left multiplication, together with one extra point fixed by everything, is a faithful action on $9$ points with a fixed point.

**Techniques.** [[tech.let-the-group-act]]: the embedding is read as an action, and the question becomes one about stabilisers and the kernel.

**Where else.** The same pattern, a normal subgroup inside every non-trivial stabiliser forcing a regular orbit, applies to every group with a unique minimal subgroup, such as the cyclic $p$-groups and the generalised quaternion groups; see [[grp.zoo.q8-minimal-permutation-degree]] and [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.09 form=compute marking=rule level=1 check=script -->
**Exercise 9.** For each normal subgroup $N$ of $Q_8$, name the quotient $Q_8 / N$ up to isomorphism.

<details>
<summary>Solution</summary>

**Answer.** $N = \lbrace I \rbrace$: $Q_8$ itself. $N = \lbrace \pm I \rbrace$: a Klein four-group. $N = \langle A \rangle$, $\langle B \rangle$ or $\langle C \rangle$: cyclic of order $2$. $N = Q_8$: the trivial group.

Every subgroup is normal ([[grp.zoo.q8-hamiltonian]]), so the six subgroups of [[grp.zoo.q8-subgroup-lattice]] are the six normal subgroups. The quotient by $\lbrace I \rbrace$ is isomorphic to $Q_8$ by $x \mapsto x\lbrace I \rbrace$, and the quotient by $Q_8$ has one element. The quotient by the centre is a Klein four-group by [[grp.zoo.q8-classes-and-centre]]. A quotient by a subgroup of order $4$ has $8/4 = 2$ elements, and every group of order $2$ is cyclic.

**Techniques.** None from the registry. The quotients are named from their orders and from the theorem on the central quotient.

**Where else.** The same list for $D_4$ gives the same quotients except that $D_4$ has more subgroups, not all normal ([[grp.zoo.d4]]); the quotient by the derived subgroup is the abelianisation ([[grp.solvable.derived-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.10 form=compute marking=rule level=2 check=script -->
**Exercise 10.** (a) How many automorphisms of $Q_8$ send $A$ to $B$? Is any of them inner?
(b) List the automorphisms of $Q_8$ that fix $A$. Show that they form a cyclic group of order $4$, and say which of them are inner.
(c) Is there an automorphism with $A \mapsto B$, $B \mapsto C$? If so, where does it send $C$, and what is its order?

<details>
<summary>Solution</summary>

**Answer.** (a) $4$; none is inner. (b) Four: $B \mapsto B$, $B \mapsto -B$, $B \mapsto C$, $B \mapsto -C$ (each with $A \mapsto A$); cyclic of order $4$, generated by the one with $B \mapsto C$; the inner ones are the identity and $B \mapsto -B$. (c) Yes; $C \mapsto A$; order $3$.

*(a)* By item 1 of [[grp.zoo.q8-automorphisms]], an automorphism with $A \mapsto B$ is given by a choice of image of $B$ of order $4$ and not $\pm B$: one of $\pm A, \pm C$. So there are $4$. An inner automorphism sends $A$ to a conjugate of $A$, which is $\pm A$ ([[grp.zoo.q8-classes-and-centre]]), never $B$.

*(b)* With $A \mapsto A$, the image of $B$ is one of $\pm B, \pm C$: four automorphisms. Let $\tau$ be the one with $B \mapsto C$. Then $\tau(C) = \tau(A)\tau(B) = AC = -B$. So $\tau$ acts on $B$ by $B \mapsto C \mapsto -B \mapsto -C \mapsto B$: $\tau^2(B) = \tau(C) = -B$, $\tau^3(B) = -C$, $\tau^4(B) = B$. Hence $\tau$ has order $4$, and its powers are the four automorphisms fixing $A$. Conjugation by $g$ fixes $A$ exactly when $g$ commutes with $A$, that is $g \in \lbrace \pm I, \pm A \rbrace$; these give the identity and conjugation by $A$, which sends $B \mapsto -B$. So the inner ones are $\tau^0$ and $\tau^2$.

*(c)* $B$ and $C$ have order $4$ and $C \ne \pm B$, so item 1 of [[grp.zoo.q8-automorphisms]] gives an automorphism $\sigma$ with $A \mapsto B$, $B \mapsto C$. Then $\sigma(C) = \sigma(A)\sigma(B) = BC = A$. So $\sigma$ permutes $A \to B \to C \to A$, and $\sigma^3$ fixes $A$ and $B$, hence is the identity; $\sigma \ne$ identity, and $3$ is prime, so $\sigma$ has order $3$.

In the cube picture of Proof A, (b) is the group of rotations about the axis through the faces $\pm e_1$, and (c) is a third of a turn about a long diagonal.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** The automorphisms of $D_4$ ([[grp.zoo.d4]]) and of cyclic groups ([[grp.homs.aut-of-cyclic]]) are counted by the same move.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.11 form=example-hunt marking=rule level=3 check=script -->
**Exercise 11.** Find a non-abelian group of order $16$ in which every subgroup is normal. Then show that $Q_8 \times C_4$ is not such a group.

<details>
<summary>Solution</summary>

**Answer.** $Q_8 \times C_2$. In $Q_8 \times C_4$ the cyclic subgroup generated by $(A, 1)$ is not normal (writing $C_4$ additively as the integers modulo $4$).

*A lemma.* If every cyclic subgroup of a group $G$ is normal, so is every subgroup: a subgroup $H$ is the union of the cyclic subgroups $\langle h \rangle$, $h \in H$, so for $g \in G$, $g H g^{-1}$ is the union of the $g \langle h \rangle g^{-1} = \langle h \rangle$, which is $H$.

*$Q_8 \times C_2$.* Write $C_2$ additively as $\lbrace 0, 1 \rbrace$ with $1 + 1 = 0$. Let $(x, t)$ and $(g, u)$ be elements. Then

$$(g, u)(x, t)(g, u)^{-1} = (g x g^{-1}, u + t - u) = (g x g^{-1}, t) .$$

By [[grp.zoo.q8-hamiltonian]], $g x g^{-1}$ is $x$ or $x^{-1}$. In the first case the conjugate is $(x, t)$. In the second it is $(x^{-1}, t)$, and since $-t = t$ in $C_2$, this is $(x, t)^{-1} = (x^{-1}, -t)$. Either way the conjugate lies in $\langle (x, t) \rangle$. So every cyclic subgroup is normal, and by the lemma every subgroup is. The group has order $16$ and contains $Q_8 \times \lbrace 0 \rbrace$, which is not abelian.

*$Q_8 \times C_4$.* The element $(A, 1)$ has order $4$, and $\langle (A, 1) \rangle = \lbrace (I, 0), (A, 1), (-I, 2), (-A, 3) \rbrace$. Conjugating by $(B, 0)$ gives $(BAB^{-1}, 1) = (-A, 1)$, which is not in that list. The step that worked for $C_2$ fails: $(A^{-1}, 1)$ is not $(A, 1)^{-1} = (A^{-1}, 3)$, because $1 \ne -1$ in $C_4$.

**Techniques.** None from the registry. The solution reduces normality of all subgroups to normality of cyclic ones and then conjugates by components.

**Where else.** The same reduction to cyclic subgroups is Proof B of [[grp.zoo.q8-hamiltonian]]. The full classification of finite Hamiltonian groups, $Q_8 \times C_2^m \times$ (abelian of odd order), belongs with [[grp.cosets.dedekind-group]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.12 form=true-false marking=rule level=2 check=script -->
**Exercise 12.** True or false? Give a proof or a witness for each.

(a) $Q_8$ is isomorphic to a subgroup of $S_8$.
(b) $Q_8$ is isomorphic to a subgroup of $S_7$.
(c) $Q_8$ is isomorphic to a subgroup of $GL_2(\mathbb{F}_3)$.
(d) $Q_8$ is isomorphic to a subgroup of the alternating group $A_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) $Q_8$ acts on its own eight elements by left multiplication, $g \cdot x = gx$, and the action is faithful because $gx = x$ forces $g = I$. Numbering the elements gives an injective homomorphism into $S_8$ ([[grp.permutations.cayley]]).

(b) By [[grp.zoo.q8-minimal-permutation-degree]], any faithful action of $Q_8$ has an orbit of $8$ points, so it needs at least $8$ points.

(c) Over $\mathbb{F}_3$, let $A_3 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and $B_3 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. Then $A_3^2 = -I$ and $B_3^2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} = -I$; and $A_3 B_3 = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix}$ while $B_3 A_3 = \begin{pmatrix} -1 & 1 \\ 1 & 1 \end{pmatrix}$, so $B_3 A_3 = -A_3 B_3$ and $B_3 A_3 B_3^{-1} = -A_3 = A_3^{-1}$. These are the relations of the presentation in [[grp.zoo.q8-generators]], so $A \mapsto A_3$, $B \mapsto B_3$ defines a homomorphism from $Q_8$ onto $\langle A_3, B_3 \rangle$. Its image strictly contains $\lbrace \pm I, \pm A_3 \rbrace$, as $B_3$ is not in it, and has order dividing $8$, so it has order $8$ and the homomorphism is injective.

(d) In the embedding of (a), left multiplication by $-I$ swaps $x$ and $-x$ for each of the four pairs $\pm x$: it is a product of four disjoint transpositions, even. Left multiplication by an element $g$ of order $4$ has no fixed point and its fourth power is the identity, while its square, multiplication by $-I$, fixes nothing; so every cycle has length $4$, and there are two of them, each an odd permutation, making an even product. The identity is even. So the image lies in $A_8$.

**Techniques.** [[tech.realise-inside-a-concrete-group]] in (c), and [[tech.define-on-generators-and-check-relations]] to make the map.

**Where else.** The copy in (c) is normal in $GL_2(\mathbb{F}_3)$ and is used in Proof B of [[grp.zoo.q8-automorphisms]]; it is the Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$ ([[grp.zoo.sl2-f3]]). The parity count in (d) is the one for any regular permutation representation ([[grp.permutations.sign]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.13 form=prove marking=judged level=3 check=none -->
**Exercise 13.** Let $G$ be a non-abelian group of order $8$ with exactly one element of order $2$. Prove that $G \cong Q_8$.

<details>
<summary>Solution</summary>

Let $z$ be the element of order $2$.

*Element orders.* By Lagrange's theorem every element has order $1, 2, 4$ or $8$. An element of order $8$ would make $G$ cyclic, hence abelian. If every element other than $e$ had order $2$, $G$ would be abelian ([[grp.foundations.exponent-two-abelian]]). So some $a$ has order $4$, and then $a^2$ has order $2$, so $a^2 = z$.

*A second generator.* Choose $b \notin \langle a \rangle$. The order of $b$ is not $1$ or $8$; it is not $2$, since then $b = z = a^2 \in \langle a \rangle$. So $b$ has order $4$, and $b^2$ has order $2$, so $b^2 = z = a^2$. The subgroup $\langle a, b \rangle$ strictly contains $\langle a \rangle$, so by Lagrange's theorem it is $G$.

*The conjugation relation.* $\langle a \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and $b a b^{-1} \in \langle a \rangle$ has order $4$, so it is $a$ or $a^3 = a^{-1}$. If $b a b^{-1} = a$, then $a$ and $b$ commute, and $G = \langle a, b \rangle$ is abelian, a contradiction. So $b a b^{-1} = a^{-1}$.

*Conclusion.* $a$ and $b$ satisfy $a^4 = e$, $a^2 = b^2$, $b a b^{-1} = a^{-1}$, the relations of the presentation in [[grp.zoo.q8-generators]]. So there is a homomorphism from $Q_8$ to $G$ with $A \mapsto a$ and $B \mapsto b$ ([[grp.free.presentation]]). Its image contains $a$ and $b$, so it is $G$; it is a surjection between groups of order $8$, hence a bijection. So $G \cong Q_8$. $\blacksquare$

**Techniques.** [[tech.define-on-generators-and-check-relations]]; [[tech.compare-sizes-to-force-equality]] for the last step and for $\langle a, b \rangle = G$.

**Where else.** The same route, picking an element of largest order and an element outside its subgroup and finding their relations, classifies all groups of order $8$ ([[grp.classification.order-8]]) and of order $p^3$ ([[grp.pgroups.order-p-cubed]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.quaternion-group.14 form=explore marking=judged level=4 check=script -->
**Exercise 14.** Quaternions $a + bi + cj + dk$ with real $a, b, c, d$ multiply by the rules of Exercise 1, extended bilinearly, with real numbers commuting with everything. Let $T$ be the set of $24$ quaternions consisting of the eight $\pm 1, \pm i, \pm j, \pm k$ and the sixteen $\frac{1}{2}(\pm 1 \pm i \pm j \pm k)$, all choices of signs.

(a) Let $\omega = \frac{1}{2}(1 + i + j + k)$. Compute $\omega i \omega^{-1}$, $\omega j \omega^{-1}$, $\omega k \omega^{-1}$ and $\omega^3$.
(b) Show that $T$ is a group, and that $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is a normal subgroup of it. What is $T / Q_8$?
(c) Find the orders of the elements of $T$, and make a conjecture about which group of order $24$ it is. Test the conjecture.

<details>
<summary>Solution</summary>

*(a)* The conjugate $\bar q$ of $q = a + bi + cj + dk$ is $a - bi - cj - dk$, and $q \bar q = a^2 + b^2 + c^2 + d^2$; so for the elements of $T$, all of which have $a^2 + b^2 + c^2 + d^2 = 1$, the inverse is $\bar q$. So $\omega^{-1} = \frac{1}{2}(1 - i - j - k)$. Multiplying out with Exercise 1:

$$\omega i = \tfrac{1}{2}(i + i^2 + ji + ki) = \tfrac{1}{2}(-1 + i + j - k), \qquad \omega i \omega^{-1} = j ,$$

and in the same way $\omega j \omega^{-1} = k$ and $\omega k \omega^{-1} = i$. Also $\omega^2 = \frac{1}{2}(-1 + i + j + k) = \omega - 1$, so $\omega^3 = \omega^2 - \omega = -1$, and $\omega$ has order $6$.

*(b)* By (a), conjugation by $\omega$ permutes $\pm i, \pm j, \pm k$, so $\omega Q_8 \omega^{-1} = Q_8$. Then the set $Q_8 \langle \omega \rangle$ of products is a subgroup ([[grp.cosets.product-is-subgroup]]), with $|Q_8| \cdot |\langle \omega \rangle| / |Q_8 \cap \langle \omega \rangle| = 8 \cdot 6 / 2 = 24$ elements, since $Q_8 \cap \langle \omega \rangle = \lbrace \pm 1 \rbrace$ ([[grp.cosets.product-formula]]). This subgroup is $Q_8 \cup \omega Q_8 \cup \omega^2 Q_8$; the cosets $\omega Q_8$ and $\omega^2 Q_8$ are sixteen quaternions with all coordinates $\pm \frac{1}{2}$ (multiply out: $\omega Q_8$ consists of those with an even number of minus signs, $\omega^2 Q_8$ of those with an odd number), so it is exactly $T$. $Q_8$ is normal in $T$ because $T$ is generated by $Q_8$ and $\omega$, and both normalise $Q_8$. $T / Q_8$ has order $3$, so it is cyclic of order $3$, generated by $\omega Q_8$.

*(c)* $\pm 1$ have orders $1$ and $2$; $\pm i, \pm j, \pm k$ have order $4$. An element $q = a + v$ with $a = \pm \frac{1}{2}$ and $v$ the rest satisfies $q^2 - 2a q + 1 = 0$ (since $v^2 = -(b^2 + c^2 + d^2) = -\frac{3}{4}$). For $a = \frac{1}{2}$ this gives $q^2 = q - 1$, so $q^3 = -1$ and $q$ has order $6$; for $a = -\frac{1}{2}$ it gives $q^2 = -q - 1$, so $q^3 = 1$ and $q$ has order $3$. So $T$ has $1, 1, 6, 8, 8$ elements of orders $1, 2, 4, 3, 6$, exactly one involution, and a normal subgroup $Q_8$ with cyclic quotient of order $3$.

*Conjecture:* $T \cong SL_2(\mathbb{F}_3)$ ([[grp.zoo.sl2-f3]]). *Test:* $SL_2(\mathbb{F}_3)$ has order $24$; its only involution is $-I$ (Proof B of [[grp.zoo.q8-automorphisms]]); its elements with fourth power $I$ form a normal copy of $Q_8$; and a count of traces gives the same element orders $1, 1, 6, 8, 8$. $T$ is not $S_4$ (nine involutions) and not $C_2 \times A_4$ (seven). A reader may prove the conjecture by sending $i, j$ to the matrices $A_3, B_3$ of Exercise 12 and $\omega$ to a matrix of order $6$ that conjugates $A_3 \mapsto B_3 \mapsto A_3 B_3$, then checking the relations.

Other things a reader might find: $T$ is a semidirect product $Q_8 \rtimes C_3$, since $-\omega$ has real part $-\frac{1}{2}$, so order $3$, and $\langle -\omega \rangle$ meets $Q_8$ only in $1$; the quotient of $T$ by its centre $\lbrace \pm 1 \rbrace$ is $A_4$; and the sixteen elements of order $3$ and $6$ correspond to the eight vertices of a cube, two each.

**Techniques.** [[tech.realise-inside-a-concrete-group]]; [[tech.count-elements-by-order]] to test the conjecture against $S_4$ and $C_2 \times A_4$.

**Where else.** The same comparison of element-order counts identifies groups throughout [[grp.classification.order-12]] and [[grp.classification.order-up-to-15]]; [[grp.zoo.gl2-f3]] contains $T$ as $SL_2(\mathbb{F}_3)$.

</details>

## Techniques in this lesson

**[[tech.count-elements-by-order]]: sort the elements by order.** Used in the subgroup list ([[grp.zoo.q8-subgroup-lattice.proof-list-by-order]]: one involution leaves no room for a non-cyclic subgroup of order $4$), and in Exercises 2, 3 and 14. Where else: the classification of groups of order $8$ ([[grp.classification.order-8]]); recognising cyclic groups by counting ([[grp.foundations.cyclic-by-counting]]).

**[[tech.distinguish-by-an-invariant]]: find something an isomorphism preserves and compare.** Used in [[grp.zoo.q8-versus-d4.proof-count-involutions]] and Exercise 5. Where else: the groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]); telling the groups of order $12$ apart ([[grp.classification.order-12]]).

**[[tech.rewrite-to-a-normal-form]]: push every word into one shape and count the shapes.** Used in Step 1 of [[grp.zoo.q8-generators.proof-normal-form-from-the-relations]]. Where else: the dihedral presentation ([[grp.zoo.dn]]); the dicyclic groups ([[grp.zoo.dicn]]); metacyclic groups ([[grp.free.metacyclic-by-generators]]).

**[[tech.pin-down-a-map-by-generator-images]]: an automorphism is fixed by where the generators go, and orders limit the choices.** Used for the upper bound $24$ in both proofs of [[grp.zoo.q8-automorphisms]] and in Exercise 10. Where else: [[grp.homs.aut-of-cyclic]]; the automorphisms of $D_4$ ([[grp.zoo.d4]]).

**[[tech.define-on-generators-and-check-relations]]: to make a homomorphism out of a presented group, check the relations among the chosen images.** Used in Step 2 of the generators proof, in Proof A of the automorphism theorem, and in Exercises 12(c) and 13. Where else: maps out of dihedral groups ([[grp.zoo.dn]]); the universal property of a presentation ([[grp.free.presentation]]).

**[[tech.realise-inside-a-concrete-group]]: model the group by matrices, permutations or symmetries.** The definition itself realises $Q_8$ by complex matrices; Proof B of the automorphism theorem realises it inside $GL_2(\mathbb{F}_3)$; Exercises 12 and 14 realise it over $\mathbb{F}_3$ and in the quaternions. Where else: [[grp.zoo.sl2-f3]]; affine groups such as [[grp.zoo.f20]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed by a faithful action, then compare orders.** Used twice in [[grp.zoo.q8-automorphisms]]: the rotations of the cube on four diagonals (Proof A) and $GL_2(\mathbb{F}_3)$ modulo scalars on four lines (Proof B). Where else: the rotation groups of the regular solids ([[grp.zoo.s4]], [[grp.zoo.a5]]); [[grp.zoo.psl2-f7]].

**[[tech.act-on-lines]]: a linear group permutes the lines, with the scalars as kernel.** Used in the last paragraph of Proof B of the automorphism theorem. Where else: [[grp.zoo.gl2-f3]]; [[grp.zoo.psl2-f7]].

**[[tech.rule-out-a-complement-by-element-orders]]: no subgroup avoiding $N$ can be built from the elements available.** Used in [[grp.zoo.false-nonabelian-group-is-a-semidirect-product]] and [[grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup]]: the only element of order $2$ lies in every non-trivial subgroup. Where else: $C_4$ over $C_2$ ([[grp.products.complement]]); the non-split extensions in [[grp.products.semidirect-product]].

**[[tech.let-the-group-act]]: read an embedding as an action and look at stabilisers.** Used in [[grp.zoo.q8-minimal-permutation-degree]] and Exercise 8. Where else: [[grp.actions.n-factorial]]; [[grp.actions.cauchy]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion or an injection and let the count finish.** Used in Step 3 of the generators proof, in both automorphism proofs, and in Exercises 7 and 13. Where else: [[grp.cosets.index-multiplicative]]; [[grp.zoo.dn]].

[[tech.search-the-small-groups-first]] is tagged in Exercise 4(b) only. Exercises 1, 6, 9 and 11 use no technique from the registry; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** Lagrange's theorem and the facts that central subgroups and subgroups of index $2$ are normal ([[grp.cosets.lagrange]], [[grp.cosets.centre]], [[grp.cosets.index-two-normal]]); presentations ([[grp.free.presentation]]); the orbit–stabiliser theorem and Cayley's theorem for the permutation degree ([[grp.actions.orbit-stabiliser]], [[grp.permutations.cayley]]); inner automorphisms ([[grp.homs.inner-automorphisms]]).
- **What it specialises.** $Q_8$ is the dicyclic group of order $8$ ([[grp.zoo.dicn]]), the first of the generalised quaternion groups, and the Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$ ([[grp.zoo.sl2-f3]], Exercise 14). The lesson on dicyclic groups derives the first fact from the presentation proved here.
- **What uses it.** The classification of groups of order $8$ ([[grp.classification.order-8]]) needs $Q_8$ as the one group of order $8$ with a unique involution (Exercise 13). The theory of Hamiltonian groups ([[grp.cosets.dedekind-group]]) starts from it. The automorphism group $GL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$ is used in [[grp.zoo.gl2-f3]].
- **What it contrasts with.** $D_4$ ([[grp.zoo.d4]]): same order, class sizes, centre and central quotient, different numbers of involutions and subgroups. This is the standard witness that a normal subgroup and its quotient do not determine a group.
- **What it is easily confused with.** "All subgroups normal" with "abelian"; "unique subgroup of order $p$" with "cyclic" (true only for odd $p$, [[grp.pgroups.unique-subgroup-of-order-p]]); "non-abelian" with "a semidirect product" ([[grp.products.complement]]). Each is a false statement above with $Q_8$ as witness.
- No connection outside group theory was looked for beyond the remark that $Q_8$ sits inside Hamilton's quaternions (Exercise 14), where its elements of order $4$ multiply like the cross product of unit vectors (Proof A of the automorphism theorem).

## Check record

**Attack.** None yet. No second agent has read this lesson; every unit is marked `script` or `none` accordingly, and none is marked `attacked`.

**Script.** `checks/q8.py` (plain Python, exact arithmetic on Gaussian integers, integers modulo $3$ and fractions) asserts:

- the definition and the multiplication theorem: the eight matrices are distinct of determinant $1$; the nine products and $ABC = -I$; closure; inverses; the sign rule; every entry of the table among $A, B, C$;
- the generators theorem: each pair of $A, B, C$ generates; no single element does; every pair $x, y$ of order $4$ with $y \notin \langle x \rangle$ generates; the relations hold; the eight words $A^m B^n$ are the eight matrices;
- the subgroup lattice (all subgroups, by closing every set of up to three elements): six subgroups, the list, the unique involution, $-I$ in every non-trivial subgroup; the Hasse example;
- the Hamiltonian property (every subgroup normal; every conjugate is $x$ or $x^{-1}$), the classes, the centre (also the example), the commutators and the central quotient;
- $D_4$ as permutations of four corners: centre, class sizes, ten subgroups, element-order counts, the non-normal reflection subgroup; so the pair, the comparison theorem and the false statement on class equations;
- the automorphism theorem: exactly $24$ automorphisms, exactly the $24$ generating pairs; four inner automorphisms, each of order at most $2$, equal to the kernel of the action on the three subgroups of order $4$, whose image has six elements; the cross-product rule; the $24$ signed permutation matrices of determinant $1$; the faithful action on the four diagonals, compatible with composition; the order counts $1, 9, 8, 6$ of $S_4$; and for Proof B: $|GL_2(\mathbb{F}_3)| = 48$, $|SL_2(\mathbb{F}_3)| = 24$, the trace count, the copy $\langle A_3, B_3 \rangle$ equal to the elements of $SL_2(\mathbb{F}_3)$ with fourth power $I$, an explicit isomorphism, normality, the centraliser $\lbrace \pm I \rbrace$, $24$ conjugation automorphisms, and the kernel of the action on four lines;
- the permutation degree theorem: the regular representation is a faithful homomorphism into $S_8$;
- every witness of the five false statements;
- the answers of Exercises 1, 2, 3, 4, 5, 9, 10, 11, 12 and 14 (in Exercise 11, every subgroup of $Q_8 \times C_2$, found by closing sets of up to three elements, is normal; in Exercise 14, closure of the $24$ quaternions, conjugation by $\omega$, the element orders, normality of $Q_8$ and the three cosets).

Exercises 6, 7, 8 and 13 make no concrete claim beyond those asserted for the theorems they use, and are marked `none`. The script does not check the general arguments in the proofs, only the concrete claims; the proofs are unchecked.
