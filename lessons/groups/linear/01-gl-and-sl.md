---
id: lesson.grp.linear.gl-and-sl
title: The general and special linear groups, and the triangular subgroups
cluster: grp.linear
state: draft
assumes:
  - id: grp.foundations.group
    reason: The proof that the invertible matrices form a group checks the group axioms one by one.
  - id: grp.foundations.subgroup
    reason: The proofs that SL_n, B_n, B_n^-, U_n and T_n are subgroups of GL_n check the conditions of the subgroup test.
  - id: grp.homs.homomorphism
    reason: The determinant, and the map that sends an invertible upper triangular matrix to its diagonal entries, are shown to be homomorphisms, and both proofs of normality by a kernel use that definition.
  - id: grp.homs.kernel-normal
    reason: The proof that SL_n is normal and Proof B that U_n is normal in B_n obtain normality from being a kernel.
  - id: grp.homs.first-isomorphism
    reason: The quotients GL_n/SL_n and B_n/U_n are identified with F^* and (F^*)^n by it.
  - id: grp.products.internal-semidirect-product
    reason: The decompositions of GL_n as SL_n by the matrices diag(d, 1, ..., 1), and of B_n as U_n by T_n, are recognised from inside with its criterion (a normal subgroup and a subgroup that meet trivially and whose product is the group).
  - id: grp.actions.stabilisers-conjugate
    reason: The false statement that B_n is normal in GL_n explains its witness by the conjugate stabiliser of a flag, and Exercise 8 deduces that B_n^- is a conjugate of B_n from it.
  - id: grp.cosets.lagrange
    reason: The remark after the proof that GL_n is not abelian shows by it that GL_2(F_2) is not abelian (a subgroup of order 4 cannot sit in a group of order 6).
  - id: grp.zoo.s3
    reason: The example GL_2(F_2) is identified with S_3, the group of order 6 with three elements of order 2.
  - id: grp.actions.orbit-stabiliser
    reason: Exercise 3 checks the size of a conjugacy class in B_2(F_3) against the order of the centraliser by it.
  - id: grp.products.internal-direct-product
    reason: Exercise 7 tests whether GL_n is the internal direct product of SL_n and the scalars with its criterion.
  - id: grp.permutations.cayley
    reason: Exercise 10(b) embeds a finite group in a symmetric group by it before passing to permutation matrices.
  - id: grp.permutations.sign
    reason: Exercise 10(c) compares the determinant of a permutation matrix with the sign, which it uses as a homomorphism to the group of order 2.
  - id: grp.permutations.generators-of-sn
    reason: Exercise 10(c) uses that the transpositions generate S_n, so two homomorphisms that agree on them agree everywhere.
  - id: grp.zoo.circle
    reason: Exercise 11 names the matrices of determinant 1 it finds as a copy of the circle group.
  - id: grp.homs.inner-automorphisms
    reason: Exercise 14 shows that transpose-inverse is not an inner automorphism, using that an inner automorphism is conjugation by an element.
  - id: grp.foundations.order-of-element
    reason: Exercise 15 uses that an element with u^m = e has order dividing m.
techniques: [tech.show-normal-as-a-kernel, tech.identify-a-quotient-by-a-surjection, tech.split-with-a-section, tech.recognise-a-product-from-inside, tech.stabilise-a-flag, tech.look-at-the-smallest-case, tech.fibres-are-cosets, tech.transport-structure-along-an-isomorphism, tech.realise-inside-a-concrete-group, tech.expand-one-plus-nilpotent-binomially, tech.tabulate-and-guess]
connections:
  - from: grp.linear.sl-normal-in-gl
    rel: uses
    to: grp.homs.kernel-normal
    reason: SL_n(F) is shown normal as the kernel of the determinant, and its quotient is identified by the first isomorphism theorem.
  - from: grp.linear.unitriangular-normal-in-triangular
    rel: same-idea-as
    to: grp.linear.sl-normal-in-gl
    reason: 'Both are the kernel of a homomorphism to an abelian group (the diagonal entries, the determinant) that has a section (the diagonal matrices, the matrices diag(d, 1, ..., 1)), so both give a semidirect product decomposition by the same two moves.'
  - from: grp.linear.sl-normal-in-gl
    rel: same-idea-as
    to: grp.permutations.alternating-group
    reason: 'A_n is the kernel of the sign and SL_n(F) the kernel of the determinant; the sign of w is the determinant of its permutation matrix (Exercise 10), so when F does not have characteristic 2, A_n is the set of w whose permutation matrix lies in SL_n(F).'
  - from: grp.linear.centre-of-gl
    rel: generalises
    to: grp.linear.gl-non-abelian
    reason: The centre of GL_n(F) is the group of scalar matrices; for n at least 2 the matrix E_12(1) is not scalar, so the centre is not the whole group and GL_n(F) is not abelian. The computation of the two products of E_12(1) and E_21(1) is the first case of the computation that finds the centre.
  - from: grp.linear.bruhat
    rel: uses
    to: grp.linear.triangular-and-diagonal-groups
    reason: The Bruhat decomposition writes GL_n(F) as a disjoint union of double cosets of B_n(F), the group defined here.
  - from: grp.sylow.sylow-of-gl
    rel: uses
    to: grp.linear.triangular-and-diagonal-groups
    reason: U_n(F_p) is a Sylow p-subgroup of GL_n(F_p); its elements have order a power of p by Exercise 15 of this lesson.
checks:
  scripts: [checks/gl_and_sl.py]
  attack: {date: 2026-12-05, objections: 37, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 18 changed units and the front matter"}
---

# The general and special linear groups, and the triangular subgroups

Throughout, $F$ is a field and $F^\ast$ is its group of non-zero elements under multiplication. $\mathbb{F}_q$ is the field with $q$ elements. Vectors are columns and a matrix $g$ acts on them on the left, $v \mapsto gv$, so the product $gh$ means "first $h$, then $g$". $e_1, \dots, e_n$ is the standard basis of $F^n$, $e_{ij}$ is the $n \times n$ matrix with $1$ in row $i$ and column $j$ and $0$ elsewhere, and for $i \ne j$ we write $E_{ij}(c) = I + c\, e_{ij}$. Linear algebra over a field (bases, dimension, rank, the determinant and the rule $\det(AB) = \det A \det B$) is taken as known; where a step uses one of its facts, the step says which.

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-two-small-matrix-groups check=attacked,script -->
**Two groups of matrices in which order matters.**

*Case 1: the invertible $2 \times 2$ matrices over $\mathbb{F}_2$.* Over the field with two elements there are $16$ matrices of size $2 \times 2$, and exactly six of them have non-zero determinant:

$$I = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},\ u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix},\ l = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},\ s = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},\ r = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix},\ r' = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}.$$

Each has determinant $1$, because $1$ is the only non-zero element of $\mathbb{F}_2$. Multiply $u$ and $l$ in both orders, working modulo $2$:

$$ul = \begin{pmatrix} 1 + 1 & 1 \\ 1 & 1 \end{pmatrix} = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} = r, \qquad lu = \begin{pmatrix} 1 & 1 \\ 1 & 1 + 1 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} = r'.$$

So $ul \ne lu$, although both products have determinant $1$.

*Case 2: the real matrices with rows $(a, b)$ and $(0, d)$, where $ad \ne 0$.* Take

$$A = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}, \qquad A' = \begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}.$$

Then

$$AA' = \begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix}, \qquad A'A = \begin{pmatrix} 3 & 3 \\ 0 & 2 \end{pmatrix}, \qquad (A'A)^{-1} = \begin{pmatrix} \tfrac13 & -\tfrac12 \\ 0 & \tfrac12 \end{pmatrix}.$$

(Multiply out: $\begin{pmatrix} 3 & 3 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} \tfrac13 & -\tfrac12 \\ 0 & \tfrac12 \end{pmatrix} = \begin{pmatrix} 1 & -\tfrac32 + \tfrac32 \\ 0 & 1 \end{pmatrix} = I$.)

The two products differ in the upper right entry only. Both have diagonal entries $3 = 1 \cdot 3$ and $2 = 2 \cdot 1$, the products of the diagonal entries of the factors, and both have determinant $6$.

**Prompt.** In each case two matrices fail to commute. Which quantities attached to a matrix take the same value on the two products? Why must they? Compute $ul\,(lu)^{-1}$ in Case 1 and $AA'\,(A'A)^{-1}$ in Case 2: what do these two matrices have in common with the identity?

<details>
<summary>What the two cases share</summary>

Many quantities agree on the two products, and for a reason that has nothing to do with the matrices: $YX = X^{-1}(XY)X$, so $YX$ is a conjugate of $XY$, and every quantity that conjugation does not change takes the same value on both. In Case 1, $r$ and $r'$ both have trace $1$ and order $3$; in Case 2 both products have trace $5$. Trace, order and characteristic polynomial are such quantities. But the trace does not turn products into products: over any field the $2 \times 2$ matrices $E_{12}(1)$ and $E_{21}(1)$ have trace $2$, the trace of $I$, while their product has trace $3$, so the matrices of trace $2$ do not form a subgroup. This lesson follows the quantities of a second kind, those that turn products into products in a commutative group, because the matrices on which such a quantity takes the value $1$ do form a subgroup.

The determinant is a quantity of both kinds, and so, in Case 2, are the two diagonal entries. Each of these quantities turns a product of matrices into a product of elements of a commutative group: $\det(XY) = \det X \det Y$ in $F^\ast$, and, for upper triangular matrices, the diagonal entries of $XY$ are the products of those of $X$ and $Y$, in $F^\ast \times F^\ast$. In a commutative group the order of the factors does not matter, so the quantity cannot tell $XY$ from $YX$.

Consequently the "error" $XY(YX)^{-1}$ looks like the identity to the quantity. In Case 1, $ul\,(lu)^{-1} = r r'^{-1} = r'$ (since $r^3 = I$ and $r' = r^2$), with determinant $1$. In Case 2,

$$AA'\,(A'A)^{-1} = \begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} \tfrac13 & -\tfrac12 \\ 0 & \tfrac12 \end{pmatrix} = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix},$$

which has determinant $1$ and diagonal entries $1, 1$. The matrices on which such a quantity takes the value $1$ form a subgroup, and the lesson shows that it is normal: the matrices of determinant $1$ inside all invertible matrices, and the upper triangular matrices with $1$ on the diagonal inside the invertible upper triangular ones. In Case 1 the determinant sees nothing, since $\mathbb{F}_2^\ast$ has one element; there the first subgroup is the whole group.

</details>

## Statements

<!-- unit: kind=definition id=grp.linear.general-linear-group check=attacked -->
**Definition and proposition (the general linear group).** Let $n \ge 1$ and let $M_n(F)$ be the set of $n \times n$ matrices with entries in $F$. A matrix $A \in M_n(F)$ is *invertible* if there is $B \in M_n(F)$ with $AB = BA = I$; then $B$ is unique and is written $A^{-1}$. The *general linear group* is

$$GL_n(F) = \lbrace A \in M_n(F) : A \text{ is invertible} \rbrace ,$$

with matrix multiplication as its operation. It is a group, with identity $I$.

The same set has two other descriptions, and their agreement is a fact of linear algebra:

1. *By the determinant.* $A$ is invertible exactly when $\det A \ne 0$.
2. *As linear maps.* Sending $A$ to the map $v \mapsto Av$ is a bijection from $M_n(F)$ to the set of linear maps $F^n \to F^n$, under which a product of matrices goes to the composite of maps. It carries $GL_n(F)$ onto the set of invertible linear maps of $F^n$, so $GL_n(F)$ is the same group as the group of invertible linear maps of $F^n$ under composition.

For $n = 1$ a matrix is a single entry and $GL_1(F) = F^\ast$.

<!-- unit: kind=theorem id=grp.linear.gl-non-abelian check=attacked -->
**Proposition ($GL_n$ is not abelian once $n \ge 2$).** $GL_1(F) = F^\ast$ is abelian. For every $n \ge 2$ and every field $F$, $\mathbb{F}_2$ included, $GL_n(F)$ is not abelian: $E_{12}(1)\, E_{21}(1) \ne E_{21}(1)\, E_{12}(1)$.

<!-- unit: kind=definition id=grp.linear.special-linear-group check=attacked -->
**Definition and proposition (the special linear group).** The *special linear group* is

$$SL_n(F) = \lbrace A \in GL_n(F) : \det A = 1 \rbrace .$$

It is a subgroup of $GL_n(F)$.

<!-- unit: kind=theorem id=grp.linear.sl-normal-in-gl check=attacked -->
**Theorem ($SL_n$ is normal, with quotient $F^\ast$).** Let $n \ge 1$.

1. The determinant $\det : GL_n(F) \to F^\ast$ is a surjective homomorphism with kernel $SL_n(F)$.
2. Hence $SL_n(F) \trianglelefteq GL_n(F)$, and $GL_n(F)/SL_n(F) \cong F^\ast$. In particular $[GL_n(F) : SL_n(F)] = |F^\ast|$, which is $q - 1$ when $F = \mathbb{F}_q$.
3. Let $D = \lbrace \mathrm{diag}(d, 1, \dots, 1) : d \in F^\ast \rbrace$. Then $D \le GL_n(F)$, $D \cong F^\ast$, and $GL_n(F)$ is the internal semidirect product of $SL_n(F)$ by $D$: every $A \in GL_n(F)$ is uniquely $A = SM$ with $S \in SL_n(F)$ and $M \in D$. When $n \ge 2$ and $F \ne \mathbb{F}_2$, $D$ is not normal, so the product is not direct.

<!-- unit: kind=definition id=grp.linear.triangular-and-diagonal-groups check=attacked -->
**Definition and proposition (the triangular and diagonal groups).** A matrix $A = (a_{ij})$ is *upper triangular* if $a_{ij} = 0$ whenever $i > j$, and *lower triangular* if $a_{ij} = 0$ whenever $i < j$. Define, inside $GL_n(F)$:

- $B_n(F)$, the invertible upper triangular matrices;
- $B_n^-(F)$, the invertible lower triangular matrices;
- $U_n(F)$, the upper triangular matrices with every diagonal entry equal to $1$ (the *upper unitriangular* matrices);
- $T_n(F)$, the invertible diagonal matrices, written $\mathrm{diag}(t_1, \dots, t_n)$.

A triangular matrix is invertible exactly when all its diagonal entries are non-zero, because its determinant is the product of its diagonal entries. So $U_n(F) \subseteq SL_n(F)$. Each of the four sets is a subgroup of $GL_n(F)$, and $T_n(F) = B_n(F) \cap B_n^-(F)$, $U_n(F) \le B_n(F)$, $T_n(F) \le B_n(F)$.

*The flag description.* Put $V_0 = 0$ and $V_j = \langle e_1, \dots, e_j \rangle$ for $1 \le j \le n$. A matrix $A$ is upper triangular exactly when $A V_j \subseteq V_j$ for every $j$, and upper unitriangular exactly when $(A - I) V_j \subseteq V_{j-1}$ for every $j \ge 1$. The chain $V_1 \subset V_2 \subset \dots \subset V_{n-1}$ is the *standard flag*.

<!-- unit: kind=theorem id=grp.linear.unitriangular-normal-in-triangular check=attacked,script -->
**Theorem ($U_n$ is normal in $B_n$, with quotient $(F^\ast)^n$).** Let $n \ge 1$ and let $\delta : B_n(F) \to (F^\ast)^n$ send a matrix $b = (b_{ij})$ to its diagonal entries $(b_{11}, \dots, b_{nn})$.

1. $\delta$ is a surjective homomorphism with kernel $U_n(F)$. Hence $U_n(F) \trianglelefteq B_n(F)$ and $B_n(F)/U_n(F) \cong (F^\ast)^n$.
2. $B_n(F)$ is the internal semidirect product of $U_n(F)$ by $T_n(F)$: every $b \in B_n(F)$ is uniquely $b = ut$ with $u \in U_n(F)$ and $t \in T_n(F)$.
3. For $n = 2$, conjugation of a unitriangular matrix by an invertible upper triangular one is given by

$$\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}^{-1} = \begin{pmatrix} 1 & ax/d \\ 0 & 1 \end{pmatrix} \qquad (a, d \in F^\ast,\ b, x \in F).$$

So $B_2(F)$ acts on $U_2(F) \cong (F, +)$ by multiplying $x$ by $a/d$, and the entry $b$ plays no part.

## Proofs

<!-- unit: kind=proof id=grp.linear.general-linear-group.proof-check-the-axioms of=grp.linear.general-linear-group check=attacked -->
**Proof that $GL_n(F)$ is a group.**

*Idea.* The inverse of a product is the product of the inverses in the other order; everything else is inherited from matrix multiplication.

*Closure.* Let $A, B \in GL_n(F)$. Then $(AB)(B^{-1}A^{-1}) = A(BB^{-1})A^{-1} = AA^{-1} = I$, and in the same way $(B^{-1}A^{-1})(AB) = I$, using that matrix multiplication is associative (linear algebra). So $AB$ is invertible.

*Associativity.* Matrix multiplication is associative on all of $M_n(F)$, so in particular on $GL_n(F)$.

*Identity.* $I \cdot I = I$, so $I \in GL_n(F)$, and $IA = AI = A$ for every $A$.

*Inverses.* If $A \in GL_n(F)$ then the equations $AA^{-1} = A^{-1}A = I$ say also that $A^{-1}$ is invertible, with inverse $A$. So $A^{-1} \in GL_n(F)$.

*Uniqueness of the inverse.* If $AB = BA = I$ and $AC = CA = I$ then $B = B(AC) = (BA)C = C$.

By the definition of a group ([[grp.foundations.group]]), $GL_n(F)$ is a group. $\blacksquare$

*Uses.* [[grp.foundations.group]]; associativity of matrix multiplication.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.gl-non-abelian.proof-two-transvections of=grp.linear.gl-non-abelian check=attacked,script -->
**Proof that $GL_n(F)$ is not abelian for $n \ge 2$.**

*Idea.* Two elementary transvections in the top left corner already fail to commute, and the difference between their two products is $e_{11} - e_{22}$, which is not $0$ in any field.

For $n = 1$, $GL_1(F) = F^\ast$ is abelian because multiplication in a field is commutative.

Let $n \ge 2$. The matrices $E_{12}(1) = I + e_{12}$ and $E_{21}(1) = I + e_{21}$ have determinant $1$, being triangular with $1$ on the diagonal, so they lie in $GL_n(F)$. The products of the matrices $e_{ij}$ obey $e_{ij} e_{kl} = e_{il}$ if $j = k$ and $e_{ij} e_{kl} = 0$ otherwise (multiply the matrices). So

$$\begin{aligned} E_{12}(1)\, E_{21}(1) &= I + e_{12} + e_{21} + e_{12}e_{21} = I + e_{12} + e_{21} + e_{11}, \\ E_{21}(1)\, E_{12}(1) &= I + e_{21} + e_{12} + e_{21}e_{12} = I + e_{12} + e_{21} + e_{22}. \end{aligned}$$

The two products differ by $e_{11} - e_{22}$, whose $(1,1)$ entry is $1 \ne 0$ in every field. So they are different, and $GL_n(F)$ is not abelian. Over $\mathbb{F}_2$ with $n = 2$ these are the products $ul = r$ and $lu = r'$ of the pair. $\blacksquare$

*Uses.* [[grp.linear.general-linear-group]].
*Packaging.* Direct: a witness.

A second idea comes to mind, to embed a non-abelian group of permutations by permutation matrices (Exercise 10), but it needs $n \ge 3$, since $S_2$ is abelian. For $n = 2$ over $\mathbb{F}_2$ a counting argument works instead. In an abelian group the elements $x$ with $x^2 = e$ form a subgroup, since $(xy)^2 = x^2y^2$ there. $GL_2(\mathbb{F}_2)$ has three elements of order $2$ ([[grp.linear.eg-gl2-f2]]), so with $I$ that subgroup would have order $4$, which does not divide $6$ ([[grp.cosets.lagrange]]). So $GL_2(\mathbb{F}_2)$ is not abelian, and no pair of non-commuting elements is named. The same count works over some other fields but not over all. In $GL_2(\mathbb{F}_3)$, of order $48$, the elements with $x^2 = I$ are $I$, $-I$ and the $12$ conjugates of $\mathrm{diag}(1, -1)$, $14$ in all, and $14$ does not divide $48$. In $GL_2(\mathbb{F}_5)$, of order $480$, there are $32$ of them, and $32$ divides $480$, so the count proves nothing there; over an infinite field there is no finite order to divide. So the proof above is the one that covers every field.

<!-- unit: kind=proof id=grp.linear.special-linear-group.proof-subgroup-test of=grp.linear.special-linear-group check=attacked -->
**Proof that $SL_n(F)$ is a subgroup.**

*Idea.* The determinant is multiplicative, so "determinant $1$" is kept by products and inverses.

$\det I = 1$, so $I \in SL_n(F)$. If $\det A = \det B = 1$ then $\det(AB) = \det A \det B = 1$. If $\det A = 1$ then $1 = \det I = \det(A A^{-1}) = \det A \det A^{-1} = \det A^{-1}$. By the subgroup test ([[grp.foundations.subgroup]]), $SL_n(F) \le GL_n(F)$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]]; the multiplicativity of the determinant.
*Packaging.* Direct. The theorem below gives a second packaging: a kernel is always a subgroup.

<!-- unit: kind=proof id=grp.linear.sl-normal-in-gl.proof-kernel-of-determinant of=grp.linear.sl-normal-in-gl check=attacked -->
**Proof that $SL_n(F)$ is normal, with quotient $F^\ast$.**

*Idea.* $SL_n(F)$ is the kernel of the determinant, which is a homomorphism onto $F^\ast$ with the section $d \mapsto \mathrm{diag}(d, 1, \dots, 1)$.

*Statement 1.* For $A \in GL_n(F)$, $\det A \ne 0$, so $\det$ maps $GL_n(F)$ into $F^\ast$. The rule $\det(AB) = \det A \det B$ (linear algebra) says that $\det$ is a homomorphism ([[grp.homs.homomorphism]]). For $d \in F^\ast$ let $s(d) = \mathrm{diag}(d, 1, \dots, 1)$; its determinant is $d$, the product of its diagonal entries. So $\det$ is surjective. Its kernel is the set of $A$ with $\det A = 1$, which is $SL_n(F)$ by definition.

*Statement 2.* A kernel is a normal subgroup ([[grp.homs.kernel-normal]]). Written out, for $X \in GL_n(F)$ and $A \in SL_n(F)$,

$$\det(XAX^{-1}) = \det X \cdot \det A \cdot (\det X)^{-1} = \det A = 1,$$

where the middle step uses that $F^\ast$ is commutative. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) applied to the surjective homomorphism $\det$, $GL_n(F)/SL_n(F) \cong F^\ast$, and the index is the order of $F^\ast$.

*Statement 3.* The map $s : F^\ast \to GL_n(F)$ is a homomorphism, because $\mathrm{diag}(d, 1, \dots, 1)\,\mathrm{diag}(d', 1, \dots, 1) = \mathrm{diag}(dd', 1, \dots, 1)$, and it is injective. So $D = s(F^\ast)$ is a subgroup isomorphic to $F^\ast$. Moreover $\det(s(d)) = d$, so $\det \circ s$ is the identity of $F^\ast$: $s$ is a section of $\det$. Now:

- $SL_n(F) \cap D = \lbrace I \rbrace$, since $\det s(d) = d$ equals $1$ only for $d = 1$.
- $SL_n(F)\, D = GL_n(F)$: for $A \in GL_n(F)$ put $M = s(\det A)$ and $S = A M^{-1}$; then $\det S = \det A \cdot (\det A)^{-1} = 1$ and $A = SM$.

$SL_n(F)$ is normal by statement 2. By the criterion for an internal semidirect product ([[grp.products.internal-semidirect-product]]), $GL_n(F)$ is the semidirect product of $SL_n(F)$ by $D$, and the factorisation $A = SM$ is unique.

Finally let $n \ge 2$ and $F \ne \mathbb{F}_2$, and take $d \in F^\ast$ with $d \ne 1$. Working in the top left $2 \times 2$ corner,

$$E_{12}(1)\, s(d)\, E_{12}(1)^{-1} = \begin{pmatrix} d & 1 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} d & 1 - d \\ 0 & 1 \end{pmatrix}$$

in that corner, with $1$ elsewhere on the diagonal and $0$ off it. The result is not diagonal, so it is not in $D$. So $D$ is not normal, and the semidirect product is not direct. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.products.internal-semidirect-product]]; the multiplicativity of the determinant.
*Packaging.* Direct.

**On a second proof.** Every proof of the normality of $SL_n(F)$ known to the writer uses the multiplicativity of the determinant somewhere. Stating "$\det$ is a homomorphism and $SL_n$ is its kernel" and computing $\det(XAX^{-1}) = \det A$ directly are the same idea in two packagings, so this theorem is given one proof. A proof that avoided the determinant would have to describe $SL_n(F)$ in some other way, for instance as the subgroup generated by all conjugates of the elementary transvections. That subgroup is normal because its generating set is closed under conjugation, a step that does not use the determinant. But identifying it with $SL_n(F)$ does: the conjugates lie in $SL_n(F)$ because conjugation keeps the determinant, and the reduction of a matrix $A \in SL_n(F)$ by elementary transvections ends at $\mathrm{diag}(1, \dots, 1, d)$ with $d = \det A = 1$, which is proved later, in [[grp.linear.transvections-generate]]. So this is a longer road that still passes through the same fact. This paragraph describes that later proof; nothing in this lesson depends on it.

<!-- unit: kind=proof id=grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag of=grp.linear.triangular-and-diagonal-groups check=attacked -->
**Proof that $B_n$, $B_n^-$, $U_n$ and $T_n$ are subgroups.**

*Idea.* Read "upper triangular" as "carries each $V_j$ into itself" and "unitriangular" as "moves each vector of $V_j$ only by a vector of $V_{j-1}$". Both conditions are kept by composites and inverses of invertible maps.

*The flag description.* Column $j$ of $A$ is $Ae_j$. The matrix $A$ is upper triangular exactly when $Ae_j$ has zero entries below row $j$, that is, $Ae_j \in V_j$, for every $j$. Since $V_j$ is spanned by $e_1, \dots, e_j$ and $e_i \in V_i \subseteq V_j$ for $i \le j$, this is the same as $AV_j \subseteq V_j$ for every $j$. Similarly, $A$ is upper unitriangular exactly when $Ae_j - e_j \in V_{j-1}$ for every $j$, which is the same as $(A - I)V_j \subseteq V_{j-1}$ for every $j$.

*$B_n(F)$.* $I$ carries each $V_j$ into itself. If $A, A'$ carry each $V_j$ into itself then so does $AA'$. If $A$ is invertible and $AV_j \subseteq V_j$, then $AV_j = V_j$, because $A$ is injective, so $AV_j$ has the same dimension as $V_j$ (linear algebra); applying $A^{-1}$ gives $V_j = A^{-1}V_j$. So $A^{-1} \in B_n(F)$. By the subgroup test ([[grp.foundations.subgroup]]), $B_n(F) \le GL_n(F)$.

*$U_n(F)$.* $U_n(F) \subseteq B_n(F) \subseteq GL_n(F)$, and $I \in U_n(F)$. Let $A, A' \in U_n(F)$ and $v \in V_j$. Then

$$AA'v - v = A(A'v - v) + (Av - v).$$

Here $A'v - v \in V_{j-1}$, and $A$ carries $V_{j-1}$ into itself, so the first term lies in $V_{j-1}$; the second lies in $V_{j-1}$ because $A \in U_n(F)$. So $AA' \in U_n(F)$. For the inverse, $A^{-1}v - v = -A^{-1}(Av - v) \in A^{-1}V_{j-1} = V_{j-1}$, using what was shown for $B_n(F)$. So $A^{-1} \in U_n(F)$.

*$T_n(F)$.* $I$ is diagonal, so $I \in T_n(F)$. $\mathrm{diag}(t_1, \dots, t_n)\, \mathrm{diag}(t'_1, \dots, t'_n) = \mathrm{diag}(t_1t'_1, \dots, t_nt'_n)$, and the inverse of $\mathrm{diag}(t_1, \dots, t_n)$ is $\mathrm{diag}(t_1^{-1}, \dots, t_n^{-1})$. Both are diagonal, so $T_n(F) \le GL_n(F)$.

*$B_n^-(F)$.* A matrix is lower triangular exactly when its transpose is upper triangular. Transposing reverses products, $(AA')^T = A'^T A^T$, and $(A^{-1})^T = (A^T)^{-1}$, because $A^T (A^{-1})^T = (A^{-1}A)^T = I$. $I$ is lower triangular, so $I \in B_n^-(F)$. If $A, A' \in B_n^-(F)$ then $(AA')^T = A'^T A^T \in B_n(F)$ and $(A^{-1})^T = (A^T)^{-1} \in B_n(F)$; that is, $AA', A^{-1} \in B_n^-(F)$.

*The remaining claims.* A matrix that is both upper and lower triangular is diagonal, so $B_n(F) \cap B_n^-(F) = T_n(F)$; and $U_n(F)$ and $T_n(F)$ are subgroups contained in $B_n(F)$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]]; dimension of subspaces and the determinant of a triangular matrix.
*Packaging.* Direct.

The entries can also be multiplied out directly: $(AA')_{ij} = \sum_k a_{ik} a'_{kj}$, and when both are upper triangular every term with $k < i$ or $k > j$ is $0$. That route is shorter for closure under products and longer for inverses; the flag route treats both at once and is the one that shows why the subgroups are there.

<!-- unit: kind=proof id=grp.linear.unitriangular-normal-in-triangular.proof-conjugation-formula of=grp.linear.unitriangular-normal-in-triangular check=attacked,script -->
**Proof A: conjugate directly.**

*Idea.* Compute the conjugate. For $n = 2$ the product can be multiplied out. For general $n$, a unitriangular matrix moves each vector of $V_j$ by a vector of $V_{j-1}$, and an element of $B_n(F)$ carries each $V_j$ and $V_{j-1}$ to itself, so conjugating does not disturb the property.

*The case $n = 2$ (statement 3).* Let $g = \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ with $a, d \in F^\ast$, $b \in F$, and $u = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. Multiplying out,

$$g^{-1} = \begin{pmatrix} 1/a & -b/(ad) \\ 0 & 1/d \end{pmatrix}, \qquad gu = \begin{pmatrix} a & ax + b \\ 0 & d \end{pmatrix},$$

and

$$gug^{-1} = \begin{pmatrix} a & ax + b \\ 0 & d \end{pmatrix} \begin{pmatrix} 1/a & -b/(ad) \\ 0 & 1/d \end{pmatrix} = \begin{pmatrix} 1 & -\dfrac{b}{d} + \dfrac{ax + b}{d} \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & ax/d \\ 0 & 1 \end{pmatrix}.$$

The result lies in $U_2(F)$. So $U_2(F)$ is normal in $B_2(F)$, and the formula shows how: $x$ is multiplied by $a/d$, and $b$ cancels.

*General $n$ (normality in statement 1).* Let $g \in B_n(F)$, $u \in U_n(F)$ and $v \in V_j$. By the flag description of [[grp.linear.triangular-and-diagonal-groups]], $g^{-1}v \in V_j$, then $u(g^{-1}v) - g^{-1}v \in V_{j-1}$, and $g$ carries $V_{j-1}$ into itself. So

$$(gug^{-1})v - v = g\bigl(u(g^{-1}v) - g^{-1}v\bigr) \in gV_{j-1} = V_{j-1}.$$

That holds for every $j$ and every $v \in V_j$, so $gug^{-1} \in U_n(F)$. Hence $U_n(F) \trianglelefteq B_n(F)$. $\blacksquare$

*Uses.* [[grp.linear.triangular-and-diagonal-groups]] (the flag description and that $B_n(F)$ is a group).
*Packaging.* Direct: compute the conjugate.

This proof gives normality and the formula; it does not by itself identify the quotient or the complement.

<!-- unit: kind=proof id=grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal of=grp.linear.unitriangular-normal-in-triangular check=attacked -->
**Proof B: $U_n$ is the kernel of the diagonal.**

*Idea.* The diagonal of a product of upper triangular matrices is the product of the diagonals. So reading off the diagonal is a homomorphism to the abelian group $(F^\ast)^n$; its kernel is $U_n(F)$, and the diagonal matrices give a section.

*$\delta$ is a homomorphism.* Let $b, c \in B_n(F)$. For each $i$, $(bc)_{ii} = \sum_k b_{ik} c_{ki}$. If $k < i$ then $b_{ik} = 0$, because $b$ is upper triangular; if $k > i$ then $c_{ki} = 0$, because $c$ is. So $(bc)_{ii} = b_{ii}c_{ii}$, that is $\delta(bc) = \delta(b)\delta(c)$, with the product in $(F^\ast)^n$ taken entry by entry. The entries $b_{ii}$ are non-zero because $b$ is invertible and $\det b = b_{11} \cdots b_{nn}$, so $\delta$ does land in $(F^\ast)^n$.

*Kernel and image.* $\delta(b) = (1, \dots, 1)$ exactly when every diagonal entry is $1$, that is $b \in U_n(F)$. For $(t_1, \dots, t_n) \in (F^\ast)^n$ the matrix $\tau(t_1, \dots, t_n) = \mathrm{diag}(t_1, \dots, t_n)$ lies in $B_n(F)$ and $\delta(\tau(t)) = t$. So $\delta$ is surjective, and $\tau$ is a homomorphism with $\delta \circ \tau$ the identity: a section, with image $T_n(F)$.

*Statement 1.* $U_n(F) = \ker \delta$ is normal in $B_n(F)$ ([[grp.homs.kernel-normal]]), and $B_n(F)/U_n(F) \cong (F^\ast)^n$ by the first isomorphism theorem ([[grp.homs.first-isomorphism]]).

*Statement 2.* $U_n(F) \cap T_n(F) = \lbrace I \rbrace$, since a diagonal matrix with diagonal entries $1$ is $I$. For $b \in B_n(F)$ put $t = \tau(\delta(b)) \in T_n(F)$ and $u = bt^{-1}$; then $\delta(u) = \delta(b)\delta(b)^{-1} = (1, \dots, 1)$, so $u \in U_n(F)$ and $b = ut$. By [[grp.products.internal-semidirect-product]], $B_n(F)$ is the semidirect product of $U_n(F)$ by $T_n(F)$, and the factorisation $b = ut$ is unique. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.products.internal-semidirect-product]]; the determinant of a triangular matrix.
*Packaging.* Direct.

**Comparing the two proofs.** They rest on different ideas. Proof A looks at what a unitriangular matrix does to the standard flag and checks that conjugation by a flag-preserving matrix keeps that behaviour; Proof B finds a homomorphism to an abelian group whose kernel is $U_n(F)$ and never looks at a conjugate. Proof A, in the case $n = 2$, shows what Proof B hides: how $B_2(F)$ acts on $U_2(F)$, by multiplication of $x$ by $a/d$, which is the data needed to rebuild $B_2(F)$ as a semidirect product. For general $n$ that data is the action of $T_n(F)$ on $U_n(F)$, which neither proof writes down: for $t = \mathrm{diag}(t_1, \dots, t_n)$, multiplying by $t$ on the left scales row $i$ by $t_i$ and multiplying by $t^{-1}$ on the right scales column $j$ by $t_j^{-1}$, so $(tut^{-1})_{ij} = t_i u_{ij} t_j^{-1}$. Proof B shows what Proof A hides: the quotient $(F^\ast)^n$ and the complement $T_n(F)$. Each generalises in its own direction. Proof B works for any subgroup that is a kernel, and over any commutative ring in place of $F$. Proof A works for the stabiliser of any flag and the matrices that act as the identity on its successive quotients, flags with fewer subspaces included. Proof B generalises there too, with the diagonal blocks in place of the diagonal entries: reading off the diagonal blocks is a homomorphism from the stabiliser of the flag to a product of general linear groups, with kernel the matrices that act as the identity on the successive quotients. The target is then not abelian, which Proof B never needed for normality, though it is needed to call the quotient abelian. Proof B, read for the determinant in place of $\delta$, is the proof that $SL_n(F)$ is normal: the two theorems of this lesson are the same idea.

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-rectangular-matrices-under-addition check=attacked -->
**Example (rectangular matrices under addition).** Let $M_{n \times m}(\mathbb{R})$ be the set of real matrices with $n$ rows and $m$ columns. Under entrywise addition it is a group: the sum of two such matrices is one, addition is associative, the zero matrix is the identity and $-A$ is the inverse of $A$. It is abelian, because addition of real numbers is commutative. Listing the entries row by row is a bijection to $\mathbb{R}^{nm}$ that turns addition of matrices into addition of vectors, so $M_{n \times m}(\mathbb{R}) \cong (\mathbb{R}^{nm}, +)$.

This group and $GL_n(\mathbb{R})$ are different groups on different sets. When $n \ne m$ two matrices in $M_{n \times m}(\mathbb{R})$ cannot even be multiplied. When $n = m$ the set $GL_n(\mathbb{R})$ sits inside $M_n(\mathbb{R})$, but it is not a subgroup of $(M_n(\mathbb{R}), +)$: it does not contain the zero matrix, the identity for addition, and it is not closed under addition, since $I + (-I) = 0$. The two operations on $M_n(\mathbb{R})$ have different identities ($0$ and $I$) and nothing to do with each other as groups.

<!-- unit: kind=example id=grp.linear.eg-gl2-f2 check=attacked,script -->
**Example ($GL_2(\mathbb{F}_2)$ in full).** The six matrices of the pair are all of $GL_2(\mathbb{F}_2)$: the matrix with rows $(x_1, x_2)$ and $(x_3, x_4)$ is invertible exactly when $x_1x_4 - x_2x_3 = 1$ in $\mathbb{F}_2$, and running through the sixteen matrices gives exactly those six. Their orders are

| Matrix | $I$ | $u$ | $l$ | $s$ | $r$ | $r'$ |
|---|---|---|---|---|---|---|
| Order | $1$ | $2$ | $2$ | $2$ | $3$ | $3$ |

For instance $u^2 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix} = I$ over $\mathbb{F}_2$, $r^2 = r'$ and $r^3 = r r' = I$. Every element has determinant $1$, so $SL_2(\mathbb{F}_2) = GL_2(\mathbb{F}_2)$. The triangular subgroups are tiny: $T_2(\mathbb{F}_2) = \lbrace I \rbrace$, since $1$ is the only non-zero element, and $B_2(\mathbb{F}_2) = U_2(\mathbb{F}_2) = \lbrace I, u \rbrace$. The products $ul = r$, $lu = r'$ and $ulu = s$ show that $u$ and $l$ generate the group. A group of order $6$ with three elements of order $2$ and two of order $3$ is a copy of $S_3$ ([[grp.zoo.s3]]); the isomorphism comes from letting the group permute the three non-zero vectors of $\mathbb{F}_2^2$, which is `grp.linear.psl2-f2-is-s3`.

<!-- unit: kind=example id=grp.linear.eg-real-upper-triangular-2x2 check=attacked,script -->
**Example ($B_2(\mathbb{R})$ written out).** For $a, d, a', d' \in \mathbb{R}^\ast$ and $b, b' \in \mathbb{R}$,

$$\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \begin{pmatrix} a' & b' \\ 0 & d' \end{pmatrix} = \begin{pmatrix} aa' & ab' + bd' \\ 0 & dd' \end{pmatrix}, \qquad \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}^{-1} = \begin{pmatrix} 1/a & -b/(ad) \\ 0 & 1/d \end{pmatrix}.$$

The diagonal of the product is the product of the diagonals, $(aa', dd')$, which is the homomorphism $\delta$ of [[grp.linear.unitriangular-normal-in-triangular]] for $n = 2$. All the non-commutativity is in the corner: the product in the other order has corner $a'b + b'd$, which differs from $ab' + bd'$ in general. Case 2 of the pair is the instance $a = 1, b = 1, d = 2$ and $a' = 3, b' = 0, d' = 1$.

<!-- unit: kind=example id=grp.linear.eg-integer-matrices check=attacked,script -->
**Example (integer matrices: the determinant must be a unit).** Over the integers, $GL_n(\mathbb{Z})$ is the set of integer matrices $A$ with an integer inverse: some integer matrix $B$ with $AB = BA = I$. It is a group by the proof for fields, word for word, since that proof used only associativity.

*$GL_n(\mathbb{Z})$ is the set of integer matrices with determinant $1$ or $-1$.* If $AB = I$ with $A, B$ integer matrices, then $\det A \det B = 1$ with both determinants integers, so $\det A = \pm 1$. Conversely the adjugate matrix $\mathrm{adj}(A)$, whose entries are signed minors of $A$ and so are integers, satisfies $A\,\mathrm{adj}(A) = \mathrm{adj}(A)\,A = (\det A) I$ (linear algebra); if $\det A = \pm 1$ then $\pm\mathrm{adj}(A)$ is an integer inverse.

*Non-zero determinant is the wrong test.* $\begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ has determinant $2 \ne 0$, but its inverse $\begin{pmatrix} 1/2 & 0 \\ 0 & 1 \end{pmatrix}$ is not an integer matrix. On the other hand $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ has determinant $1$ and integer inverse $\begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$. Over a field every non-zero element is a unit, which is why the test there reads "$\det A \ne 0$".

*The theorem survives.* The determinant is a surjective homomorphism from $GL_n(\mathbb{Z})$ onto the group of units $\lbrace 1, -1 \rbrace$ (surjective because of $\mathrm{diag}(-1, 1, \dots, 1)$), with kernel $SL_n(\mathbb{Z})$. So $SL_n(\mathbb{Z})$ is normal of index $2$. More generally, let $R$ be a commutative ring and $R^\ast$ its group of units, and let $GL_n(R)$ be the set of $n \times n$ matrices over $R$ that have an inverse with entries in $R$. The same two arguments show that $A \in GL_n(R)$ exactly when $\det A \in R^\ast$. Then [[grp.linear.sl-normal-in-gl]] holds with $R^\ast$ in place of $F^\ast$, and with the condition $F \ne \mathbb{F}_2$ in statement 3 replaced by $R^\ast \ne \lbrace 1 \rbrace$: the proof of statement 3 takes a unit $d \ne 1$, and then the entry $1 - d$ is not $0$. The replacement is needed. In the ring $\mathbb{F}_2 \times \mathbb{F}_2$, with operations taken in each coordinate, the only unit is $(1, 1)$, since an element with a coordinate $0$ has no inverse; so $D = \lbrace I \rbrace$, which is normal, although the ring is not $\mathbb{F}_2$.

<!-- unit: kind=example id=grp.linear.eg-sl-n-real-is-normal-of-infinite-index check=attacked -->
**Example (the cosets of $SL_n(\mathbb{R})$).** For $A, A' \in GL_n(\mathbb{R})$, $A' \in A\,SL_n(\mathbb{R})$ exactly when $\det(A^{-1}A') = 1$, that is, when $\det A' = \det A$. So the left coset of $A$ is the set of all invertible matrices with the same determinant as $A$, and in the same way so is the right coset: the cosets are the fibres of $\det$. There is one for each non-zero real number, so $SL_n(\mathbb{R})$ has infinite index, and yet, for $n \ge 2$, it is itself a large group, containing for instance every $E_{ij}(c)$. Normality, finite index and size have nothing to do with one another here: $SL_n(\mathbb{R})$ is a normal subgroup of infinite index whose quotient $\mathbb{R}^\ast$ is abelian. For $n = 1$, $SL_1(\mathbb{R}) = \lbrace 1 \rbrace$ and the cosets are single points.

<!-- unit: kind=false-statement id=grp.linear.false-all-matrices-form-a-group check=attacked,script -->
**False: "the $n \times n$ matrices form a group under multiplication", and its repair "the non-zero $n \times n$ matrices form a group under multiplication" (for $n \ge 2$).**

*Why it is tempting.* Matrix multiplication is associative and $I$ is an identity for it, so two of the three axioms hold on all of $M_n(F)$. For $n = 1$ the non-zero matrices are $F^\ast$, which is a group.

*Witness.* The zero matrix has no inverse, since $0 \cdot B = 0 \ne I$ for every $B$. For $n = 2$, the non-zero matrix $e_{11} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ has determinant $0$, so no inverse; and the non-zero matrix $e_{12} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ has $e_{12}e_{12} = 0$, so the non-zero matrices are not even closed under multiplication. For larger $n$ use the same matrices in the top left corner, with zeros elsewhere.

*Where the argument fails.* At inverses, and for the repaired statement at closure as well. The step "non-zero, hence invertible" holds in a field, which is the case $n = 1$, and fails for $n \ge 2$, where a non-zero matrix can have rank less than $n$. The correct repair keeps the matrices of non-zero determinant, which is $GL_n(F)$.

<!-- unit: kind=false-statement id=grp.linear.false-diagonal-normal-in-triangular check=attacked,script -->
**False: "$T_n(F)$ is normal in $B_n(F)$."**

*Why it is tempting.* $B_n(F)$ is the product of $U_n(F)$ and $T_n(F)$ with trivial intersection, and $T_n(F)$ is the image of the homomorphism "keep the diagonal", so it looks as symmetric with $U_n(F)$ as a direct product would be.

*Witness.* Let $n \ge 2$ and suppose $F$ has more than two elements, so that $F^\ast$ has two different elements $a \ne d$. In the top left $2 \times 2$ corner, with $1$ elsewhere on the diagonal,

$$E_{12}(1) \begin{pmatrix} a & 0 \\ 0 & d \end{pmatrix} E_{12}(1)^{-1} = \begin{pmatrix} a & d \\ 0 & d \end{pmatrix} \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} a & d - a \\ 0 & d \end{pmatrix},$$

which is not diagonal because $d - a \ne 0$. Over $\mathbb{F}_3$ with $a = 1$, $d = 2$ the conjugate is $\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$.

*The exceptions.* For $n = 1$, $T_1(F) = B_1(F) = F^\ast$, so $T_1(F)$ is the whole group and is normal. Over $\mathbb{F}_2$ the group $T_n(\mathbb{F}_2)$ is trivial, because $1$ is the only non-zero element, so it is normal for a reason that says nothing. In every other case, $n \ge 2$ and $F \ne \mathbb{F}_2$, the witness applies.

*Where the argument fails.* In a semidirect product only the first factor is required to be normal ([[grp.products.internal-semidirect-product]]). The image of a homomorphism is a subgroup of the target, not a normal subgroup of the source, and $T_n(F)$ is normal in $B_n(F)$ exactly when the semidirect product is direct, which the witness rules out.

<!-- unit: kind=false-statement id=grp.linear.false-triangular-normal-in-gl check=attacked,script -->
**False: "$B_n(F)$ is normal in $GL_n(F)$" (for $n \ge 2$).**

*Why it is tempting.* $U_n(F)$ is normal in $B_n(F)$ and $SL_n(F)$ is normal in $GL_n(F)$, and $B_n(F)$ is defined by a condition on entries that looks as natural as "determinant $1$".

*Witness.* Let $w_0$ be the permutation matrix that reverses the basis, $w_0 e_j = e_{n+1-j}$. It is its own inverse, and $(w_0 A w_0^{-1})_{ij} = a_{n+1-i,\, n+1-j}$: conjugating by $w_0$ turns the matrix upside down and back to front. So it carries upper triangular matrices to lower triangular ones. For $n = 2$,

$$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},$$

that is $w_0 E_{12}(1) w_0^{-1} = E_{21}(1) \notin B_2(F)$, over every field.

*Where the argument fails.* "Upper triangular" is not a condition that conjugation preserves; "determinant $1$" is, because the determinant is a homomorphism to an abelian group. Seen through the flag, $B_n(F)$ is the stabiliser of the standard flag, and a conjugate $gB_n(F)g^{-1}$ is the stabiliser of the flag $gV_1 \subset gV_2 \subset \cdots$ ([[grp.actions.stabilisers-conjugate]]). For $g = w_0$ that is the opposite flag, with stabiliser $B_n^-(F)$.

<!-- unit: kind=false-statement id=grp.linear.false-triangular-group-always-non-abelian check=attacked,script -->
**False: "$B_n(F)$ is non-abelian for every $n \ge 2$ and every field $F$."**

*Why it is tempting.* $GL_n(F)$ is non-abelian for every $n \ge 2$ and every field ([[grp.linear.gl-non-abelian]]), and $B_n(F)$ is a large part of it.

*Witness.* $B_2(\mathbb{F}_2) = \lbrace I, u \rbrace$ has order $2$, so it is abelian.

*It is the only exception.* Let $n \ge 2$. If $F$ has more than two elements, take $a \in F^\ast$ with $a \ne 1$; in the top left corner,

$$\mathrm{diag}(a, 1)\, E_{12}(1) = \begin{pmatrix} a & a \\ 0 & 1 \end{pmatrix} \ne \begin{pmatrix} a & 1 \\ 0 & 1 \end{pmatrix} = E_{12}(1)\, \mathrm{diag}(a, 1).$$

If $F = \mathbb{F}_2$ and $n \ge 3$, then $E_{12}(1)E_{23}(1) - E_{23}(1)E_{12}(1) = e_{12}e_{23} - e_{23}e_{12} = e_{13} \ne 0$.

*Where the argument fails.* The proof [[grp.linear.gl-non-abelian.proof-two-transvections]] uses $E_{21}(1)$, which is lower triangular and so not in $B_n(F)$. Inside $B_2(F)$ the only room for non-commutativity is the diagonal acting on the corner, by multiplication by $a/d$; over $\mathbb{F}_2$ that ratio is always $1$.

## Exercises

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.01 form=true-false marking=rule level=1 check=attacked -->
**Exercise 1.** Let $n \ge 1$ and let $\mathcal{D}_n$ be the set of real $n \times n$ diagonal matrices. True or false?

(a) $\mathcal{D}_n$ is a group under matrix addition.
(b) $\mathcal{D}_n$ is a group under matrix multiplication.
(c) The invertible members of $\mathcal{D}_n$ form a group under matrix multiplication, and this group is abelian.

For each part that is false, say which axiom fails. For each part that is true, show that reading off the diagonal, $\mathrm{diag}(d_1, \dots, d_n) \mapsto (d_1, \dots, d_n)$, is an isomorphism onto a group of $n$-tuples, and name that group with its operation.

<details>
<summary>Solution</summary>

**Answer.** (a) True: $(\mathcal{D}_n, +) \cong (\mathbb{R}^n, +)$. (b) False: inverses fail. (c) True: the group is $T_n(\mathbb{R}) \cong ((\mathbb{R}^\ast)^n, \cdot)$, with multiplication entry by entry.

(a) The sum of two diagonal matrices is diagonal, the entries being added place by place; the zero matrix is diagonal; the negative of a diagonal matrix is diagonal; and addition of matrices is associative. Reading off the diagonal, $\mathrm{diag}(d_1, \dots, d_n) \mapsto (d_1, \dots, d_n)$, is a bijection to $\mathbb{R}^n$ that turns addition into addition, so $(\mathcal{D}_n, +) \cong (\mathbb{R}^n, +)$.

(b) The product of two diagonal matrices is diagonal, $\mathrm{diag}(d_i)\,\mathrm{diag}(d'_i) = \mathrm{diag}(d_id'_i)$, and $I$ is diagonal, so closure, associativity and the identity hold. Inverses fail: the zero matrix, and more generally any diagonal matrix with a zero entry, has determinant $0$ and so no inverse. So $\mathcal{D}_n$ under multiplication is a commutative monoid but not a group.

(c) A diagonal matrix is invertible exactly when all its diagonal entries are non-zero, and then its inverse is $\mathrm{diag}(d_1^{-1}, \dots, d_n^{-1})$, again diagonal. So the invertible members are $T_n(\mathbb{R})$, a group by [[grp.linear.triangular-and-diagonal-groups]]. The product rule $\mathrm{diag}(d_i)\,\mathrm{diag}(d'_i) = \mathrm{diag}(d_id'_i)$ shows that $\mathrm{diag}(d_1, \dots, d_n) \mapsto (d_1, \dots, d_n)$ is an isomorphism $T_n(\mathbb{R}) \cong (\mathbb{R}^\ast)^n$, a direct product of abelian groups, so $T_n(\mathbb{R})$ is abelian.

The same set of matrices, minus the singular ones, changed from an additive group isomorphic to $\mathbb{R}^n$ to a multiplicative group isomorphic to $(\mathbb{R}^\ast)^n$.

**Techniques.** None from the registry. Each part checks the group axioms directly, and the isomorphisms are read off the entries.

**Where else.** Exercise 2 asks the first two questions for lower triangular matrices, and then compares their invertible members with $B_n(\mathbb{R})$. The group $T_n(F)$ reappears in [[grp.linear.unitriangular-normal-in-triangular]] as a complement of $U_n(F)$ in $B_n(F)$, mapped isomorphically onto the quotient $B_n(F)/U_n(F)$ by the quotient map, and as the complement of $U_n(F)$ in the Borel subgroup of [[grp.linear.bruhat]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.02 form=prove marking=judged level=2 check=attacked -->
**Exercise 2.** Let $n \ge 2$ and let $\mathcal{L}_n$ be the set of real $n \times n$ lower triangular matrices.

(a) Is $\mathcal{L}_n$ a group under addition?
(b) Is it a group under multiplication?
(c) Keep only the invertible members of $\mathcal{L}_n$. Show that they form a group $G$ under multiplication. Is $G$ equal to $B_n(\mathbb{R})$? Is it isomorphic to $B_n(\mathbb{R})$, by an isomorphism you can write down?

<details>
<summary>Solution</summary>

(a) Yes. Sums and negatives of lower triangular matrices are lower triangular and $0$ is lower triangular, so $\mathcal{L}_n$ is a subgroup of $(M_n(\mathbb{R}), +)$. Listing the $n(n+1)/2$ entries on or below the diagonal shows $(\mathcal{L}_n, +) \cong (\mathbb{R}^{n(n+1)/2}, +)$.

(b) No. $\mathcal{L}_n$ is closed under multiplication: a matrix is lower triangular exactly when its transpose is upper triangular, and $(AA')^T = A'^TA^T$ is a product of upper triangular matrices, hence upper triangular (multiply out: $(CC')_{ij} = \sum_k c_{ik}c'_{kj}$ and for $i > j$ every term has $k < i$ or $k > j$, so it vanishes). It contains $I$, and multiplication is associative. But the zero matrix lies in $\mathcal{L}_n$ and has no inverse.

(c) The invertible members are, by definition, $G = B_n^-(\mathbb{R})$, a subgroup of $GL_n(\mathbb{R})$ by [[grp.linear.triangular-and-diagonal-groups]]. It is not equal to $B_n(\mathbb{R})$: for $n \ge 2$, $E_{21}(1)$ lies in $G$ and not in $B_n(\mathbb{R})$. Their intersection is $T_n(\mathbb{R})$.

It is isomorphic to $B_n(\mathbb{R})$, and in fact conjugate to it inside $GL_n(\mathbb{R})$. Let $w_0$ be the permutation matrix with $w_0 e_j = e_{n+1-j}$; it satisfies $w_0^2 = I$. The $(i, j)$ entry of $w_0 A w_0^{-1}$ is $a_{n+1-i,\,n+1-j}$, because $w_0 A w_0^{-1} e_j = w_0 A e_{n+1-j}$ is column $n + 1 - j$ of $A$ read from the bottom up. If $A$ is lower triangular then $a_{n+1-i,\,n+1-j} = 0$ whenever $n + 1 - i < n + 1 - j$, that is whenever $i > j$; so $w_0 A w_0^{-1}$ is upper triangular. Hence $\varphi(A) = w_0 A w_0^{-1}$ maps $G$ into $B_n(\mathbb{R})$, and the same argument with the roles of upper and lower exchanged shows it maps $B_n(\mathbb{R})$ into $G$. Conjugation by $w_0$ is a homomorphism, $\varphi(AA') = w_0 A w_0^{-1} w_0 A' w_0^{-1} = \varphi(A)\varphi(A')$, and it is its own inverse. So $\varphi : G \to B_n(\mathbb{R})$ is an isomorphism, and $w_0 B_n^-(\mathbb{R}) w_0^{-1} = B_n(\mathbb{R})$.

So every statement proved in this lesson for $B_n$ and $U_n$ holds for the lower triangular versions, carried across by $\varphi$: for instance the lower unitriangular matrices form a normal subgroup of $B_n^-(\mathbb{R})$ with quotient $(\mathbb{R}^\ast)^n$. A second isomorphism is $A \mapsto (A^T)^{-1}$ (Exercise 14); it is not conjugation by an element of $GL_n(\mathbb{R})$, since it inverts determinants and conjugation keeps them. $\blacksquare$

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The same conjugation by $w_0$ is the witness of [[grp.linear.false-triangular-normal-in-gl]]. Exercise 8 reaches the conjugacy of $B_n$ and $B_n^-$ again by reading each as the stabiliser of a flag. In [[grp.linear.bruhat]], $w_0$ is the longest element of the copy of $S_n$ inside $GL_n(F)$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Work over $\mathbb{F}_3 = \lbrace 0, 1, 2 \rbrace$.

(a) Find the orders of $B_2(\mathbb{F}_3)$, $U_2(\mathbb{F}_3)$ and $T_2(\mathbb{F}_3)$.
(b) Let $g = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$. Compute $g\,E_{12}(1)\,g^{-1}$.
(c) Find the conjugacy class of $E_{12}(1)$ in the group $B_2(\mathbb{F}_3)$, and the order of the centraliser of $E_{12}(1)$ in $B_2(\mathbb{F}_3)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $12$, $3$, $4$. (b) $E_{12}(2) = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$. (c) The class is $\lbrace E_{12}(1), E_{12}(2) \rbrace$; the centraliser has order $6$.

(a) A matrix in $B_2(\mathbb{F}_3)$ has rows $(a, b)$ and $(0, d)$ with $a, d \in \lbrace 1, 2 \rbrace$ and $b \in \lbrace 0, 1, 2 \rbrace$: $2 \cdot 3 \cdot 2 = 12$ matrices. In $U_2(\mathbb{F}_3)$, $a = d = 1$: $3$ matrices. In $T_2(\mathbb{F}_3)$, $b = 0$: $4$ matrices. As [[grp.linear.unitriangular-normal-in-triangular]] requires, $12 = 3 \cdot 4$.

(b) By the formula of [[grp.linear.unitriangular-normal-in-triangular]] with $a = 1$, $d = 2$, $x = 1$, the conjugate is $E_{12}(a x / d) = E_{12}(1/2)$, and $1/2 = 2$ in $\mathbb{F}_3$ because $2 \cdot 2 = 4 = 1$. Directly: $g^2 = \begin{pmatrix} 1 & 1 + 2 \\ 0 & 4 \end{pmatrix} = I$, so $g^{-1} = g$, and

$$g E_{12}(1) g = \begin{pmatrix} 1 & 2 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} = \begin{pmatrix} 1 & 1 + 4 \\ 0 & 4 \end{pmatrix} = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}.$$

(c) By the formula, the conjugate of $E_{12}(1)$ by the matrix with rows $(a, b), (0, d)$ is $E_{12}(a/d)$, and $a/d$ runs over $\mathbb{F}_3^\ast = \lbrace 1, 2 \rbrace$. So the class has $2$ elements. The centraliser is the set of $g$ with $a/d = 1$, that is $a = d$: $2 \cdot 3 = 6$ matrices. As a check, $12 / 2 = 6$ by [[grp.actions.orbit-stabiliser]] applied to the action of $B_2(\mathbb{F}_3)$ on itself by conjugation.

**Techniques.** None from the registry. The answers come from counting entries and applying the conjugation formula of the theorem.

**Where else.** The orders of $B_n(\mathbb{F}_q)$, $U_n(\mathbb{F}_q)$ and $T_n(\mathbb{F}_q)$ in general are `grp.linear.order-of-triangular-groups-and-flags`. The classes of the $E_{12}(c)$ in $SL_2(F)$, which are counted by $F^\ast$ modulo squares, are `grp.linear.conjugacy-of-transvections`.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.04 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 4.** Supply the missing matrix in this computation, where $a, d \in F^\ast$ and $b, x \in F$, and say how it is obtained.

> Let $g = \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ and $u = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. Then $g^{-1} = \begin{pmatrix} 1/a & -b/(ad) \\ 0 & 1/d \end{pmatrix}$, and $gu = \underline{\qquad\qquad}$, so $gug^{-1} = \begin{pmatrix} 1 & ax/d \\ 0 & 1 \end{pmatrix}$.

<details>
<summary>Solution</summary>

**Answer.** $gu = \begin{pmatrix} a & ax + b \\ 0 & d \end{pmatrix}$.

Row $1$ of $g$ times the columns of $u$ gives $a \cdot 1 + b \cdot 0 = a$ and $a \cdot x + b \cdot 1 = ax + b$; row $2$ gives $0$ and $0 \cdot x + d \cdot 1 = d$. The final step then multiplies by $g^{-1}$: the corner entry is $a \cdot (-b/(ad)) + (ax + b)(1/d) = -b/d + ax/d + b/d = ax/d$, and the diagonal entries are $a \cdot (1/a) = 1$ and $d \cdot (1/d) = 1$.

**Techniques.** None from the registry. The missing step is one matrix product.

**Where else.** The formula is statement 3 of [[grp.linear.unitriangular-normal-in-triangular]] and is used in Exercises 3 and 5. The same computation with $g$ an affine map $z \mapsto az + b$ of the line gives the conjugation formula of `grp.linear.affine-group-structure`.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.05 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 5.** Let $n \ge 1$. True or false? Give a proof or a witness.

(a) The real $n \times n$ matrices with determinant $1$ or $-1$ form a normal subgroup of $GL_n(\mathbb{R})$.
(b) The real $n \times n$ matrices with positive determinant form a normal subgroup of $GL_n(\mathbb{R})$ of index $2$.
(c) $SL_2(\mathbb{Z})$, the integer matrices of determinant $1$, is a normal subgroup of $SL_2(\mathbb{R})$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) The map $A \mapsto |\det A|$ from $GL_n(\mathbb{R})$ to the group of positive reals under multiplication is a homomorphism, since $|\det(AB)| = |\det A|\,|\det B|$. Its kernel is the set of matrices with $|\det A| = 1$, that is $\det A = \pm 1$. A kernel is a normal subgroup ([[grp.homs.kernel-normal]]).

(b) The map sending $A$ to the sign of $\det A$, in the group $\lbrace 1, -1 \rbrace$, is a homomorphism because the sign of a product of non-zero reals is the product of the signs. It is surjective, since $\mathrm{diag}(-1, 1, \dots, 1)$ has determinant $-1$, and its kernel is the set of matrices with positive determinant. So that set is a normal subgroup, and by the first isomorphism theorem its index is $2$.

(c) Let $h = \mathrm{diag}(1/2, 2) \in SL_2(\mathbb{R})$. By the conjugation formula of [[grp.linear.unitriangular-normal-in-triangular]] with $a = 1/2$, $d = 2$, $x = 1$,

$$h\, E_{12}(1)\, h^{-1} = E_{12}\!\left(\tfrac{1/2}{2}\right) = \begin{pmatrix} 1 & 1/4 \\ 0 & 1 \end{pmatrix},$$

which is not an integer matrix. So a conjugate of an element of $SL_2(\mathbb{Z})$ by an element of $SL_2(\mathbb{R})$ leaves $SL_2(\mathbb{Z})$.

**Techniques.** [[tech.show-normal-as-a-kernel]].

**Where else.** The same move proves [[grp.linear.sl-normal-in-gl]] and, with the sign of a permutation in place of the determinant, that $A_n$ is normal in $S_n$ ([[grp.permutations.alternating-group]]). Part (c), like [[grp.linear.false-triangular-normal-in-gl]], refutes normality with a single conjugate that leaves the subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) Let $\Delta = \mathrm{diag}(d_1, \dots, d_n) \in GL_n(F)$ with $d_1, \dots, d_n$ pairwise distinct. Find the centraliser $C_{GL_n(F)}(\Delta)$.
(b) Find the centraliser of $\Delta = \mathrm{diag}(1, 1, 2)$ in $GL_3(\mathbb{R})$.

<details>
<summary>Solution</summary>

**Answer.** (a) $T_n(F)$. (b) The invertible matrices whose only non-zero entries lie in the top left $2 \times 2$ block and in position $(3,3)$; as a group it is isomorphic to $GL_2(\mathbb{R}) \times \mathbb{R}^\ast$.

Let $A = (a_{ij})$. Multiplying by a diagonal matrix on the right scales columns, and on the left scales rows: $(A\Delta)_{ij} = a_{ij}d_j$ and $(\Delta A)_{ij} = d_ia_{ij}$. So $A\Delta = \Delta A$ exactly when

$$a_{ij}(d_j - d_i) = 0 \quad \text{for all } i, j .$$

(a) If the $d_i$ are distinct, then $d_j - d_i \ne 0$ for $i \ne j$, so $a_{ij} = 0$ for $i \ne j$: $A$ is diagonal. Conversely diagonal matrices commute with each other. So the centraliser is the set of invertible diagonal matrices, $T_n(F)$.

(b) Here $d_1 = d_2 = 1$ and $d_3 = 2$. The condition forces $a_{ij} = 0$ exactly when one of $i, j$ is $3$ and the other is not: $a_{13} = a_{23} = a_{31} = a_{32} = 0$. The other entries are free, subject to invertibility. Such a matrix has determinant $\det(A') \cdot a_{33}$, with $A'$ the top left block, so it is invertible exactly when $A' \in GL_2(\mathbb{R})$ and $a_{33} \ne 0$; multiplying two of them multiplies the blocks separately. So the centraliser is isomorphic to $GL_2(\mathbb{R}) \times GL_1(\mathbb{R}) = GL_2(\mathbb{R}) \times \mathbb{R}^\ast$. Over $\mathbb{F}_3$ the same matrix has a centraliser of order $|GL_2(\mathbb{F}_3)| \cdot 2 = 96$.

**Techniques.** None from the registry. The centraliser is computed entry by entry from the definition.

**Where else.** The same computation with $E_{ij}(1)$ in place of $\Delta$ is the first proof of [[grp.linear.centre-of-gl]]: a matrix commuting with every elementary transvection is scalar. In the language of linear algebra, (a) says that a matrix commuting with a diagonal matrix with distinct eigenvalues preserves each of its eigenlines, and (b) that it preserves each eigenspace.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.07 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $Z = \lbrace cI : c \in F^\ast \rbrace$, the group of non-zero scalar matrices. True or false: for every field $F$ and every $n \ge 1$, $GL_n(F)$ is the internal direct product of $SL_n(F)$ and $Z$.

<details>
<summary>Solution</summary>

**Answer.** False.

Both subgroups are normal: $SL_n(F)$ by [[grp.linear.sl-normal-in-gl]], and $Z$ because a scalar matrix commutes with every matrix, so $g(cI)g^{-1} = cI$. So by the criterion for an internal direct product ([[grp.products.internal-direct-product]]) the statement holds exactly when $SL_n(F) \cap Z = \lbrace I \rbrace$ and $SL_n(F) \cdot Z = GL_n(F)$. Both conditions can fail.

*Witness: $F = \mathbb{F}_3$, $n = 2$.* The scalar matrix $-I = 2I$ has determinant $(-1)^2 = 1$, so it lies in $SL_2(\mathbb{F}_3) \cap Z$, which is therefore not trivial. The product also falls short: for $S \in SL_2(F)$ and $c \in F^\ast$, $\det(S \cdot cI) = c^2$, a square, while $\mathrm{diag}(2, 1)$ has determinant $2$, which is not a square in $\mathbb{F}_3$ (the squares of $1$ and $2$ are both $1$). So $\mathrm{diag}(2, 1) \notin SL_2(\mathbb{F}_3)\, Z$. Over $\mathbb{R}$ with $n = 2$ the same two failures occur: $-I \in SL_2(\mathbb{R})$, and $\mathrm{diag}(-1, 1)$ has negative determinant, not a square.

*It is true in some cases.* For $n = 1$, $SL_1(F) = \lbrace 1 \rbrace$ and $Z = GL_1(F)$. For $F = \mathbb{R}$ and $n = 3$: $\det(cI) = c^3$, which is $1$ only for $c = 1$, so the intersection is trivial; and for $A \in GL_3(\mathbb{R})$ let $c$ be the real cube root of $\det A$; then $c^{-1}A$ has determinant $c^{-3}\det A = 1$ and $A = (c^{-1}A)(cI)$.

So the answer depends on whether every element of $F^\ast$ is an $n$-th power and whether $1$ is the only $n$-th root of $1$ in $F$. Contrast [[grp.linear.sl-normal-in-gl]], where the complement $\lbrace \mathrm{diag}(d, 1, \dots, 1) \rbrace$ always works but is not normal.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The exact condition, phrased with the centre of $SL_n(F)$, is part of [[grp.linear.centre-of-gl]] and [[grp.linear.projective-groups]], where the quotient $GL_n(F)/(SL_n(F) Z)$ is identified with $F^\ast$ modulo $n$-th powers. The same test, both normal, trivial intersection, product the whole group, is applied in [[grp.products.internal-direct-product]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** A *complete flag* in $F^n$ is a chain $W_1 \subset W_2 \subset \cdots \subset W_{n-1}$ of subspaces with $\dim W_k = k$. The group $GL_n(F)$ acts on complete flags by $g \cdot (W_k)_k = (gW_k)_k$.

(a) Show that the stabiliser of the standard flag $V_1 \subset \cdots \subset V_{n-1}$, where $V_k = \langle e_1, \dots, e_k \rangle$, is $B_n(F)$.
(b) Find the stabiliser of the opposite flag $\langle e_n \rangle \subset \langle e_n, e_{n-1} \rangle \subset \cdots$, and deduce from (a) that it is a conjugate of $B_n(F)$.

<details>
<summary>Solution</summary>

First, the rule is an action. An invertible $g$ is injective, so $\dim gW_k = \dim W_k = k$, and $W_k \subset W_{k+1}$ gives $gW_k \subset gW_{k+1}$: the image of a complete flag is a complete flag. Also $I \cdot (W_k) = (W_k)$ and $(gh) \cdot (W_k) = g \cdot (h \cdot (W_k))$ since $(gh)W_k = g(hW_k)$.

(a) $g$ stabilises the standard flag exactly when $gV_k = V_k$ for $k = 1, \dots, n-1$. Since $g$ is injective, $gV_k \subseteq V_k$ already gives $gV_k = V_k$ by dimension; and $gV_n \subseteq V_n = F^n$ always holds. So $g$ is in the stabiliser exactly when $gV_k \subseteq V_k$ for every $k$, which by the flag description of [[grp.linear.triangular-and-diagonal-groups]] says that $g$ is upper triangular. So the stabiliser is $B_n(F)$.

(b) Let $V'_k = \langle e_n, \dots, e_{n+1-k} \rangle$. The same argument shows that $g$ stabilises the opposite flag exactly when $ge_j \in \langle e_j, \dots, e_n \rangle$ for every $j$, that is, when column $j$ of $g$ has zeros above row $j$: $g$ is lower triangular. So the stabiliser is $B_n^-(F)$.

Let $w_0$ be the permutation matrix with $w_0 e_j = e_{n+1-j}$. Then $w_0 V_k = \langle e_n, \dots, e_{n+1-k} \rangle = V'_k$, so $w_0$ carries the standard flag to the opposite one. Stabilisers of points in one orbit are conjugate, $G_{g \cdot x} = g G_x g^{-1}$ ([[grp.actions.stabilisers-conjugate]]), so

$$B_n^-(F) = w_0\, B_n(F)\, w_0^{-1}. \qquad \blacksquare$$

**Techniques.** [[tech.stabilise-a-flag]], [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The action on complete flags is transitive, which together with (a) counts the complete flags of $\mathbb{F}_q^n$ in `grp.linear.order-of-triangular-groups-and-flags`; its orbits under $B_n(F)$ give [[grp.linear.bruhat]]. A Sylow $p$-subgroup of $GL_n(\mathbb{F}_p)$ is the group of matrices that act as the identity on the successive quotients of a complete flag ([[grp.sylow.sylow-of-gl]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.09 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 9.** (a) Find an injective homomorphism from $GL_n(F)$ to $GL_{n+1}(F)$.
(b) Find an injective homomorphism from $GL_n(F)$ to $SL_{n+1}(F)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $A \mapsto \begin{pmatrix} A & 0 \\ 0 & 1 \end{pmatrix}$. (b) $A \mapsto \begin{pmatrix} A & 0 \\ 0 & (\det A)^{-1} \end{pmatrix}$.

**Marking.** Many maps are correct, and the rule checks properties, not agreement with the answer above: a proposed map earns the mark if it lands in the stated group, is a homomorphism and has trivial kernel. Other correct answers include $A \mapsto A \oplus c(A)$ in (a) for any homomorphism $c : GL_n(F) \to F^\ast$ (in the notation below), the map $A \mapsto \begin{pmatrix} (\det A)^{-1} & 0 \\ 0 & A \end{pmatrix}$ in (b), and any conjugate of a correct map by a fixed element of the target group.

Write $A \oplus c$ for the $(n+1) \times (n+1)$ matrix with $A$ in the top left block, $c$ in the bottom right corner and $0$ elsewhere. Block multiplication gives $(A \oplus c)(A' \oplus c') = AA' \oplus cc'$, and $\det(A \oplus c) = c \det A$ (expand along the last row).

(a) $\iota(A) = A \oplus 1$ has determinant $\det A \ne 0$, so it lies in $GL_{n+1}(F)$; $\iota(AA') = AA' \oplus 1 = \iota(A)\iota(A')$; and $\iota(A) = I$ only for $A = I$, since $A$ is the top left block. So $\iota$ is an injective homomorphism.

(b) $\kappa(A) = A \oplus (\det A)^{-1}$ has determinant $\det A \cdot (\det A)^{-1} = 1$, so it lies in $SL_{n+1}(F)$. It is a homomorphism because $\kappa(A)\kappa(A') = AA' \oplus (\det A)^{-1}(\det A')^{-1} = AA' \oplus (\det AA')^{-1} = \kappa(AA')$, using the multiplicativity of the determinant and that $F^\ast$ is commutative. It is injective for the same reason as $\iota$.

So $GL_n(F)$ is isomorphic to a subgroup of $SL_{n+1}(F)$: a statement about $SL_{n+1}(F)$ alone (that it contains a non-abelian subgroup, an element of some order) can be tested on $GL_n(F)$.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** [[grp.linear.false-diagonal-normal-in-triangular]], [[grp.linear.false-triangular-group-always-non-abelian]] and the proof of statement 3 in [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]] place a $2 \times 2$ matrix in the top left corner of an $n \times n$ matrix, with $1$ elsewhere on the diagonal and $0$ off it; that is the map of (a), applied $n - 2$ times. The affine group `grp.linear.affine-group` sits in $GL_{n+1}(F)$ in a similar way, as the matrices with an invertible $A$ in the top left $n \times n$ block, a column $b \in F^n$ in the last column above the bottom right entry, and last row $(0, \dots, 0, 1)$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** For $w \in S_n$ let $P_w$ be the $n \times n$ matrix with $P_w e_j = e_{w(j)}$ for each $j$.

(a) Show that $w \mapsto P_w$ is an injective homomorphism $S_n \to GL_n(F)$.
(b) Deduce that for every field $F$, every finite group of order $m$ is isomorphic to a subgroup of $GL_m(F)$.
(c) For which $w$ does $P_w$ lie in $SL_n(F)$?

<details>
<summary>Solution</summary>

(a) $P_w$ sends the basis $e_1, \dots, e_n$ to the basis $e_{w(1)}, \dots, e_{w(n)}$, so it is invertible. For $w, v \in S_n$ and each $j$, $P_wP_v e_j = P_w e_{v(j)} = e_{w(v(j))} = P_{wv} e_j$, with $wv$ meaning "first $v$, then $w$" as for permutations. Two matrices that agree on a basis are equal, so $P_wP_v = P_{wv}$. If $P_w = I$ then $e_{w(j)} = e_j$ for all $j$, so $w$ is the identity. So $w \mapsto P_w$ is an injective homomorphism.

(b) By Cayley's theorem ([[grp.permutations.cayley]]) a group $G$ of order $m$ is isomorphic to a subgroup of $S_m$. Composing with the injective homomorphism of (a) for $n = m$ gives an injective homomorphism $G \to GL_m(F)$, whose image is a subgroup isomorphic to $G$.

(c) **Answer.** If $F$ has characteristic $2$, every $w$; otherwise exactly the even permutations.

For a transposition $\tau$, $P_\tau$ is $I$ with two columns exchanged, so $\det P_\tau = -1$ (exchanging two columns changes the sign of a determinant). The maps $w \mapsto \det P_w$ and $w \mapsto \mathrm{sign}(w)$, read in $F^\ast$, are both homomorphisms $S_n \to F^\ast$, by (a) with the multiplicativity of $\det$ and by [[grp.permutations.sign]]. They agree on transpositions, and the transpositions generate $S_n$ ([[grp.permutations.generators-of-sn]]), so they agree everywhere: $\det P_w = \mathrm{sign}(w)$. If $F$ has characteristic $2$, then $-1 = 1$ and every $P_w$ has determinant $1$. Otherwise $-1 \ne 1$, and $P_w \in SL_n(F)$ exactly when $w$ is even.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** For $n \ge 3$, (a) gives a second proof that $GL_n(F)$ is not abelian, since $S_n$ is not. The permutation matrices form the group $W$ in the Bruhat decomposition [[grp.linear.bruhat]]. Part (c) is the connection between the sign and the determinant recorded under Connections; with (a) it shows that $A_n$ is the preimage of $SL_n(F)$ when the characteristic is not $2$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find a subgroup of $GL_2(\mathbb{R})$ and an isomorphism to it from the multiplicative group $\mathbb{C}^\ast$ of non-zero complex numbers, and say which elements of the subgroup lie in $SL_2(\mathbb{R})$.

<details>
<summary>Solution</summary>

**Answer.** $K = \left\lbrace \begin{pmatrix} x & -y \\ y & x \end{pmatrix} : (x, y) \ne (0, 0) \right\rbrace$, with $x + yi \mapsto \begin{pmatrix} x & -y \\ y & x \end{pmatrix}$ an isomorphism from $\mathbb{C}^\ast$. Its elements in $SL_2(\mathbb{R})$ are those with $x^2 + y^2 = 1$, the rotations of the plane about $0$.

**Marking.** Many subgroups are correct (any conjugate $gKg^{-1}$, for a start), and the rule checks properties, not agreement with $K$: a proposed subgroup earns the mark if the map given with it is an isomorphism from $\mathbb{C}^\ast$ onto it, and if its elements of determinant $1$ are correctly identified for that subgroup.

Multiplication by $z = x + yi$ is a real linear map of $\mathbb{C} = \mathbb{R}^2$; in the basis $1, i$ it sends $1 \mapsto x + yi$ and $i \mapsto -y + xi$, so its matrix is $\mu(z) = \begin{pmatrix} x & -y \\ y & x \end{pmatrix}$. Multiplying the matrices,

$$\mu(z)\,\mu(z') = \begin{pmatrix} xx' - yy' & -(xy' + yx') \\ xy' + yx' & xx' - yy' \end{pmatrix} = \mu(zz'),$$

since $zz' = (xx' - yy') + (xy' + yx')i$. The determinant of $\mu(z)$ is $x^2 + y^2 = |z|^2$, which is non-zero for $z \ne 0$, so $\mu$ maps $\mathbb{C}^\ast$ into $GL_2(\mathbb{R})$. It is a homomorphism by the display and is injective because $z$ can be read off the first column. So $K = \mu(\mathbb{C}^\ast)$ is a subgroup isomorphic to $\mathbb{C}^\ast$, and in particular an abelian subgroup of the non-abelian group $GL_2(\mathbb{R})$.

$\mu(z) \in SL_2(\mathbb{R})$ exactly when $|z| = 1$, that is $z = \cos\theta + i \sin\theta$ for some $\theta$, and then $\mu(z)$ is the rotation through $\theta$. So $K \cap SL_2(\mathbb{R})$ is a copy of the circle group ([[grp.zoo.circle]]).

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** The rotations found here are the group $SO_2$ of `grp.linear.o2-rotations-and-reflections`. The same construction with the quaternions in place of $\mathbb{C}$ realises the unit quaternions as matrices in `grp.linear.unit-quaternions-are-su2`. Over $\mathbb{F}_p$ with $p \equiv 3 \pmod 4$ the same matrices give a copy of $\mathbb{F}_{p^2}^\ast$ inside $GL_2(\mathbb{F}_p)$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.12 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 12.** The following argument claims that $U_n(F)$ is a normal subgroup of $GL_n(F)$ for every $n \ge 2$. Exactly one numbered step is wrong: it is false, and does not follow from the steps before it. Which, and why?

> Let $n \ge 2$, $g \in GL_n(F)$ and $u \in U_n(F)$, and put $v = gug^{-1}$.
> (1) The matrix $u - I$ is upper triangular with zeros on the diagonal, so $(u - I)^n = 0$.
> (2) $v - I = g(u - I)g^{-1}$, so $(v - I)^n = g(u - I)^n g^{-1} = 0$.
> (3) A matrix $N$ with $N^n = 0$ is upper triangular with zeros on the diagonal.
> (4) So $v - I$ is upper triangular with zeros on the diagonal, that is, $v \in U_n(F)$.
> Hence $gU_n(F)g^{-1} \subseteq U_n(F)$ for every $g$, and $U_n(F)$ is normal in $GL_n(F)$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

A matrix with a power equal to $0$ (a nilpotent matrix) need not be upper triangular. For $n \ge 2$, $N = e_{21}$ has $N^2 = e_{21}e_{21} = 0$, so $N^n = 0$, and its entry in row $2$, column $1$ is $1$, so it is not upper triangular. For $n = 2$ it is $\begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$. What is true is that a nilpotent matrix is conjugate to an upper triangular one with zeros on the diagonal (linear algebra), which is a statement about the conjugacy class of $N$ and not about $N$.

Steps (1) and (2) are correct, and step (4) follows from (2) and (3); it is false only because (3) is. For (1): $u - I$ carries $V_j$ into $V_{j-1}$ for each $j$, so $(u - I)^n$ carries $F^n = V_n$ into $V_0 = 0$. For (2): $g(u - I)g^{-1}$ multiplied by itself $n$ times telescopes, the inner factors $g^{-1}g$ cancelling.

The claim is false for every $n \ge 2$: let $s$ be the permutation matrix that exchanges $e_1$ and $e_2$ and fixes the other $e_j$. Then $s = s^{-1}$ and $s\, e_{12}\, s^{-1} = e_{21}$, so $s E_{12}(1) s^{-1} = E_{21}(1)$, which is not upper triangular and so not in $U_n(F)$. For $n = 2$, $s$ is the matrix $w_0$ of [[grp.linear.false-triangular-normal-in-gl]]. The argument does prove something true: every conjugate of a unitriangular matrix is unipotent, that is, $v - I$ is nilpotent.

**Techniques.** None from the registry. Each step is tested against what it claims, and a witness refutes the false one.

**Where else.** Step (2) is the true and useful fact that conjugation preserves nilpotency, so the unipotent matrices form a union of conjugacy classes. For $n \ge 2$ they do not form a subgroup: $E_{12}(1)$ and $E_{21}(1)$ are unipotent, but their product $I + e_{12} + e_{21} + e_{11}$ has trace $n + 1$, while a unipotent matrix has trace $n$, since a nilpotent matrix has trace $0$ (linear algebra: its only eigenvalue is $0$). That $U_n(F)$ is normal in $B_n(F)$, but not in $GL_n(F)$, is [[grp.linear.unitriangular-normal-in-triangular]]; that $B_n(F)$ is exactly its normaliser is Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.13 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 13.** Let $n \ge 1$. The lines below, put in the right order, prove that $B_n(F)/U_n(F) \cong (F^\ast)^n$. The map $\delta$ is not given in advance: it is defined by one of the lines, and that line must come before every line that names $\delta$. One line does not belong. Give the order and name the line that does not belong.

- **A.** To see that $\delta$ is a homomorphism, let $b, c \in B_n(F)$; for each $i$, $(bc)_{ii} = \sum_k b_{ik}c_{ki}$.
- **B.** In that sum, $b_{ik} = 0$ when $k < i$ and $c_{ki} = 0$ when $k > i$, because $b$ and $c$ are upper triangular; so $(bc)_{ii} = b_{ii}c_{ii}$.
- **C.** Each diagonal entry of an element $b$ of $B_n(F)$ is non-zero, since $\det b = b_{11} \cdots b_{nn} \ne 0$; so $\delta(b) = (b_{11}, \dots, b_{nn})$ defines a map $\delta : B_n(F) \to (F^\ast)^n$.
- **D.** By the computation of $(bc)_{ii}$, $\delta(bc) = \delta(b)\delta(c)$: $\delta$ is a homomorphism.
- **E.** The homomorphism $\delta$ sends $\mathrm{diag}(t_1, \dots, t_n)$ to $(t_1, \dots, t_n)$, so it is surjective; and it sends $b$ to $(1, \dots, 1)$ exactly when every $b_{ii}$ is $1$, so its kernel is $U_n(F)$.
- **F.** By the first isomorphism theorem, $B_n(F)/U_n(F) \cong (F^\ast)^n$.
- **G.** Since diagonal matrices commute with one another, $T_n(F)$ is normal in $B_n(F)$.

<details>
<summary>Solution</summary>

**Answer.** C, A, B, D, E, F. Line G does not belong.

C defines $\delta$, and A, D and E name it, so C comes before all three. B continues "that sum" of A, so it comes after A. D cites "the computation of $(bc)_{ii}$", which ends in B, so it comes after B. E speaks of "the homomorphism $\delta$", which D establishes, so it follows D, and F needs both surjectivity and the kernel from E. These constraints, C before A, A before B, B before D, D before E, E before F, leave exactly one order. Line G does not belong because no other line uses it. It is also false whenever $n \ge 2$ and $F$ has more than two elements ([[grp.linear.false-diagonal-normal-in-triangular]]): commuting with one another says nothing about commuting with the rest of $B_n(F)$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** The same chain with the determinant in place of $\delta$ proves [[grp.linear.sl-normal-in-gl]]; with the linear part of an affine map, it proves `grp.linear.affine-group-structure`. In general it is [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $\theta(A) = (A^T)^{-1}$ for $A \in GL_n(F)$.

(a) Show that $\theta$ is an automorphism of $GL_n(F)$ with $\theta \circ \theta$ the identity, that $\theta(SL_n(F)) = SL_n(F)$ and that $\theta(B_n(F)) = B_n^-(F)$.
(b) Show that if $F$ has more than three elements, $\theta$ is not an inner automorphism of $GL_n(F)$.
(c) Let $n = 2$ and $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. Show that $\theta(A) = JAJ^{-1}$ for every $A \in SL_2(F)$.

<details>
<summary>Solution</summary>

(a) $A^T$ is invertible with inverse $(A^{-1})^T$, because $A^T(A^{-1})^T = (A^{-1}A)^T = I^T = I$ and likewise in the other order. So $\theta(A) = (A^{-1})^T \in GL_n(F)$. Transposition and inversion each reverse products, so together they keep the order:

$$\theta(AB) = ((AB)^T)^{-1} = (B^TA^T)^{-1} = (A^T)^{-1}(B^T)^{-1} = \theta(A)\theta(B).$$

$\theta(\theta(A)) = (((A^T)^{-1})^T)^{-1} = ((A^{-1})^{TT})^{-1} = (A^{-1})^{-1} = A$, so $\theta$ is its own inverse and in particular a bijection. Hence $\theta$ is an automorphism. Since $\det A^T = \det A$, $\det \theta(A) = (\det A)^{-1}$, which is $1$ exactly when $\det A = 1$; so $\theta$ maps $SL_n(F)$ into itself, and, being its own inverse, onto itself. If $A$ is upper triangular, so is $A^{-1}$ ([[grp.linear.triangular-and-diagonal-groups]]), and its transpose is lower triangular; so $\theta(B_n(F)) \subseteq B_n^-(F)$, and the same argument with upper and lower exchanged, together with $\theta \circ \theta = \mathrm{id}$, gives equality.

(b) An inner automorphism $A \mapsto XAX^{-1}$ preserves the determinant, since $\det(XAX^{-1}) = \det A$ ([[grp.linear.sl-normal-in-gl]]). The equation $d^2 = 1$ has at most two solutions in the field $F$, namely $\pm 1$. If $F$ has more than three elements then $F^\ast$ has more than two, so there is $d \in F^\ast$ with $d^2 \ne 1$, that is $d^{-1} \ne d$. For $A = \mathrm{diag}(d, 1, \dots, 1)$, $\det \theta(A) = d^{-1} \ne d = \det A$. So $\theta$ changes the determinant of $A$ and is not inner ([[grp.homs.inner-automorphisms]]).

The hypothesis is needed for this argument. The conclusion holds in some of the cases the hypothesis leaves out and fails in others. An inner automorphism also keeps the trace, since $\mathrm{tr}(XAX^{-1}) = \mathrm{tr}\, A$ (linear algebra), while $\mathrm{tr}\, \theta(A) = \mathrm{tr}\, (A^{-1})^T = \mathrm{tr}\, A^{-1}$. Over $\mathbb{F}_3$ with $n = 2$, every determinant is $\pm 1$ and $d^{-1} = d$, so the determinant cannot separate $\theta$ from an inner automorphism; but $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ has inverse $\begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix}$ (multiply out modulo $3$), and $\mathrm{tr}\, A = 1 \ne 2 = \mathrm{tr}\, A^{-1}$, so $\theta$ is not inner on $GL_2(\mathbb{F}_3)$. Over $\mathbb{F}_2$ with $n = 3$, every determinant is $1$; the matrix $A$ with rows $(0, 0, 1)$, $(1, 0, 1)$, $(0, 1, 0)$ sends $e_1 \mapsto e_2$, $e_2 \mapsto e_3$, $e_3 \mapsto e_1 + e_2$, so $A^{-1}$ sends $e_2 \mapsto e_1$, $e_3 \mapsto e_2$, $e_1 \mapsto e_1 + e_3$, and has rows $(1, 1, 0)$, $(0, 0, 1)$, $(1, 0, 0)$. Then $\mathrm{tr}\, A = 0 \ne 1 = \mathrm{tr}\, A^{-1}$, so $\theta$ is not inner on $GL_3(\mathbb{F}_2)$ either. But on $GL_1(\mathbb{F}_2)$ and $GL_1(\mathbb{F}_3)$ every element $a$ has $a^2 = 1$, so $\theta(a) = a^{-1} = a$ and $\theta$ is the identity, which is inner; and on $GL_2(\mathbb{F}_2) = SL_2(\mathbb{F}_2)$, $\theta$ is conjugation by $J$, by (c). In those three cases $\theta$ is inner.

(c) Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $ad - bc = 1$. Then $A^{-1} = \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$, so $\theta(A) = (A^{-1})^T = \begin{pmatrix} d & -c \\ -b & a \end{pmatrix}$. On the other side $J^{-1} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and

$$JAJ^{-1} = \begin{pmatrix} c & d \\ -a & -b \end{pmatrix} \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} d & -c \\ -b & a \end{pmatrix} = \theta(A). \qquad \blacksquare$$

So on $SL_2(F)$ the automorphism $\theta$ is inner, by the element $J$, which itself lies in $SL_2(F)$: there the determinant obstruction of (b) disappears.

**Techniques.** None from the registry. Part (b) separates two automorphisms by a quantity that every inner automorphism preserves; the registry records that move for groups ([[tech.distinguish-by-an-invariant]]) but not for automorphisms, so it is not tagged.

**Where else.** That inner automorphisms form a normal subgroup of the automorphism group is [[grp.homs.inner-automorphisms]]. The map $\theta$ exchanges the stabiliser of a line with the stabiliser of a hyperplane, which is why it appears in the study of the action on points in `grp.linear.stabiliser-of-a-point`. For $n = 2$, where lines and hyperplanes coincide, the computation of $JAJ^{-1}$ in (c) did not use $\det A = 1$, and with $A^{-1} = (\det A)^{-1} \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$ it gives $\theta(A) = (\det A)^{-1} JAJ^{-1}$ on all of $GL_2(F)$. So $\theta(H) = JHJ^{-1}$ for every subgroup $H$ that contains the scalar matrices, such as the stabiliser of a line $\langle v \rangle$, which $\theta$ therefore carries to the stabiliser of $\langle Jv \rangle$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $p$ be a prime.

(a) Find the order of every element of $U_2(\mathbb{F}_p)$ and of $U_3(\mathbb{F}_p)$. Treat $p = 2$ separately.
(b) Find the largest order of an element of $U_n(\mathbb{F}_p)$ for the cases you can compute, state a conjecture for general $n$ and $p$, and prove it.

<details>
<summary>Solution</summary>

(a) *$U_2(\mathbb{F}_p)$.* Its elements are $E_{12}(x)$, and $E_{12}(x)E_{12}(y) = E_{12}(x + y)$ (multiply out). So $E_{12}(x)^k = E_{12}(kx)$, which is $I$ exactly when $kx = 0$ in $\mathbb{F}_p$. Every non-identity element has order $p$.

*$U_3(\mathbb{F}_p)$.* Write $u = I + N$ with $N = \begin{pmatrix} 0 & a & c \\ 0 & 0 & b \\ 0 & 0 & 0 \end{pmatrix}$. Then $N^2 = \begin{pmatrix} 0 & 0 & ab \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$ and $N^3 = 0$. Since $I$ and $N$ commute, the binomial theorem applies:

$$(I + N)^k = I + kN + \binom{k}{2} N^2 .$$

For $p$ odd and $k = p$, both $p$ and $\binom{p}{2} = p(p-1)/2$ are divisible by $p$, so $u^p = I$, and every non-identity element has order $p$. For $p = 2$: $u^2 = I + 2N + N^2 = I + N^2$, which is $I$ exactly when $ab = 0$. So the elements with $a = b = 1$ have order $4$ (as $u^4 = (I + N^2)^2 = I + 2N^2 = I$) and the other non-identity elements have order $2$: in $U_3(\mathbb{F}_2)$, five elements of order $2$ and two of order $4$.

(b) *Data.* A computer search (the check script) gives these largest orders:

| | $n = 2$ | $n = 3$ | $n = 4$ | $n = 5$ |
|---|---|---|---|---|
| $p = 2$ | $2$ | $4$ | $4$ | $8$ |
| $p = 3$ | $3$ | $3$ | $9$ | |
| $p = 5$ | $5$ | $5$ | | |

*Conjecture.* The largest order of an element of $U_n(\mathbb{F}_p)$ is the least power $p^k$ with $p^k \ge n$; every element has order dividing it.

*Proof.* Let $u = I + N \in U_n(\mathbb{F}_p)$. The matrix $N = u - I$ carries $V_j$ into $V_{j-1}$ for each $j$ ([[grp.linear.triangular-and-diagonal-groups]]), so $N^m$ carries $V_j$ into $V_{j-m}$ (read as $0$ when $j \le m$), and $N^n = 0$.

*Step 1: $(I + N)^{p^j} = I + N^{p^j}$.* For $j = 1$: by the binomial theorem $(I + N)^p = \sum_i \binom{p}{i} N^i$, and $\binom{p}{i}$ is divisible by $p$ for $0 < i < p$, because $p$ divides $p!$ but not $i!\,(p-i)!$. In characteristic $p$ those terms vanish, leaving $I + N^p$. For larger $j$ apply the case $j = 1$ to $I + N^{p^{j-1}}$.

*Step 2: every element has order dividing $p^k$.* If $p^k \ge n$ then $N^{p^k} = 0$, so $u^{p^k} = I$, and the order of $u$ divides $p^k$ ([[grp.foundations.order-of-element]]).

*Step 3: some element has order exactly $p^k$.* If $n = 1$ then $U_1(\mathbb{F}_p) = \lbrace I \rbrace$, the least power is $p^0 = 1$, and $I$ has order $1$. So let $n \ge 2$; then $p^0 = 1 < n$, so $k \ge 1$. Take $N_0 = e_{12} + e_{23} + \cdots + e_{n-1,n}$, which sends $e_{j} \mapsto e_{j-1}$ and $e_1 \mapsto 0$. Then $N_0^m e_{m+1} = e_1 \ne 0$ for $m < n$, so $N_0^m \ne 0$ for $m < n$. Let $u_0 = I + N_0$. By minimality of $k$, $p^{k-1} < n$, so $u_0^{p^{k-1}} = I + N_0^{p^{k-1}} \ne I$. The order of $u_0$ divides $p^k$ by Step 2, so it is a power of $p$; it does not divide $p^{k-1}$; so it is $p^k$. $\blacksquare$

*What else a reader might find.* Every element of $U_n(\mathbb{F}_p)$ has order a power of $p$, so $U_n(\mathbb{F}_p)$ is a $p$-group, and over $\mathbb{Q}$ or $\mathbb{R}$ no non-identity unitriangular matrix has finite order. For if $(I + N)^k = I$ with $k \ge 1$, the same expansion gives $0 = (I + N)^k - I = N\bigl(kI + \tbinom{k}{2}N + \cdots + N^{k-1}\bigr)$; the second factor is $kI$ plus a nilpotent matrix that commutes with it, so it is invertible when $k \ne 0$ in the field (its only eigenvalue is $k$), which holds in characteristic $0$; so $N = 0$. In $U_3(\mathbb{F}_2)$ the counts of five elements of order $2$ and two of order $4$ identify it as $D_4$, which is part of `grp.linear.heisenberg-structure`.

**Techniques.** [[tech.look-at-the-smallest-case]], [[tech.tabulate-and-guess]], [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** The binomial expansion of $(I + N)^p$ gives the exponent of the Heisenberg group in `grp.linear.heisenberg-structure` and the order of a transvection in `grp.linear.transvection`. That $U_n(\mathbb{F}_p)$ is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_p)$ is [[grp.sylow.sylow-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.gl-and-sl.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Prove that the normaliser of $U_n(F)$ in $GL_n(F)$ is $B_n(F)$.

<details>
<summary>Solution</summary>

By [[grp.linear.unitriangular-normal-in-triangular]], $B_n(F)$ normalises $U_n(F)$, so $B_n(F) \subseteq N_{GL_n(F)}(U_n(F))$. For the other inclusion we recover the standard flag from $U_n(F)$ alone, using nothing but the group $U_n(F)$ and its action on $F^n$.

For a subgroup $H$ of $GL_n(F)$ define subspaces $W_0(H) = 0$ and, for $k \ge 1,$

$$W_k(H) = \lbrace v \in F^n : hv - v \in W_{k-1}(H) \text{ for every } h \in H \rbrace .$$

Each $W_k(H)$ is a subspace, by induction on $k$, since $v \mapsto hv - v$ is linear.

*Claim 1: $W_k(U_n(F)) = V_k$ for $0 \le k \le n$.* By induction on $k$; $k = 0$ holds. Suppose $W_{k-1}(U_n(F)) = V_{k-1}$. If $v \in V_k$ and $h \in U_n(F)$ then $hv - v \in V_{k-1}$ by the flag description of $U_n(F)$, so $V_k \subseteq W_k$. Conversely let $v \in W_k$ and suppose $v_j \ne 0$ for some $j > k$. The matrix $h = E_{kj}(1)$ lies in $U_n(F)$ since $k < j$, and $hv - v = v_j e_k$, which is not in $V_{k-1}$. That contradicts $v \in W_k$. So every $v \in W_k$ has $v_j = 0$ for $j > k$, that is $v \in V_k$.

*Claim 2: $W_k(gHg^{-1}) = gW_k(H)$ for every $g \in GL_n(F)$.* By induction on $k$; $k = 0$ holds. Suppose it for $k - 1$. Then $v \in W_k(gHg^{-1})$ means $ghg^{-1}v - v \in gW_{k-1}(H)$ for every $h \in H$. Apply $g^{-1}$, which is a bijection: this says $h(g^{-1}v) - g^{-1}v \in W_{k-1}(H)$ for every $h$, that is $g^{-1}v \in W_k(H)$, that is $v \in gW_k(H)$.

*Conclusion.* Let $g$ normalise $U_n(F)$. By the two claims, $gV_k = gW_k(U_n(F)) = W_k(gU_n(F)g^{-1}) = W_k(U_n(F)) = V_k$ for every $k$. So $g$ stabilises the standard flag, and by the flag description in [[grp.linear.triangular-and-diagonal-groups]] (or Exercise 8) $g \in B_n(F)$. $\blacksquare$

*Packaging.* Two inductions on $k$ and a direct conclusion.

**Techniques.** [[tech.stabilise-a-flag]], [[tech.transport-structure-along-an-isomorphism]].

**Where else.** Claim 2 is the same move as $G_{g \cdot x} = gG_xg^{-1}$ in [[grp.actions.stabilisers-conjugate]]: a subspace defined from a subgroup moves with the subgroup. That a Sylow $p$-subgroup of $GL_n(\mathbb{F}_p)$ has normaliser $B_n(\mathbb{F}_p)$, and so that there are as many Sylow $p$-subgroups as complete flags, follows from this exercise and [[grp.sylow.sylow-of-gl]]. For $n = 2$ the result says that $B_2(F)$ is the stabiliser of the one line fixed by $U_2(F)$, which is `grp.linear.stabiliser-of-a-point`.

</details>

## Techniques in this lesson

**[[tech.show-normal-as-a-kernel]]: a subgroup is normal because it is a kernel.** Used in [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]] (the kernel of the determinant), in Proof B of [[grp.linear.unitriangular-normal-in-triangular]] (the kernel of the diagonal), and in Exercise 5 (the kernels of $|\det|$ and of the sign of $\det$). Where else: [[grp.permutations.alternating-group]]; [[grp.linear.projective-groups]], where the scalars are the kernel of the action on lines; [[grp.homs.inner-automorphisms]].

**[[tech.identify-a-quotient-by-a-surjection]]: name a quotient by a surjective homomorphism with the right kernel.** Used in the same two proofs, for $GL_n(F)/SL_n(F) \cong F^\ast$ and $B_n(F)/U_n(F) \cong (F^\ast)^n$, and in Exercise 13, which puts that argument in order. Where else: [[grp.homs.first-isomorphism]]; [[grp.linear.projective-groups]].

**[[tech.split-with-a-section]]: a surjection that has a homomorphism back splits.** Used in statement 3 of [[grp.linear.sl-normal-in-gl]], with the section $d \mapsto \mathrm{diag}(d, 1, \dots, 1)$ of the determinant, and in Proof B of [[grp.linear.unitriangular-normal-in-triangular]], with the section $t \mapsto \mathrm{diag}(t_1, \dots, t_n)$ of $\delta$. Where else: [[grp.products.complement]]; [[grp.solvable.schur-zassenhaus]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup with trivial intersection and full product.** Used to see $GL_n(F)$ as $SL_n(F)$ by $D$ and $B_n(F)$ as $U_n(F)$ by $T_n(F)$, and in Exercise 7, where the test for a direct product with the scalars fails. Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]]; `grp.linear.affine-group-structure`.

**[[tech.stabilise-a-flag]]: triangular matrices are the stabiliser of a flag.** Used in [[grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag]], in Proof A of [[grp.linear.unitriangular-normal-in-triangular]], in the explanation of [[grp.linear.false-triangular-normal-in-gl]], and in Exercises 8 and 16. Where else: [[grp.linear.bruhat]]; [[grp.sylow.sylow-of-gl]]; [[grp.linear.order-of-gl]].

**[[tech.look-at-the-smallest-case]]: work out the smallest case in full.** Used in the pair (all of $GL_2(\mathbb{F}_2)$), in the example [[grp.linear.eg-gl2-f2]], which exposes the two exceptions of this lesson ($T_n(\mathbb{F}_2)$ trivial, $B_2(\mathbb{F}_2)$ abelian), and in Exercise 15, which starts from $U_2$ and $U_3$. Where else: [[grp.linear.exceptional-isomorphisms]]; [[grp.classification.order-up-to-7]].

**[[tech.fibres-are-cosets]]: the fibres of a homomorphism are the cosets of its kernel.** Used in [[grp.linear.eg-sl-n-real-is-normal-of-infinite-index]], where the cosets of $SL_n(\mathbb{R})$ are the sets of matrices of one determinant. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.homs.first-isomorphism]]; `grp.linear.order-of-sl`, where the same fact counts $SL_n(\mathbb{F}_q)$.

**[[tech.transport-structure-along-an-isomorphism]]: carry a fact across a conjugation.** Used in Exercise 2 (everything about $B_n$ carried to $B_n^-$ by $w_0$), Exercise 8 (the stabiliser of the opposite flag as a conjugate) and Exercise 16 (subspaces defined from a subgroup move with the subgroup). Where else: [[grp.actions.stabilisers-conjugate]]; [[grp.sylow.conjugacy]].

**[[tech.realise-inside-a-concrete-group]]: model a group inside a matrix group.** Used in Exercises 9 ($GL_n$ inside $SL_{n+1}$), 10 (every finite group inside some $GL_m(F)$) and 11 ($\mathbb{C}^\ast$ inside $GL_2(\mathbb{R})$). Where else: [[grp.permutations.cayley]]; [[grp.zoo.heisenberg-p]].

**[[tech.expand-one-plus-nilpotent-binomially]] and [[tech.tabulate-and-guess]].** Both are used in Exercise 15 only: the orders of unitriangular matrices are tabulated, a pattern is guessed, and the binomial expansion of $(I + N)^{p^k}$ proves it. Where else: [[grp.sylow.sylow-of-gl]] and [[grp.zoo.heisenberg-p]] for the first; [[grp.classification.order-up-to-15]] for the second.

Exercises 1, 3, 4, 6, 12 and 14 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson's results use.** The theorems and their proofs use only the axioms of a group, the subgroup test, and three facts about homomorphisms: a kernel is normal ([[grp.homs.kernel-normal]]), the first isomorphism theorem ([[grp.homs.first-isomorphism]]) and the criterion for an internal semidirect product ([[grp.products.internal-semidirect-product]]). From linear algebra: the multiplicativity of the determinant, the determinant of a triangular matrix, and dimension. The remarks, false statements and exercises also use, among others, that stabilisers of points in one orbit are conjugate ([[grp.actions.stabilisers-conjugate]]), Lagrange's theorem ([[grp.cosets.lagrange]]), Cayley's theorem and the sign of a permutation ([[grp.permutations.cayley]], [[grp.permutations.sign]]); the front matter lists each with the place where it is used.
- **The two theorems are one idea.** [[grp.linear.sl-normal-in-gl]] and [[grp.linear.unitriangular-normal-in-triangular]] each exhibit a homomorphism to an abelian group (the determinant, the diagonal) with a section (the matrices $\mathrm{diag}(d, 1, \dots, 1)$, the diagonal matrices), and read off normality, the quotient and a complement. The same idea gives $A_n \trianglelefteq S_n$ from the sign ([[grp.permutations.alternating-group]]), and Exercise 10 shows that the sign is a determinant: $\mathrm{sign}(w) = \det P_w$.
- **What uses them.** The order of $SL_n(\mathbb{F}_q)$ (`grp.linear.order-of-sl`) is $|GL_n(\mathbb{F}_q)|$ divided by the index $q - 1$ found here; the orders of $B_n$, $U_n$, $T_n$ over $\mathbb{F}_q$ and the count of flags (`grp.linear.order-of-triangular-groups-and-flags`) start from the flag description; the centre ([[grp.linear.centre-of-gl]]) extends the computation that shows $GL_n(F)$ is not abelian; the projective groups ([[grp.linear.projective-groups]]) are quotients of $GL_n$ and $SL_n$; the Heisenberg group `grp.linear.heisenberg-group` is $U_3$; the Bruhat decomposition ([[grp.linear.bruhat]]) is a decomposition of $GL_n(F)$ into double cosets of $B_n(F)$; $U_n(\mathbb{F}_p)$ is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_p)$ ([[grp.sylow.sylow-of-gl]]).
- **What they are easily confused with.** $T_n(F)$ is not normal in $B_n(F)$ once $n \ge 2$ and $F \ne \mathbb{F}_2$, and $B_n(F)$ is not normal in $GL_n(F)$ once $n \ge 2$, although the theorems are about normality of their neighbours; $B_n(F)$ can be abelian ($n = 2$, $F = \mathbb{F}_2$); "non-zero" is not "invertible" for $n \ge 2$, and "non-zero determinant" is not "invertible" over $\mathbb{Z}$; and $GL_n(F)$ splits over $SL_n(F)$ by $\mathrm{diag}(d, 1, \dots, 1)$ always, but by the scalars only sometimes (Exercise 7). Each of these is a false statement, an example or an exercise above.
- **Outside group theory.** $GL_n(F)$ is the group of invertible linear maps, so every statement here is also a statement of linear algebra; no further connection was looked for.

## Check record

**Attack.** Two rounds, 37 objections in all: 2 errors, 1 gap, 17 unclear, 17 nits. All were accepted and fixed; none is open and no unit is disputed.

*Round 1.* On 5 December 2026 one attacker, given only this file, read the whole lesson: it re-derived every proof and every solution by hand and recomputed the concrete claims with its own scripts. It found no concrete computation wrong and confirmed the given answers of Exercises 12 and 13, but questioned whether they are unique. It raised 29 objections: 1 error, 1 gap, 15 unclear, 12 nits.

*Round 2.* On 5 December 2026 an attacker examined the eighteen units changed in round 1, the front matter and this record's account of round 1. With its own scripts it recomputed the matrices of the pair, the orders in $GL_2(\mathbb{F}_2)$, the conjugates in the proof of statement 3 and in the false statement on $T_n$, the integer inverses, the centraliser order $96$, and the matrices, traces and tables of Exercises 5, 11, 12, 14 and 15, and found them correct. It confirmed that the answers of Exercises 12 and 13 are now unique, that the counts in the round 1 list match its numbered items, that the eighteen changed units are those listed, and that each id added to `assumes` by fix 10 is used where its reason says. It raised 8 objections: 1 error, 0 gaps, 2 unclear, 5 nits.

**The objections of round 1, and what was done about each.**

1. [[grp.linear.eg-integer-matrices]], error. The last sentence said that over a commutative ring only $F^\ast$ changes in [[grp.linear.sl-normal-in-gl]]; but statement 3 then fails for a ring other than $\mathbb{F}_2$ with trivial unit group, such as $\mathbb{F}_2 \times \mathbb{F}_2$, where $D = \lbrace I \rbrace$ is normal. The sentence now names all the changes: $\det A$ must be a unit, $R^\ast$ replaces $F^\ast$, and the condition $F \ne \mathbb{F}_2$ becomes $R^\ast \ne \lbrace 1 \rbrace$, with $\mathbb{F}_2 \times \mathbb{F}_2$ given as the case that shows the change is needed. The script asserts that its only unit is $(1, 1)$.
2. [[x.grp.linear.gl-and-sl.15]], gap. Step 3 of the proof in (b) used $p^{k-1}$ and $N_0 = e_{12} + \cdots + e_{n-1,n}$, which make no sense for $n = 1$. Step 3 now settles $n = 1$ first and then lets $n \ge 2$, so that $k \ge 1$.
3. [[grp.linear.pair-two-small-matrix-groups]], unclear. The prompt asks which quantities agree on $XY$ and $YX$, and the answer named only homomorphisms to abelian groups; but $YX = X^{-1}(XY)X$, so every conjugation invariant (trace, order) agrees too. The answer now says so, with the traces and orders of the two cases, and explains by a trace computation that a quantity that is not a homomorphism need not cut out a subgroup, which is why the lesson follows the quantities that are homomorphisms. The script asserts the conjugacy identity, the traces and the orders.
4. [[x.grp.linear.gl-and-sl.01]], unclear. "Name a group isomorphic to the one described" has many correct answers, so a rule could not mark it. The statement now asks to show that reading off the diagonal is an isomorphism onto a group of $n$-tuples and to name that group, which has one answer for each part.
5. [[x.grp.linear.gl-and-sl.02]], unclear. Part (c) asked whether $G$ equals "a group defined in this lesson", to which the answer is yes by definition (it is $B_n^-(\mathbb{R})$). It now asks whether $G$ equals $B_n(\mathbb{R})$ and whether it is isomorphic to it.
6. [[x.grp.linear.gl-and-sl.09]] and [[x.grp.linear.gl-and-sl.11]], unclear. Both are rule-marked example hunts with many correct answers. Each solution now has a **Marking.** paragraph: the rule checks the stated properties, not agreement with the answer given, and other correct answers are listed.
7. [[x.grp.linear.gl-and-sl.12]], unclear. "Where else" said that the unipotent matrices are not a subgroup without a witness, and the claim fails for $n = 1$. It now gives the witness for $n \ge 2$: $E_{12}(1)E_{21}(1)$ has trace $n + 1$, while a unipotent matrix has trace $n$. The script asserts the trace for $n = 2, \dots, 6$.
8. [[x.grp.linear.gl-and-sl.05]], unclear. "A subgroup defined by a condition on entries is rarely normal" is not a checkable fact, and the lesson itself has counter-instances. Replaced by the precise remark that part (c) refutes normality with a single conjugate.
9. Connections, unclear. The order of $SL_n(\mathbb{F}_q)$ was called "the index $q - 1$". Corrected to $|GL_n(\mathbb{F}_q)|$ divided by that index.
10. Front matter `assumes` and Connections, unclear. Ids used as warrants were missing from `assumes`. Added, each with the place where it is used: [[grp.actions.stabilisers-conjugate]], [[grp.cosets.lagrange]] (for the new remark of objection 16), [[grp.zoo.s3]], [[grp.actions.orbit-stabiliser]], [[grp.products.internal-direct-product]], [[grp.permutations.cayley]], [[grp.permutations.sign]], [[grp.permutations.generators-of-sn]], [[grp.zoo.circle]], [[grp.homs.inner-automorphisms]] and [[grp.foundations.order-of-element]]. The Connections bullet now says that its short list is what the theorems and their proofs use, and that the rest of the lesson uses more.
11. Front matter `checks.attack`, unclear. It recorded a dated attack with zero objections before any attack had been made. It now records this attack.
12. [[grp.linear.unitriangular-normal-in-triangular]] and [[grp.linear.false-triangular-group-always-non-abelian]], unclear. Both were marked `script` although they state general claims that the script checks only at instances, which the record said does not earn the mark. The rule is now stated below and applied to every unit. These two keep `script`: each specific matrix or identity they state is asserted exactly or symbolically, and their general claims are proved by argument. Exercises 1, 2, 8, 9, 10, 13 and 16, whose concrete content is only of the general kind, lost `script`.
13. [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]], unclear. "On a second proof" said that every proof rests on the multiplicativity of the determinant, then described one whose normality step does not use it. Now: every known proof uses it somewhere, and the transvection proof uses it in showing that the transvections generate $SL_n(F)$.
14. [[grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal]] (the comparison of the two proofs), unclear. (i) It implied that Proof B fails for partial flags; it does not, with the diagonal blocks in place of the diagonal, and only the abelian quotient is lost. (ii) It credited Proof A with the action of $B_n(F)$ on $U_n(F)$ for general $n$, which it gives only for $n = 2$. Both are corrected, and the general formula $(tut^{-1})_{ij} = t_i u_{ij} t_j^{-1}$ is given; the script asserts it for $n = 3$.
15. [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]], nit. "an obvious section" is replaced by the section itself.
16. [[grp.linear.gl-non-abelian.proof-two-transvections]], nit. The closing remark said that no proof by a different idea covering $n = 2$ over $\mathbb{F}_2$ was known. One is now given: in an abelian group the elements with $x^2 = e$ form a subgroup, and $GL_2(\mathbb{F}_2)$ has three elements of order $2$, so that subgroup would have order $4$, which does not divide $6$. The attacker's other suggestion, by conjugate stabilisers of lines, unwinds to the non-commuting pair $s$, $E_{12}(1)$, so it was not added as a different idea. The script asserts the count.
17. [[grp.linear.eg-gl2-f2]], nit. The letters $r$ and $t$ named both matrix entries and elements. The entries are now $x_1, \dots, x_4$; the script asserts that exactly six of the sixteen matrices satisfy $x_1x_4 - x_2x_3 = 1$.
18. [[grp.linear.pair-two-small-matrix-groups]], nit. The pair gave $A^{-1}$, which is never used, and the answer used $(A'A)^{-1}$ without deriving it. The pair now gives $(A'A)^{-1}$ with the product that checks it; the script asserts both.
19. [[grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag]], nit. For $B_n^-(F)$ the subgroup test omitted $I$. Added.
20. [[grp.linear.false-diagonal-normal-in-triangular]] and [[x.grp.linear.gl-and-sl.13]], nit. For $n = 1$, $T_1 = B_1$, so the false statement is true there too. $n = 1$ is now listed among the exceptions, with the sentence that the witness covers every other case; the solution of Exercise 13 and the Connections bullet on $T_n$ now say "$n \ge 2$".
21. [[x.grp.linear.gl-and-sl.09]], nit. "Where else" said that the proof that $GL_n$ is not abelian embeds $GL_2$ by blocks, which it does not, and the description of the affine group was hard to parse. Both reworded.
22. [[x.grp.linear.gl-and-sl.06]], nit. $D$ named a subgroup in the theorem and a matrix in the exercise. The matrix is now $\Delta$.
23. [[x.grp.linear.gl-and-sl.05]], nit. $n$ was not quantified. Now "Let $n \ge 1$".
24. [[x.grp.linear.gl-and-sl.01]], nit. "Where else" called $T_n(F)$ the quotient $B_n(F)/U_n(F)$. It is now a complement of $U_n(F)$ mapped isomorphically onto the quotient.
25. [[x.grp.linear.gl-and-sl.15]], nit. "The same expansion shows" that unitriangular matrices over $\mathbb{Q}$ or $\mathbb{R}$ have infinite order skipped the step. Added: $(I + N)^k - I = N(kI + \binom{k}{2}N + \cdots)$, and the second factor is invertible in characteristic $0$.
26. [[x.grp.linear.gl-and-sl.14]], nit. "Where else" said that for $n = 2$ nothing new happens, but $\theta$ is not inner on $GL_2(F)$ when $|F| > 3$. Now: on all of $GL_2(F)$, $\theta(A) = (\det A)^{-1}JAJ^{-1}$, so $\theta(H) = JHJ^{-1}$ for every subgroup $H$ that contains the scalars, as a set and not element by element. The script asserts the identity symbolically.
27. [[x.grp.linear.gl-and-sl.13]], unclear. The answer was unique only if $\delta$ counts as undefined until line C, which the statement did not say. The statement now says that $\delta$ is defined by one of the lines, which must precede every line that names it, and the solution derives the chain C, A, B, D, E, F from the constraints. G is excluded because no line uses it; its falsity is a separate remark.
28. [[x.grp.linear.gl-and-sl.12]], unclear. For $n = 1$ no step is wrong. The statement and the quoted argument now fix $n \ge 2$; "wrong" is defined as false and not following from the earlier steps, so step (4), which follows from (3), is not an answer; and the witnesses are given for every $n \ge 2$, with the permutation matrix exchanging $e_1$ and $e_2$ in place of $w_0$. The script asserts them for $n = 2, \dots, 6$.
29. [[x.grp.linear.gl-and-sl.14]], unclear. The hypothesis $|F| > 3$ in (b) is needed for the argument, but the conclusion still holds in some of the cases it leaves out, and the closing remark said that the obstruction came only from determinants. The solution now shows by a trace that $\theta$ is not inner on $GL_2(\mathbb{F}_3)$ or $GL_3(\mathbb{F}_2)$, where the determinant cannot show it, and notes that $\theta$ is conjugation by $J$ on $GL_2(\mathbb{F}_2)$; the closing remark now says only that on $SL_2(F)$ the determinant obstruction disappears. The script asserts the inverses and traces, and finds by exhaustive search that no element induces $\theta$ on $GL_2(\mathbb{F}_3)$ or $GL_3(\mathbb{F}_2)$, and that $J$ does on $GL_2(\mathbb{F}_2)$.

**Changed after the attack.** The text of eighteen units changed: [[grp.linear.pair-two-small-matrix-groups]], [[grp.linear.gl-non-abelian.proof-two-transvections]], [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]], [[grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag]], [[grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal]], [[grp.linear.eg-gl2-f2]], [[grp.linear.eg-integer-matrices]], [[grp.linear.false-diagonal-normal-in-triangular]] and Exercises 1, 2, 5, 6, 9, 11, 12, 13, 14 and 15; so did the front matter, the Connections section and this record. Round 2 examined these eighteen units and the front matter.

**The objections of round 2, and what was done about each.**

1. [[grp.linear.gl-non-abelian.proof-two-transvections]], error. The closing remark said that the count of elements with $x^2 = I$ is special to $\mathbb{F}_2$. It is not: in $GL_2(\mathbb{F}_3)$ there are $14$ such elements, and $14$ does not divide $48$, so the same argument works there. The remark now says that the count works over some fields and not others, with $\mathbb{F}_3$ ($I$, $-I$ and the $12$ conjugates of $\mathrm{diag}(1, -1)$: $14$, not dividing $48$) and $\mathbb{F}_5$ ($32$, dividing $480$), and that it says nothing over an infinite field. The script asserts the counts $14$ and $32$, the twelve conjugates, the orders $48$ and $480$ and the two divisibility facts.
2. [[x.grp.linear.gl-and-sl.14]], unclear. The remark after (b) opened "the hypothesis is needed for this argument, not for the conclusion", but the conclusion fails in some excluded cases: $\theta$ is the identity on $GL_1(\mathbb{F}_2)$ and $GL_1(\mathbb{F}_3)$, and conjugation by $J$ on $GL_2(\mathbb{F}_2)$. The remark now says that the conclusion holds in some excluded cases and fails in others, and names the three cases where $\theta$ is inner; item 29 above was reworded to match. The script asserts that $\theta$ is the identity on $GL_1(\mathbb{F}_2)$ and $GL_1(\mathbb{F}_3)$.
3. [[x.grp.linear.gl-and-sl.11]], unclear. The question asked only for a subgroup, while the marking rule demanded an isomorphism from $\mathbb{C}^\ast$. The question now asks for the subgroup and an isomorphism to it from $\mathbb{C}^\ast$, and the rule checks that the map given is one.
4. [[grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag]], nit. The paragraph on $T_n(F)$ did not show $I \in T_n(F)$. Added.
5. [[x.grp.linear.gl-and-sl.06]], nit. The unit kept `script`, but the main answer to (b), the centraliser over $\mathbb{R}$, was not asserted. The script now asserts symbolically that $A\,\mathrm{diag}(1, 1, 2) = \mathrm{diag}(1, 1, 2)\,A$ exactly when $a_{13} = a_{23} = a_{31} = a_{32} = 0$, and that such matrices have determinant $\det(A') a_{33}$ and multiply block by block; so the mark stands.
6. [[x.grp.linear.gl-and-sl.01]], nit. "Where else" said that Exercise 2 asks the same three questions, which it no longer does. Now: Exercise 2 asks the first two for lower triangular matrices and then compares their invertible members with $B_n(\mathbb{R})$.
7. [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]], nit. "On a second proof" leant on [[grp.linear.transvections-generate]] without listing it in `assumes`. That unit is proved later in the cluster, so it is not assumed: the paragraph now says that the step is proved there, and that the paragraph describes that later proof and nothing in this lesson depends on it.
8. Check record, item 3, nit. The record said that only the kernels of homomorphisms are subgroups, which the lesson does not claim and which is false (the matrices of order $1$ form the subgroup $\lbrace I \rbrace$). Item 3 now says that the trace computation shows that a quantity that is not a homomorphism need not cut out a subgroup.

**Changed in round 2.** The text of six units changed: [[grp.linear.gl-non-abelian.proof-two-transvections]], [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]], [[grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag]] and Exercises 1, 11 and 14; so did the front matter and this record. These changes have not been attacked again.

**Script.** `checks/gl_and_sl.py` asserts, with exact arithmetic (integers modulo $p$, and sympy for symbolic identities), the claims listed below. The rule for the mark `script` in this lesson: a unit keeps it when every specific value, matrix or identity that it states, for a fixed size over a fixed field or over a field written symbolically, is asserted exactly or symbolically. Statements for every $n$ or every prime $p$ are proved by argument; where the script checks them at small $n$ or $p$, that is an instance and earns nothing. A unit whose concrete content is only of that kind is marked `attacked` alone.

- the pair: the six elements of $GL_2(\mathbb{F}_2)$ and their determinants, $ul = r$, $lu = r'$, $ul(lu)^{-1} = r'$, the traces and orders of $r$ and $r'$, every product, inverse (including $(A'A)^{-1}$), determinant, trace and diagonal of Case 2, the identity $YX = X^{-1}(XY)X$ for symbolic $2 \times 2$ matrices, and the traces of $E_{12}(1)$, $E_{21}(1)$ and their product;
- the products of $E_{12}(1)$ and $E_{21}(1)$ for $n = 2, \dots, 6$ over $\mathbb{Z}$, their inequality over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$ (instances of a general identity), the three elements of order $2$ in $GL_2(\mathbb{F}_2)$, and the counts of elements with $x^2 = I$ in $GL_2(\mathbb{F}_3)$ ($14$: $I$, $-I$ and twelve conjugates of $\mathrm{diag}(1, -1)$) and $GL_2(\mathbb{F}_5)$ ($32$), with the orders $48$ and $480$;
- the example $GL_2(\mathbb{F}_2)$ (six of sixteen matrices; orders $1, 2, 2, 2, 3, 3$; $SL_2 = GL_2$; $B_2 = U_2 = \lbrace I, u \rbrace$; $T_2$ trivial; $ulu = s$), the products in both orders and the inverse in $B_2$ symbolically, with Case 2 as an instance, the integer matrices with their inverses, the $2 \times 2$ adjugate identity, and the units of $\mathbb{F}_2 \times \mathbb{F}_2$;
- the conjugation formula of statement 3 symbolically, with the intermediate product $gu$;
- the false statements: the witnesses for singular and zero-divisor matrices, the conjugate of $\mathrm{diag}(a, d)$ by $E_{12}(1)$ symbolically and over $\mathbb{F}_3$, $w_0 E_{12}(1) w_0^{-1} = E_{21}(1)$ for $n = 2$, $B_2(\mathbb{F}_2)$ abelian, the two commutation failures of the false statement on $B_n$ (symbolically and over $\mathbb{Z}$);
- the exercises that keep the mark: the counts, the conjugate and the class in Exercise 3; the formulas in Exercises 4, 5 and 11; in Exercise 6 the centraliser of $\mathrm{diag}(1, 1, 2)$ over $\mathbb{R}$ symbolically (the four vanishing entries, the determinant and the block product) and over $\mathbb{F}_3$, of order $96$; the witnesses in Exercises 7 and 12; in Exercise 14 the identity of (c), $\theta(A) = (\det A)^{-1}JAJ^{-1}$ on $GL_2$, the two matrices with their inverses and traces, the exhaustive search over $GL_2(\mathbb{F}_3)$, $GL_3(\mathbb{F}_2)$ and $GL_2(\mathbb{F}_2)$, and that $\theta$ is the identity on $GL_1(\mathbb{F}_2)$ and $GL_1(\mathbb{F}_3)$; in Exercise 15 the table of largest orders and the orders in $U_3(\mathbb{F}_2)$.

It also asserts instances that do not earn the mark: the orders $48$, $24$, $12$, $3$, $4$ of $GL_2(\mathbb{F}_3)$, $SL_2(\mathbb{F}_3)$, $B_2(\mathbb{F}_3)$, $U_2(\mathbb{F}_3)$, $T_2(\mathbb{F}_3)$; the normality of $SL$ in $GL$ over $\mathbb{F}_2$ and $\mathbb{F}_3$ and of $U$ in $B$ over $\mathbb{F}_3$; the two semidirect decompositions over $\mathbb{F}_3$, and that $D$ is not normal there; $T_n$ not normal in $B_n$ for $n = 2, 3$ over $\mathbb{F}_3$; $B_n$ not normal in $GL_2(\mathbb{F}_3)$ and $GL_3(\mathbb{F}_2)$; $B_2(\mathbb{F}_q)$ for $q = 3, 5, 7$ and $B_3(\mathbb{F}_2)$ non-abelian; $w_0$ reversing the entries of a symbolic $3 \times 3$ matrix; the formula $(tut^{-1})_{ij} = t_iu_{ij}t_j^{-1}$ of the comparison of the two proofs for $n = 3$; the orders in $U_2(\mathbb{F}_p)$ and $U_3(\mathbb{F}_p)$ for $p \le 5$ in Exercise 15; the general parts of Exercises 6, 12 and 14 at small $n$; and the units marked `attacked` alone: Exercise 1 for $n = 3$, Exercise 2 for $n = 3$, the flag stabilisers in $GL_3(\mathbb{F}_2)$, $GL_2(\mathbb{F}_3)$ and $GL_3(\mathbb{F}_3)$ in Exercise 8, the embedding of Exercise 9 for $n = 2$, $P_wP_v = P_{wv}$ and $\det P_w = \mathrm{sign}(w)$ for $n \le 4$ in Exercise 10, the diagonal of a product for $n = 3$ in Exercise 13, and the normaliser of $U_n$ in $GL_2(\mathbb{F}_3)$, $GL_2(\mathbb{F}_5)$, $GL_3(\mathbb{F}_2)$ and $GL_3(\mathbb{F}_3)$, with the subspaces $W_k$ for $n = 3, 4$, in Exercise 16.
