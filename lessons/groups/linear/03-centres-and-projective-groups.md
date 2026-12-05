---
id: lesson.grp.linear.centres-and-projective-groups
title: Scalar matrices, centres and the projective groups
cluster: grp.linear
state: draft
assumes:
  - id: grp.linear.general-linear-group
    reason: Every statement is about GL_n(F) and its subgroups; the proofs multiply matrices and use that an invertible matrix is a bijection of F^n.
  - id: grp.linear.special-linear-group
    reason: The proofs of the centre use that every E_ij(1) has determinant 1 and so lies in SL_n(F); the centre of SL_n(F) is found as the scalar matrices of determinant 1.
  - id: grp.linear.sl-normal-in-gl
    reason: The proof that the image of SL_n(F) is normal in PGL_n(F) with quotient F^*/(F^*)^n starts from the determinant as a surjective homomorphism GL_n(F) -> F^* with kernel SL_n(F); the example on inner automorphisms uses that SL_n(F) is normal.
  - id: grp.linear.triangular-and-diagonal-groups
    reason: The non-example of the diagonal matrices and Exercises 7 and 10 are about T_n(F) and B_n(F).
  - id: grp.linear.order-of-gl
    reason: The orders of PGL_n(F_q) and PSL_n(F_q) in the definition, and Exercise 1, are computed from |GL_n(F_q)|.
  - id: grp.linear.order-of-sl
    reason: The definition of the projective groups records |PGL_n(F_q)| = |SL_n(F_q)|.
  - id: grp.cosets.centre
    reason: The centre is defined there, and its normality is what makes PGL_n(F) and PSL_n(F) quotient groups.
  - id: grp.cosets.quotient-group
    reason: PGL_n(F) and PSL_n(F) are quotient groups, and their elements are cosets of a group of scalar matrices.
  - id: grp.cosets.lagrange
    reason: The orders of the projective groups over F_q are quotients of orders; the solution of Exercise 14 uses it to find a subgroup of A_4.
  - id: grp.homs.first-isomorphism
    reason: The proof that the image of SL_n(F) in PGL_n(F) is a copy of PSL_n(F), and that the quotient of PGL_n(F) by it is F^*/(F^*)^n, applies the first isomorphism theorem twice.
  - id: grp.homs.kernel-normal
    reason: The image of SL_n(F) is shown normal in PGL_n(F) as the kernel of a homomorphism.
  - id: grp.homs.quotient-universal-property
    reason: The homomorphism from PGL_n(F) to F^*/(F^*)^n is obtained from one on GL_n(F) whose kernel contains the scalars; the solution of Exercise 16 factors a homomorphism through a quotient in the same way.
  - id: grp.homs.inner-automorphisms
    reason: The example on inner automorphisms applies Inn(G) ≅ G/Z(G) to G = GL_n(F) and G = SL_n(F).
  - id: grp.actions.action
    reason: The theorem on the kernel of the action on lines checks the two axioms of an action for GL_n(F) on P^(n-1)(F).
  - id: grp.actions.kernel-of-action
    reason: The proof of the theorem on the kernel of the action on lines passes from the action of GL_n(F), whose kernel is the scalars, to a faithful action of PGL_n(F); Exercise 14 uses that faithful action to embed PGL_2(F_3) in S_4.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: Proof A of the theorem on centres counts the n-th roots of 1 in F_q using that F_q^* is cyclic; the fact is restated where it is used, since grp.abelian is not among this cluster's dependencies. Exercises 5 and 16 use it too.
  - id: grp.products.direct-product
    reason: The false statements about direct products and Exercise 15 use that the centre of H x K is Z(H) x Z(K) and that a direct factor is the image of a projection.
  - id: grp.linear.sl-perfect
    reason: Exercises 15 and 16 only, which are not on the default route; that SL_n(F_q) is perfect outside two cases is proved in a later lesson of this cluster.
  - id: grp.solvable.commutator
    reason: Exercise 16 only, which is not on the default route; it uses the commutator [x, y] = x y x^(-1) y^(-1) and restates it in one line, since grp.solvable is not among this cluster's dependencies.
  - id: grp.solvable.derived-subgroup
    reason: Exercise 16 only; it uses the definition of a perfect group as one equal to its derived subgroup, restated in one line.
  - id: grp.linear.eg-gl2-f2-is-s3
    reason: Exercise 16(c) uses the isomorphism GL_2(F_2) ≅ S_3 to produce a non-trivial homomorphism from PGL_2(F_2) to C_2.
techniques: [tech.act-on-lines, tech.factor-through-the-quotient, tech.show-normal-as-a-kernel, tech.identify-a-quotient-by-a-surjection, tech.distinguish-by-an-invariant, tech.compare-sizes-to-force-equality, tech.count-elements-by-order, tech.identify-by-a-faithful-action-and-order, tech.tabulate-and-guess]
connections:
  - from: grp.linear.centre-of-gl
    rel: uses
    to: grp.linear.centraliser-of-elementary-matrices
    reason: Proof A finds the centre of GL_n(F) and of SL_n(F) as the scalar matrices in each, because every E_ij(1) lies in SL_n(F) and a matrix commuting with all of them is scalar.
  - from: grp.linear.kernel-on-lines
    rel: uses
    to: grp.actions.kernel-of-action
    reason: The kernel of the action of GL_n(F) on the points of P^(n-1)(F) is the group of scalar matrices, which is Z(GL_n(F)), so the quotient PGL_n(F) acts faithfully.
  - from: grp.linear.psl-inside-pgl
    rel: same-idea-as
    to: grp.linear.sl-normal-in-gl
    reason: 'Both identify a quotient through the determinant: GL_n(F)/SL_n(F) ≅ F^* there, and PGL_n(F) modulo the image of SL_n(F) is F^*/(F^*)^n here, the n-th powers being the determinants det(aI) = a^n of the scalars that were divided out.'
  - from: grp.linear.eg-inner-automorphisms-of-gl
    rel: specialises
    to: grp.homs.inner-automorphisms
    reason: Inn(G) ≅ G/Z(G) with G = GL_n(F), whose centre is the group of scalar matrices, reads Inn(GL_n(F)) ≅ PGL_n(F); with G = SL_n(F) it reads Inn(SL_n(F)) ≅ PSL_n(F).
  - from: grp.linear.projective-groups-centreless
    rel: contrasts-with
    to: grp.linear.heisenberg-group
    reason: GL_n(F) and SL_n(F) modulo their centres have trivial centre, but a group modulo its centre need not; the Heisenberg group H(F) = U_3(F) modulo its centre is F^2, which is abelian and so is its own centre.
  - from: grp.linear.small-projective-groups-by-the-line
    rel: uses
    to: grp.linear.kernel-on-lines
    reason: PGL_2(F_q) is identified with S_3, S_4, A_5 for q = 2, 3, 4 through its action on the q + 1 points of the projective line, which must be faithful for the comparison of orders to name the group.
  - from: grp.linear.psl-simple
    rel: uses
    to: grp.linear.projective-groups
    reason: Simplicity is claimed for PSL_n(F), not SL_n(F); the centre of SL_n(F) is a normal subgroup, non-trivial whenever F has an n-th root of 1 other than 1, and dividing it out is what leaves room for a simple group.
checks:
  scripts: [checks/centres_and_projective_groups.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "one round: round 1 read the whole lesson"}
---

# Scalar matrices, centres and the projective groups

Throughout, $F$ is a field and $F^\ast$ is its group of non-zero elements under multiplication. $\mathbb{F}_q$ is the field with $q$ elements, $q$ a power of a prime $p$; the field $\mathbb{F}_4$ is $\mathbb{F}_2[w]/(w^2 + w + 1)$, with elements $0, 1, w, w^2 = w + 1$, and $\mathbb{F}_9$ is $\mathbb{F}_3[i]/(i^2 + 1)$. Vectors are columns and a matrix $g$ acts on them on the left, $v \mapsto gv$. $e_1, \dots, e_n$ is the standard basis of $F^n$, $e_{ij}$ is the $n \times n$ matrix with $1$ in row $i$ and column $j$ and $0$ elsewhere, and for $i \ne j$ we write $E_{ij}(c) = I + c\, e_{ij}$. A *scalar matrix* is a matrix $aI$ with $a \in F$. $GL_n(F)$, $SL_n(F)$, $B_n(F)$ and $T_n(F)$ are as in [[grp.linear.general-linear-group]], [[grp.linear.special-linear-group]] and [[grp.linear.triangular-and-diagonal-groups]]. Linear algebra over a field is taken as known: bases and dimension; the determinant, its multiplicativity, that it is linear in each row and unchanged by adding a multiple of one row to another; that the characteristic polynomial of a triangular matrix with diagonal entries $a_{11}, \dots, a_{nn}$ is $(t - a_{11}) \cdots (t - a_{nn})$; that conjugate matrices have the same characteristic polynomial; and, for a $2 \times 2$ matrix $g$ with trace $\mathrm{tr}\, g$, the Cayley–Hamilton identity $g^2 - (\mathrm{tr}\, g)\, g + (\det g) I = 0$; where a step uses one of its facts, the step says which. Throughout, $d$ stands for $\gcd(n, q - 1)$ when the field is $\mathbb{F}_q$.

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-centres-of-sl2-f3-and-sl3-f3 check=attacked,script -->
**Two special linear groups over the field with three elements.**

*Case 1: $SL_2(\mathbb{F}_3)$.* This group has $24$ elements ([[grp.linear.order-of-sl]]). Let $u = E_{12}(1)$ and $l = E_{21}(1)$; both have determinant $1$, so both lie in $SL_2(\mathbb{F}_3)$. For any matrix $A$ with rows $(a, b)$ and $(c, d)$ over $\mathbb{F}_3$,

$$Au = \begin{pmatrix} a & a + b \\ c & c + d \end{pmatrix}, \quad uA = \begin{pmatrix} a + c & b + d \\ c & d \end{pmatrix}, \quad Al = \begin{pmatrix} a + b & b \\ c + d & d \end{pmatrix}, \quad lA = \begin{pmatrix} a & b \\ a + c & b + d \end{pmatrix}.$$

Comparing entries, $Au = uA$ exactly when $c = 0$ and $a = d$, and $Al = lA$ exactly when $b = 0$ and $a = d$. So the only matrices commuting with both $u$ and $l$ are the scalar matrices $aI$. A scalar matrix commutes with every matrix, and $\det(aI) = a^2$, which is $1$ for both $a = 1$ and $a = 2$ (since $2^2 = 4 = 1$). So the centre of $SL_2(\mathbb{F}_3)$ is $\lbrace I, 2I \rbrace = \lbrace I, -I \rbrace$, of order $2$.

*Case 2: $SL_3(\mathbb{F}_3)$.* This group has $5616$ elements. A matrix $A = (a_{kl})$ commutes with $E_{ij}(1) = I + e_{ij}$ exactly when it commutes with $e_{ij}$. The product $A e_{ij}$ has column $j$ equal to column $i$ of $A$ and every other column zero; $e_{ij} A$ has row $i$ equal to row $j$ of $A$ and every other row zero. They are equal exactly when the entries of column $i$ of $A$ other than $a_{ii}$ are zero, the entries of row $j$ other than $a_{jj}$ are zero, and $a_{ii} = a_{jj}$. Doing this for the six ordered pairs $(i, j)$ of distinct indices leaves only $A = aI$. Now $\det(aI) = a^3$, and in $\mathbb{F}_3$ every $a$ has $a^3 = a$ ($1^3 = 1$, $2^3 = 8 = 2$). So $\det(aI) = 1$ only for $a = 1$, and the centre of $SL_3(\mathbb{F}_3)$ is $\lbrace I \rbrace$.

**Prompt.** In both cases, which matrices commute with the elementary transvections $E_{ij}(1)$? Which of those lie in the group, and what decides how many? Predict the order of the centre of $SL_2(\mathbb{F}_5)$ and of $SL_3(\mathbb{F}_7)$.

<details>
<summary>What the two cases share</summary>

In both cases the matrices that commute with every $E_{ij}(1)$ are the scalar matrices, and these transvections lie in the group. So the centre consists of the scalar matrices $aI$ in the group, that is, those with $\det(aI) = a^n = 1$: the centre is the group of $n$-th roots of $1$ in the field, written as scalar matrices. Both elements of $\mathbb{F}_3^\ast$ are square roots of $1$, but only $1$ is a cube root of $1$, which is why the first centre has order $2$ and the second is trivial.

In $\mathbb{F}_5$ the square roots of $1$ are $1$ and $4$, so the centre of $SL_2(\mathbb{F}_5)$ has order $2$. In $\mathbb{F}_7$ the cube roots of $1$ are $1$, $2$ and $4$ ($2^3 = 8 = 1$ and $4^3 = 64 = 1$), so the centre of $SL_3(\mathbb{F}_7)$ has order $3$. The general count is $\gcd(n, q - 1)$: here $\gcd(2, 2) = 2$, $\gcd(3, 2) = 1$, $\gcd(2, 4) = 2$ and $\gcd(3, 6) = 3$.

Dividing out the centre gives a group of order $24/2 = 12$ in Case 1 and leaves $SL_3(\mathbb{F}_3)$ as it was in Case 2. Those quotients are the projective special linear groups of this lesson.

</details>

## Statements

<!-- unit: kind=theorem id=grp.linear.centraliser-of-elementary-matrices check=attacked -->
**Lemma (what commutes with the elementary transvections).** Let $n \ge 2$. An $n \times n$ matrix $A$ over $F$, invertible or not, that commutes with $E_{ij}(1)$ for every ordered pair $i \ne j$ is a scalar matrix. Consequently the $n \times n$ matrices over $F$ that commute with every element of $SL_n(F)$ are exactly the scalar matrices.

<!-- unit: kind=theorem id=grp.linear.centre-of-gl check=attacked -->
**Theorem (the centres of $GL_n$ and $SL_n$).** Let $n \ge 1$.

1. $Z(GL_n(F)) = \lbrace aI : a \in F^\ast \rbrace$, the group of non-zero scalar matrices. The map $aI \mapsto a$ is an isomorphism from it to $F^\ast$.
2. $Z(SL_n(F)) = \lbrace aI : a \in F,\ a^n = 1 \rbrace = Z(GL_n(F)) \cap SL_n(F)$.
3. Over $\mathbb{F}_q$, $Z(SL_n(\mathbb{F}_q))$ is cyclic of order $\gcd(n, q - 1)$.

For $n = 1$ there is nothing to prove: $GL_1(F) = F^\ast$ is abelian and every $1 \times 1$ matrix is scalar, and $SL_1(F) = \lbrace 1 \rbrace$.

<!-- unit: kind=theorem id=grp.linear.kernel-on-lines check=attacked -->
**Theorem (the matrices that fix every line).** Let $P^{n-1}(F)$ be the set of one-dimensional subspaces of $F^n$, called *points*; the point spanned by a non-zero vector $v$ is written $\langle v \rangle$. The rule $g \cdot \langle v \rangle = \langle gv \rangle$ is an action of $GL_n(F)$ on $P^{n-1}(F)$, and a matrix $g \in GL_n(F)$ fixes every point if and only if $g$ is scalar. So the kernel of the action is $Z(GL_n(F))$, and $PGL_n(F)$, defined below, acts faithfully on $P^{n-1}(F)$ by $gZ \cdot \langle v \rangle = \langle gv \rangle$.

The action on points is studied in its own right in [[grp.linear.projective-space-action]]; here only its kernel is needed.

<!-- unit: kind=definition id=grp.linear.projective-groups check=attacked -->
**Definition (the projective general and special linear groups).** Let $n \ge 1$ and write $Z = Z(GL_n(F))$. The *projective general linear group* and the *projective special linear group* are the quotient groups

$$PGL_n(F) = GL_n(F) / Z(GL_n(F)), \qquad PSL_n(F) = SL_n(F) / Z(SL_n(F)).$$

They are groups because a centre is a normal subgroup ([[grp.cosets.centre]], [[grp.cosets.quotient-group]]). By [[grp.linear.centre-of-gl]], $PGL_n(F)$ is $GL_n(F)$ with matrices identified when they differ by a non-zero scalar factor, and $PSL_n(F)$ is $SL_n(F)$ with matrices identified when they differ by a factor $a$ with $a^n = 1$. Write $\pi : GL_n(F) \to PGL_n(F)$, $g \mapsto gZ$, for the quotient map.

*Orders.* Over $\mathbb{F}_q$, Lagrange's theorem ([[grp.cosets.lagrange]]) and the orders of the two centres give

$$|PGL_n(\mathbb{F}_q)| = \frac{|GL_n(\mathbb{F}_q)|}{q - 1} = |SL_n(\mathbb{F}_q)|, \qquad |PSL_n(\mathbb{F}_q)| = \frac{|SL_n(\mathbb{F}_q)|}{\gcd(n, q - 1)},$$

the equality $|GL_n(\mathbb{F}_q)|/(q-1) = |SL_n(\mathbb{F}_q)|$ being [[grp.linear.order-of-sl]]. For $n = 1$ both groups are trivial.

<!-- unit: kind=theorem id=grp.linear.psl-inside-pgl check=attacked -->
**Theorem ($PSL_n$ inside $PGL_n$).** Let $n \ge 1$, $Z = Z(GL_n(F))$, and $\pi$ the quotient map onto $PGL_n(F)$. Write $(F^\ast)^n = \lbrace a^n : a \in F^\ast \rbrace$, a subgroup of $F^\ast$.

1. The restriction of $\pi$ to $SL_n(F)$ is a homomorphism with kernel $Z(SL_n(F))$. So its image $\pi(SL_n(F)) = SL_n(F)Z/Z$ is isomorphic to $PSL_n(F)$. Strictly, $PSL_n(F)$ is not a subset of $PGL_n(F)$: its elements are cosets of $Z(SL_n(F))$, not of $Z$. Through this isomorphism it is identified with the subgroup $\pi(SL_n(F))$ of $PGL_n(F)$.
2. $\pi(SL_n(F))$ is a normal subgroup of $PGL_n(F)$, and $PGL_n(F)/\pi(SL_n(F)) \cong F^\ast/(F^\ast)^n$.
3. Hence $\pi(SL_n(F)) = PGL_n(F)$ exactly when every element of $F^\ast$ is an $n$-th power.
4. Over $\mathbb{F}_q$, the index of $\pi(SL_n(\mathbb{F}_q))$ in $PGL_n(\mathbb{F}_q)$ is $\gcd(n, q - 1)$.

<!-- unit: kind=theorem id=grp.linear.projective-groups-centreless check=attacked -->
**Theorem (the projective groups have trivial centre).** Let $n \ge 2$. Then $Z(PGL_n(F))$ and $Z(PSL_n(F))$ are trivial. Both follow from:

$(\ast)$ if $g \in GL_n(F)$ and, for every $h \in SL_n(F)$, the commutator $g h g^{-1} h^{-1}$ is a scalar matrix, then $g$ is a scalar matrix.

For $n = 1$ the two groups are trivial, so the conclusion holds then too.

## Proofs

<!-- unit: kind=proof id=grp.linear.centraliser-of-elementary-matrices.proof-compare-entries of=grp.linear.centraliser-of-elementary-matrices check=attacked -->
**Proof of the lemma.**

*Idea.* Commuting with $I + e_{ij}$ is commuting with $e_{ij}$, and the two products $A e_{ij}$ and $e_{ij} A$ copy one column and one row of $A$ into different places; comparing them kills a column, a row, and makes two diagonal entries equal.

Let $A = (a_{kl})$ and fix $i \ne j$. Since $A E_{ij}(1) = A + A e_{ij}$ and $E_{ij}(1) A = A + e_{ij} A$, the matrix $A$ commutes with $E_{ij}(1)$ exactly when $A e_{ij} = e_{ij} A$. By the rule for matrix products, the entry of $A e_{ij}$ in position $(k, l)$ is $a_{ki}$ if $l = j$ and $0$ otherwise, and the entry of $e_{ij} A$ in position $(k, l)$ is $a_{jl}$ if $k = i$ and $0$ otherwise. Comparing:

- in position $(k, j)$ with $k \ne i$: $a_{ki} = 0$;
- in position $(i, l)$ with $l \ne j$: $0 = a_{jl}$;
- in position $(i, j)$: $a_{ii} = a_{jj}$;
- every other position holds $0$ in both.

Now let $k \ne l$. Choose $i = l$ and any $j \ne i$ (possible since $n \ge 2$); the first item gives $a_{kl} = 0$. So every off-diagonal entry of $A$ vanishes. The third item, for every pair $i \ne j$, makes all diagonal entries equal, say to $a$. So $A = aI$.

For the consequence: each $E_{ij}(1)$ is triangular with every diagonal entry $1$, so its determinant is $1$ and it lies in $SL_n(F)$. A matrix commuting with every element of $SL_n(F)$ commutes in particular with every $E_{ij}(1)$, so it is scalar. Conversely $(aI)g = ag = g(aI)$ for every matrix $g$. $\blacksquare$

*Uses.* Matrix multiplication; the determinant of a triangular matrix.
*Packaging.* Direct: a comparison of entries.

<!-- unit: kind=proof id=grp.linear.centre-of-gl.proof-commute-with-elementary-matrices of=grp.linear.centre-of-gl check=attacked -->
**Proof A of the theorem on centres: commute with the elementary transvections.**

*Idea.* A central element of $GL_n(F)$ or of $SL_n(F)$ commutes with the elementary transvections, which lie in both groups, so it is scalar by the lemma; the rest is to decide which scalars are in each group.

The case $n = 1$ was dealt with in the statement; let $n \ge 2$. Let $z$ lie in $Z(GL_n(F))$ or in $Z(SL_n(F))$. Every $E_{ij}(1)$ lies in $SL_n(F) \subseteq GL_n(F)$, as shown in the proof of the lemma, so $z$ commutes with every $E_{ij}(1)$, and by [[grp.linear.centraliser-of-elementary-matrices]] $z = aI$ for some $a \in F$. Conversely a scalar matrix commutes with every matrix. So each centre is the set of scalar matrices that belong to the group. The matrix $aI$ is invertible exactly when $a \ne 0$, which gives statement 1; and $(aI)(bI) = (ab)I$, so $aI \mapsto a$ is an isomorphism onto $F^\ast$. The matrix $aI$ lies in $SL_n(F)$ exactly when $\det(aI) = a^n = 1$, which gives the first equality of statement 2; the second holds because both sides are the set of non-zero scalar matrices of determinant $1$.

*Statement 3.* Let $\mu = \lbrace a \in \mathbb{F}_q^\ast : a^n = 1 \rbrace$. Then $aI \mapsto a$ is an isomorphism from $Z(SL_n(\mathbb{F}_q))$ onto $\mu$. The group $\mathbb{F}_q^\ast$ is cyclic of order $q - 1$, because a finite subgroup of the multiplicative group of a field is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]). Let $\gamma$ generate it, and write $q - 1 = dm$ and $n = dn'$ with $d = \gcd(n, q - 1)$, so that $\gcd(m, n') = 1$. For $0 \le j < q - 1$, $(\gamma^j)^n = 1$ exactly when $q - 1$ divides $jn$, that is, when $dm$ divides $jdn'$, that is, when $m$ divides $jn'$, and since $m$ and $n'$ are coprime, when $m$ divides $j$. So $\mu = \lbrace \gamma^0, \gamma^m, \gamma^{2m}, \dots, \gamma^{(d-1)m} \rbrace$, which has $d$ elements and is generated by $\gamma^m$. So $Z(SL_n(\mathbb{F}_q))$ is cyclic of order $d$. $\blacksquare$

*Uses.* [[grp.linear.centraliser-of-elementary-matrices]], [[grp.cosets.centre]], and for statement 3 [[grp.abelian.finite-subgroup-of-field-cyclic]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.centre-of-gl.proof-a-central-matrix-preserves-every-line of=grp.linear.centre-of-gl check=attacked -->
**Proof B of the theorem on centres: a central matrix fixes every line.**

*Idea.* Every line is the set of fixed vectors of some element of $SL_n(F)$. A matrix that commutes with that element carries its fixed vectors to fixed vectors, so a matrix commuting with all of $SL_n(F)$ carries every line into itself, and a matrix that fixes every line is scalar.

Let $n \ge 2$ and let $z \in GL_n(F)$ commute with every element of $SL_n(F)$; this covers $z \in Z(GL_n(F))$ and $z \in Z(SL_n(F))$. Let $L = \langle v \rangle$ be any point. Extend $v$ to a basis $v_1 = v, v_2, \dots, v_n$ of $F^n$ and let $g$ be the linear map with $g v_1 = v_1$ and $g v_k = v_k + v_{k-1}$ for $2 \le k \le n$. In the basis $v_1, \dots, v_n$ the matrix of $g$ is upper triangular with every diagonal entry $1$, so $\det g = 1$ (the determinant does not depend on the basis) and $g \in SL_n(F)$. A vector $x = \sum_k c_k v_k$ satisfies $gx = x$ exactly when $\sum_{k \ge 2} c_k v_{k-1} = 0$, that is, when $c_2 = \dots = c_n = 0$, because $v_1, \dots, v_{n-1}$ are linearly independent. So the set of vectors fixed by $g$ is exactly $L$.

If $x \in L$ then $g(zx) = z(gx) = zx$, because $z$ commutes with $g$; so $zx \in L$. Thus $zL \subseteq L$, and since $z$ is injective, $zL$ is a line, so $zL = L$. As $L$ was any point, $z$ fixes every point of $P^{n-1}(F)$, and by [[grp.linear.kernel-on-lines]] $z$ is a scalar matrix. From here the proof ends as Proof A does: each centre is the set of scalar matrices in the group, and statement 3 is the count of $n$-th roots of $1$ given there. $\blacksquare$

*Uses.* [[grp.linear.kernel-on-lines]], only its statement that a matrix fixing every point is scalar, whose proof does not use this theorem; the determinant of a triangular matrix; for statement 3, the count in Proof A.
*Packaging.* Direct.

**Comparing the two proofs.** They differ in idea. Proof A is a computation with $n(n-1)$ particular matrices and needs nothing but matrix multiplication. For statements 1 and 2 it works over any commutative ring $R$ in place of $F$, with "non-zero" replaced by "a unit" and $F^\ast$ by the group $R^\ast$ of units (statement 3 has no analogue there). It also shows that a small explicit set of elements already has only scalars in its centraliser. Proof B uses no coordinates beyond the choice of $g$: it says that whatever commutes with $SL_n(F)$ must carry each line to itself, and then applies the fact that a matrix fixing every line is scalar. That fact is also what makes $PGL_n(F)$ act faithfully on points, so Proof B ties the centre to the geometry that the later lessons use; it needs a field, since it argues with lines and dimension. The same two ideas appear again in the two proofs that the projective groups have trivial centre.

<!-- unit: kind=proof id=grp.linear.kernel-on-lines.proof-eigenvectors-with-different-eigenvalues-add-badly of=grp.linear.kernel-on-lines check=attacked -->
**Proof that only scalar matrices fix every line.**

*Idea.* If $g$ fixes every line, every non-zero vector is an eigenvector of $g$. If two independent vectors $u$ and $v$ had different eigenvalues, then $u + v$ could not be an eigenvector.

*The action.* For $g \in GL_n(F)$ and $v \ne 0$, $gv \ne 0$ because $g$ is injective, and $\langle g(cv) \rangle = \langle c\,gv \rangle = \langle gv \rangle$ for $c \in F^\ast$; so $\langle gv \rangle$ depends only on the point $\langle v \rangle$, not on the vector chosen to span it. Also $I \cdot \langle v \rangle = \langle v \rangle$ and $(gh) \cdot \langle v \rangle = \langle ghv \rangle = g \cdot (h \cdot \langle v \rangle)$. So the rule is an action ([[grp.actions.action]]).

*Scalars fix every point.* $aI \cdot \langle v \rangle = \langle av \rangle = \langle v \rangle$ for $a \ne 0$.

*A matrix fixing every point is scalar.* Let $g$ fix every point. For each $v \ne 0$, $gv \in \langle v \rangle$, so $gv = \lambda_v v$ for some $\lambda_v \in F$. If $n = 1$ then $g$ is a $1 \times 1$ matrix, hence scalar. Let $n \ge 2$ and let $u, v$ be linearly independent. Then $u + v \ne 0$, and

$$\lambda_{u+v}(u + v) = g(u + v) = gu + gv = \lambda_u u + \lambda_v v ,$$

so $(\lambda_{u+v} - \lambda_u)u + (\lambda_{u+v} - \lambda_v)v = 0$, and by linear independence $\lambda_u = \lambda_{u+v} = \lambda_v$. If instead $v = cu$ with $c \ne 0$, then $gv = c\,gu = c\lambda_u u = \lambda_u v$, so again $\lambda_v = \lambda_u$. So all the $\lambda_v$ equal one value $\lambda$, and $g e_k = \lambda e_k$ for every $k$, that is, $g = \lambda I$.

*The kernel and the faithful action.* The kernel of the action is therefore the group of non-zero scalar matrices, which is $Z(GL_n(F))$ by [[grp.linear.centre-of-gl]]. An action of a group with kernel $K$ gives an action of the quotient by $K$, by $gK \cdot x = g \cdot x$, well defined because the elements of $K$ fix every point, and faithful because $gK$ fixes every point only when $g \in K$ ([[grp.actions.kernel-of-action]]). With $K = Z$ this is the faithful action of $PGL_n(F)$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.kernel-of-action]], and for the last paragraph only [[grp.linear.centre-of-gl]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.psl-inside-pgl.proof-determinant-modulo-nth-powers of=grp.linear.psl-inside-pgl check=attacked -->
**Proof of the theorem on $PSL_n$ inside $PGL_n$: the determinant modulo $n$-th powers.**

*Idea.* The determinant of a scalar matrix $aI$ is $a^n$, so the determinant is well defined on $PGL_n(F)$ once values are taken modulo $n$-th powers; the kernel of that map is the image of $SL_n(F)$.

*Statement 1.* The restriction of $\pi$ to $SL_n(F)$ is the composite of the inclusion of $SL_n(F)$ in $GL_n(F)$ and the quotient map, so it is a homomorphism. Its kernel is $SL_n(F) \cap Z$, which is $Z(SL_n(F))$ by statement 2 of [[grp.linear.centre-of-gl]]. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) its image is isomorphic to $SL_n(F)/Z(SL_n(F)) = PSL_n(F)$. The image consists of the cosets $sZ$ with $s \in SL_n(F)$, which is $SL_n(F)Z/Z$.

*Statement 2.* Let $\delta : GL_n(F) \to F^\ast/(F^\ast)^n$ send $g$ to the coset $\det(g)\,(F^\ast)^n$. It is a homomorphism, being the determinant (a homomorphism) followed by the quotient map of the abelian group $F^\ast$. It is surjective, because the determinant is surjective onto $F^\ast$ ([[grp.linear.sl-normal-in-gl]]). Its kernel contains $Z$, since $\det(aI) = a^n \in (F^\ast)^n$. So $\delta$ induces a homomorphism

$$\bar\delta : PGL_n(F) \to F^\ast/(F^\ast)^n, \qquad \bar\delta(gZ) = \det(g)\,(F^\ast)^n ,$$

by the universal property of the quotient ([[grp.homs.quotient-universal-property]]); directly, if $gZ = g'Z$ then $g' = ag$ with $a \in F^\ast$ and $\det g' = a^n \det g$, which lies in the same coset of $(F^\ast)^n$. The map $\bar\delta$ is surjective because $\delta$ is.

Its kernel is $\pi(SL_n(F))$. If $s \in SL_n(F)$ then $\bar\delta(sZ) = 1 \cdot (F^\ast)^n$, the identity. Conversely, if $\bar\delta(gZ)$ is the identity then $\det g = c^n$ for some $c \in F^\ast$; put $s = c^{-1} g$. Then $\det s = c^{-n} \det g = 1$, so $s \in SL_n(F)$, and $gZ = (cI)sZ = sZ$ because $cI \in Z$. So $gZ \in \pi(SL_n(F))$.

A kernel is normal ([[grp.homs.kernel-normal]]), so $\pi(SL_n(F)) \trianglelefteq PGL_n(F)$, and the first isomorphism theorem gives $PGL_n(F)/\pi(SL_n(F)) \cong F^\ast/(F^\ast)^n$.

*Statement 3.* The quotient is trivial exactly when $(F^\ast)^n = F^\ast$.

*Statement 4.* The map $a \mapsto a^n$ is a homomorphism from the abelian group $\mathbb{F}_q^\ast$ to itself, with image $(\mathbb{F}_q^\ast)^n$ and kernel the group $\mu$ of $n$-th roots of $1$, which has $d$ elements by Proof A of [[grp.linear.centre-of-gl]]. By the first isomorphism theorem $|(\mathbb{F}_q^\ast)^n| = (q-1)/d$, so the quotient $\mathbb{F}_q^\ast/(\mathbb{F}_q^\ast)^n$ has order $d$. As a check, the orders in [[grp.linear.projective-groups]] give the same index: $|PGL_n(\mathbb{F}_q)| / |PSL_n(\mathbb{F}_q)| = |SL_n(\mathbb{F}_q)| \big/ \bigl(|SL_n(\mathbb{F}_q)|/d\bigr) = d$. $\blacksquare$

*Uses.* [[grp.linear.centre-of-gl]], [[grp.linear.sl-normal-in-gl]], [[grp.homs.first-isomorphism]], [[grp.homs.kernel-normal]], [[grp.homs.quotient-universal-property]].
*Packaging.* Direct: a homomorphism is built and its kernel computed.

No proof by a different idea is given here. A route through the second and third isomorphism theorems (first $SL_n(F)Z/Z \cong SL_n(F)/(SL_n(F) \cap Z)$, then $GL_n(F)/SL_n(F)Z$ via the determinant) reaches the same statements with the same map, so by the standard of this library it is the same idea in other packaging.

<!-- unit: kind=proof id=grp.linear.projective-groups-centreless.proof-a-scalar-multiple-of-a-unipotent-matrix of=grp.linear.projective-groups-centreless check=attacked -->
**Proof A that the projective groups have trivial centre: a scalar multiple of a transvection.**

*Idea.* If $g$ commutes with a transvection $x$ up to a scalar $c$, then $cx$ is conjugate to $x$. But $x$ has only the eigenvalue $1$ and $cx$ only the eigenvalue $c$, so $c = 1$: $g$ commutes with $x$ exactly, and the lemma applies.

*Proof of $(\ast)$.* Let $g$ be as in $(\ast)$ and let $x = E_{ij}(1)$ with $i \ne j$, which lies in $SL_n(F)$. By hypothesis $g x g^{-1} x^{-1} = cI$ for some $c \in F^\ast$, so $g x g^{-1} = cx$. Conjugate matrices have the same characteristic polynomial. The matrix $x$ is triangular with every diagonal entry $1$, so its characteristic polynomial is $(t - 1)^n$; the matrix $cx$ is triangular with every diagonal entry $c$, so its characteristic polynomial is $(t - c)^n$. Hence $(t - c)^n = (t - 1)^n$, and putting $t = 1$ gives $(1 - c)^n = 0$; in a field this forces $c = 1$. So $g$ commutes with $x$. As $i \ne j$ were arbitrary, $g$ commutes with every $E_{ij}(1)$, and by [[grp.linear.centraliser-of-elementary-matrices]] $g$ is scalar.

*From $(\ast)$ to the theorem.* Let $gZ \in Z(PGL_n(F))$. For every $h \in GL_n(F)$, $gZ$ commutes with $hZ$, so $g h g^{-1} h^{-1} \in Z$, a scalar matrix; in particular this holds for every $h \in SL_n(F)$. By $(\ast)$, $g \in Z$, so $gZ$ is the identity of $PGL_n(F)$. Next let $s\,Z(SL_n(F))$ be central in $PSL_n(F)$, with $s \in SL_n(F)$. For every $h \in SL_n(F)$, $s h s^{-1} h^{-1} \in Z(SL_n(F))$, which consists of scalar matrices. By $(\ast)$, $s$ is scalar; being in $SL_n(F)$, it lies in $Z(SL_n(F))$ by [[grp.linear.centre-of-gl]], so $s\,Z(SL_n(F))$ is the identity of $PSL_n(F)$. $\blacksquare$

*Uses.* [[grp.linear.centraliser-of-elementary-matrices]], [[grp.linear.centre-of-gl]]; that conjugate matrices have the same characteristic polynomial.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.projective-groups-centreless.proof-move-a-point-off-its-image of=grp.linear.projective-groups-centreless check=attacked -->
**Proof B that the projective groups have trivial centre: a central element cannot move a point.**

*Idea.* Under the hypothesis of $(\ast)$, $g$ and every $h \in SL_n(F)$ commute as maps of points. If $g$ moved a point $\langle u \rangle$ to $\langle v \rangle$, a transvection that fixes $\langle u \rangle$ but moves $\langle v \rangle$ would tell $gh$ and $hg$ apart.

*Proof of $(\ast)$.* Let $g$ be as in $(\ast)$. For each $h \in SL_n(F)$ we have $gh = c\,hg$ for a non-zero scalar $c$, and scalar matrices fix every point ([[grp.linear.kernel-on-lines]]), so $gh$ and $hg$ have the same effect on every point of $P^{n-1}(F)$. Suppose $g$ moves some point: $g \cdot \langle u \rangle = \langle v \rangle$ with $\langle v \rangle \ne \langle u \rangle$, where $v = gu$. Then $u$ and $v$ are linearly independent, and since $n \ge 2$ they extend to a basis $u, v, w_3, \dots, w_n$ of $F^n$. Let $h$ be the linear map with $hu = u$, $hv = v + u$ and $hw_k = w_k$. In this basis its matrix is $E_{12}(1)$, of determinant $1$, so $h \in SL_n(F)$. Now

$$(gh) \cdot \langle u \rangle = g \cdot \langle u \rangle = \langle v \rangle, \qquad (hg) \cdot \langle u \rangle = h \cdot \langle v \rangle = \langle v + u \rangle ,$$

and $\langle v + u \rangle \ne \langle v \rangle$, because $v + u = cv$ would make $u = (c - 1)v$, contradicting independence. This contradicts the fact that $gh$ and $hg$ act alike. So $g$ fixes every point, and by [[grp.linear.kernel-on-lines]] it is scalar.

*From $(\ast)$ to the theorem.* As in Proof A. $\blacksquare$

*Uses.* [[grp.linear.kernel-on-lines]], [[grp.linear.centre-of-gl]] (through the last step of Proof A).
*Packaging.* Contradiction, inside a direct proof.

**Comparing the two proofs.** Proof A is algebraic: it turns "commutes up to a scalar" into "commutes" with an eigenvalue argument, then reuses the computation of the lemma. Proof B is geometric and uses only that the group acts faithfully on points and that the elements fixing one point can move any other point. That second argument has nothing to do with matrices: a group acting faithfully on a set in which, for any two distinct points $x$ and $y$, some element fixes $x$ and moves $y$, has trivial centre. So Proof B is the one that generalises, for instance to permutation groups ([[grp.linear.sl-two-transitive-on-points]] gives the hypothesis for $PSL_n(F)$ in a stronger form). Proof A shows something Proof B hides: an element of $PGL_n(F)$ that commutes with the image of a single transvection $E_{ij}(1)$ already commutes with it before the scalars are divided out.

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-centres-of-small-special-linear-groups check=attacked,script -->
**Example (centres of some special linear groups).** By [[grp.linear.centre-of-gl]] the centre of $SL_n(\mathbb{F}_q)$ is the group of $aI$ with $a^n = 1$, of order $\gcd(n, q - 1)$.

| Group | $\gcd(n, q - 1)$ | Centre |
|---|---|---|
| $SL_2(\mathbb{F}_5)$ | $\gcd(2, 4) = 2$ | $I, 4I$ |
| $SL_3(\mathbb{F}_4)$ | $\gcd(3, 3) = 3$ | $I, wI, w^2 I$ |
| $SL_3(\mathbb{F}_7)$ | $\gcd(3, 6) = 3$ | $I, 2I, 4I$ |
| $SL_4(\mathbb{F}_5)$ | $\gcd(4, 4) = 4$ | $I, 2I, 3I, 4I$ |
| $SL_4(\mathbb{F}_3)$ | $\gcd(4, 2) = 2$ | $I, 2I$ |
| $SL_6(\mathbb{F}_7)$ | $\gcd(6, 6) = 6$ | $aI$ for all six $a \in \mathbb{F}_7^\ast$ |

When $n$ divides $q - 1$ the centre has order $n$, and every element of $\mathbb{F}_q^\ast$ whose order divides $n$ appears; in $SL_3(\mathbb{F}_4)$, for instance, $w^3 = w \cdot w^2 = w(w + 1) = w^2 + w = 1$.

<!-- unit: kind=example id=grp.linear.eg-orders-of-small-projective-groups check=attacked,script -->
**Example (orders of small projective groups).** For $n = 2$ the formulas in [[grp.linear.projective-groups]] give $|PGL_2(\mathbb{F}_q)| = (q^2 - 1)(q^2 - q)/(q - 1) = q(q^2 - 1)$ and $|PSL_2(\mathbb{F}_q)| = q(q^2 - 1)/\gcd(2, q - 1)$:

| $q$ | $2$ | $3$ | $4$ | $5$ | $7$ | $8$ | $9$ | $11$ |
|---|---|---|---|---|---|---|---|---|
| order of $PGL_2(\mathbb{F}_q)$ | $6$ | $24$ | $60$ | $120$ | $336$ | $504$ | $720$ | $1320$ |
| order of $PSL_2(\mathbb{F}_q)$ | $6$ | $12$ | $60$ | $60$ | $168$ | $504$ | $360$ | $660$ |

For $q$ even the two groups have the same order, and by [[grp.linear.psl-inside-pgl]] they coincide. Also $|PSL_3(\mathbb{F}_2)| = |PGL_3(\mathbb{F}_2)| = |GL_3(\mathbb{F}_2)| = 168$, since $\mathbb{F}_2^\ast$ is trivial. The repeated orders $60$ and $168$ are not accidents; they are explained in [[grp.linear.exceptional-isomorphisms]].

<!-- unit: kind=example id=grp.linear.eg-real-and-complex-projective-groups check=attacked -->
**Example (real and complex projective groups).** By [[grp.linear.psl-inside-pgl]], $PGL_n(F)/\pi(SL_n(F)) \cong F^\ast/(F^\ast)^n$.

- $F = \mathbb{R}$, $n = 2$. The squares in $\mathbb{R}^\ast$ are the positive reals, so the quotient has order $2$: the coset $gZ$ lies in $\pi(SL_2(\mathbb{R}))$ exactly when $\det g > 0$, and $\pi(\mathrm{diag}(-1, 1))$ lies in the other coset. Here $Z(SL_2(\mathbb{R})) = \lbrace I, -I \rbrace$.
- $F = \mathbb{C}$, any $n$. Every complex number is an $n$-th power (write it as $re^{i\theta}$ and take $r^{1/n}e^{i\theta/n}$), so $\pi(SL_n(\mathbb{C})) = PGL_n(\mathbb{C})$, although $Z(SL_n(\mathbb{C}))$ has order $n$.
- $F = \mathbb{R}$, $n = 3$ (or any odd $n$). The map $x \mapsto x^3$ is a bijection of $\mathbb{R}$, so every real number is a cube and $1$ is the only real cube root of $1$. So $Z(SL_3(\mathbb{R}))$ is trivial and $\pi(SL_3(\mathbb{R})) = PGL_3(\mathbb{R})$: the three groups $SL_3(\mathbb{R})$, $PSL_3(\mathbb{R})$ and $PGL_3(\mathbb{R})$ are isomorphic.

<!-- unit: kind=example id=grp.linear.eg-inner-automorphisms-of-gl check=attacked -->
**Example (inner automorphisms).** For any group $G$, conjugation $g \mapsto (x \mapsto gxg^{-1})$ is a homomorphism onto the group $\mathrm{Inn}(G)$ of inner automorphisms, with kernel $Z(G)$, so $\mathrm{Inn}(G) \cong G/Z(G)$ ([[grp.homs.inner-automorphisms]]). With the centres found here: $\mathrm{Inn}(GL_n(F)) \cong PGL_n(F)$ and $\mathrm{Inn}(SL_n(F)) \cong PSL_n(F)$.

More is true. Since $SL_n(F)$ is normal in $GL_n(F)$ ([[grp.linear.sl-normal-in-gl]]), conjugation by any $g \in GL_n(F)$ restricts to an automorphism of $SL_n(F)$. For $n \ge 2$, the elements of $GL_n(F)$ that act on $SL_n(F)$ as the identity are those commuting with every element of $SL_n(F)$, which are the non-zero scalar matrices by [[grp.linear.centraliser-of-elementary-matrices]]. So $PGL_n(F)$ is isomorphic to a group of automorphisms of $SL_n(F)$, in which the inner automorphisms form the subgroup $\pi(SL_n(F))$, of index $\gcd(n, q - 1)$ over $\mathbb{F}_q$. For example, $GL_2(\mathbb{F}_3)$ induces $24$ distinct automorphisms of $SL_2(\mathbb{F}_3)$, of which $12$ are inner.

<!-- unit: kind=example id=grp.linear.eg-diagonal-matrices-not-central check=attacked -->
**Non-example (diagonal matrices commute with each other but are not central).** Let $n \ge 2$ and $|F| \ge 3$. The group $T_n(F)$ is abelian, since diagonal matrices multiply entry by entry. But a diagonal matrix that is not scalar is not central: if $t \in F$ with $t \ne 0, 1$, then $\mathrm{diag}(t, 1, \dots, 1)\, E_{12}(1)$ has $t$ in position $(1, 2)$, while $E_{12}(1)\, \mathrm{diag}(t, 1, \dots, 1)$ has $1$ there. More generally a diagonal matrix commutes with $E_{ij}(1)$ only if its $i$-th and $j$-th diagonal entries are equal. So an abelian subgroup need not lie in the centre, and here the centre, the scalars, is far smaller than $T_n(F)$. Over $\mathbb{F}_2$ the example is empty: $T_n(\mathbb{F}_2) = \lbrace I \rbrace$.

<!-- unit: kind=false-statement id=grp.linear.false-psl-equals-pgl check=attacked,script -->
**False: "$PSL_n(\mathbb{F}_q) = PGL_n(\mathbb{F}_q)$, since $SL_n$ maps onto $GL_n$ modulo scalars."**

*Why it is tempting.* Up to a scalar factor, every invertible matrix looks like a matrix of determinant $1$: divide it by a suitable number. And for $q$ even and $n = 2$ the statement is true.

*Witness.* $n = 2$, $q = 3$. By the formulas in [[grp.linear.projective-groups]], $|PSL_2(\mathbb{F}_3)| = 24/2 = 12$ and $|PGL_2(\mathbb{F}_3)| = 48/2 = 24$. Concretely, $\pi(\mathrm{diag}(2, 1))$ is not in $\pi(SL_2(\mathbb{F}_3))$: every matrix $s \cdot cI$ with $s \in SL_2(\mathbb{F}_3)$ and $c \in \mathbb{F}_3^\ast$ has determinant $c^2 = 1$, while $\det \mathrm{diag}(2, 1) = 2$.

*Where the argument fails.* To rescale $g$ to determinant $1$ one divides by $c$ with $c^n = \det g$, an $n$-th root of $\det g$, and $\det g$ need not have one. The index of $\pi(SL_n(\mathbb{F}_q))$ in $PGL_n(\mathbb{F}_q)$ is $\gcd(n, q - 1)$ ([[grp.linear.psl-inside-pgl]]), so the statement holds exactly when $\gcd(n, q - 1) = 1$.

<!-- unit: kind=false-statement id=grp.linear.false-sl-isomorphic-to-pgl check=attacked,script -->
**False: "$SL_n(\mathbb{F}_q)$ and $PGL_n(\mathbb{F}_q)$ have the same order, so they are isomorphic."**

*Why it is tempting.* The orders are equal ([[grp.linear.projective-groups]]), and there is a natural homomorphism $SL_n(\mathbb{F}_q) \to PGL_n(\mathbb{F}_q)$, the restriction of $\pi$.

*Witness.* $SL_2(\mathbb{F}_3)$ and $PGL_2(\mathbb{F}_3)$, both of order $24$. The centre of $SL_2(\mathbb{F}_3)$ is $\lbrace I, -I \rbrace$ (the pair), and the centre of $PGL_2(\mathbb{F}_3)$ is trivial ([[grp.linear.projective-groups-centreless]]). An isomorphism carries the centre onto the centre, so there is none. A second invariant tells them apart as well: $SL_2(\mathbb{F}_3)$ has one element of order $2$, and $PGL_2(\mathbb{F}_3)$ has nine. Both counts rest on one consequence of the Cayley–Hamilton identity $g^2 = (\mathrm{tr}\, g)\, g - (\det g) I$ for $2 \times 2$ matrices: if $g$ is not scalar and $g^2$ is scalar, then $\mathrm{tr}\, g = 0$ (otherwise $g = (g^2 + (\det g) I)/\mathrm{tr}\, g$ would be scalar), and then $g^2 = -(\det g) I$. Conversely, a matrix of trace $0$ has $g^2 = -(\det g) I$ by the same identity.

In $SL_2(\mathbb{F}_3)$, a matrix $g \ne \pm I$ with $g^2 = I$ is not scalar (the only scalars are $\pm I$), so $I = g^2 = -(\det g) I$ and $\det g = -1 \ne 1$; only $-I$ remains. In $PGL_2(\mathbb{F}_3)$ the elements of order $2$ are the cosets $\lbrace g, -g \rbrace$ with $g$ not scalar and $g^2$ scalar, that is, by the above, with $\mathrm{tr}\, g = 0$ and $g$ invertible (an invertible scalar $aI$ has trace $2a \ne 0$ in $\mathbb{F}_3$, so such a $g$ is not scalar). A matrix of trace $0$ has rows $(a, b)$ and $(c, -a)$ and determinant $-(a^2 + bc)$. Determinant $-1$ means $a^2 + bc = 1$: for $a = 0$, $bc = 1$ has $2$ solutions, and for each of $a = \pm 1$, $bc = 0$ has $5$; that is $12$ matrices, those with $g^2 = I$. Determinant $1$ means $a^2 + bc = -1 = 2$: for $a = 0$, $bc = 2$ has $2$ solutions, and for each of $a = \pm 1$, $bc = 1$ has $2$; that is $6$ matrices, those with $g^2 = -I$. The $18$ matrices fall into $18/2 = 9$ cosets $\lbrace g, -g \rbrace$, since $-g$ also has trace $0$.

*Where the argument fails.* Equal orders do not make the natural map an isomorphism. Its kernel is $Z(SL_n(\mathbb{F}_q))$, of order $\gcd(n, q - 1)$, and when that is $1$ the map is injective between groups of the same order, hence an isomorphism. Otherwise it is not, and here no other map is either.

<!-- unit: kind=false-statement id=grp.linear.false-sl-is-psl-times-centre check=attacked,script -->
**False: "$SL_n(F)$ is isomorphic to $PSL_n(F) \times Z(SL_n(F))$."**

*Why it is tempting.* $Z(SL_n(F))$ is a normal subgroup, abelian, with quotient $PSL_n(F)$, and a central subgroup looks as though it should split off as a direct factor.

*Witness.* $SL_2(\mathbb{F}_3)$, of order $24$, against $PSL_2(\mathbb{F}_3) \times C_2$. The first has exactly one element of order $2$, namely $-I$, as shown in the previous false statement. In the second, let $y$ be the image in $PSL_2(\mathbb{F}_3)$ of the matrix with rows $(0, 2)$ and $(1, 0)$, which has determinant $1$; its square is $2I = -I$, so $y^2$ is the identity of $PSL_2(\mathbb{F}_3)$, while $y$ itself is not, the matrix not being scalar. With $c$ the generator of $C_2$, the elements $(y, 1)$, $(1, c)$ and $(y, c)$ all have order $2$; in fact $PSL_2(\mathbb{F}_3) \times C_2$ has seven elements of order $2$. The number of elements of order $2$ is preserved by isomorphisms, so the groups are not isomorphic.

*Where the argument fails.* A direct factor isomorphic to $PSL_2(\mathbb{F}_3)$ would be a subgroup of order $12$ meeting $\lbrace I, -I \rbrace$ only in $I$. A group of order $12$ has an element of order $2$: its elements that differ from their own inverse fall into pairs $\lbrace x, x^{-1} \rbrace$, so the number of elements equal to their own inverse has the same parity as $12$, that is, it is even; the identity is one of them, so there is at least one more, and it has order $2$. The only element of order $2$ in $SL_2(\mathbb{F}_3)$ is $-I$. So no such subgroup exists: the centre is not a direct factor, nor even complemented.

<!-- unit: kind=false-statement id=grp.linear.false-pgl-is-psl-times-cyclic check=attacked,script -->
**False: "$PGL_n(\mathbb{F}_q) \cong PSL_n(\mathbb{F}_q) \times C_d$, where $d = \gcd(n, q - 1)$."**

*Why it is tempting.* $\pi(SL_n(\mathbb{F}_q)) \cong PSL_n(\mathbb{F}_q)$ is normal in $PGL_n(\mathbb{F}_q)$ with quotient $\mathbb{F}_q^\ast/(\mathbb{F}_q^\ast)^n$, a cyclic group of order $d$ ([[grp.linear.psl-inside-pgl]]), and the orders agree.

*Witness.* $n = 2$, $q = 3$, $d = 2$. The centre of $PGL_2(\mathbb{F}_3)$ is trivial ([[grp.linear.projective-groups-centreless]]). In $PSL_2(\mathbb{F}_3) \times C_2$ the element $(1, c)$, with $c$ the generator of $C_2$, commutes with everything, so the centre is not trivial.

*Where the argument fails.* A normal subgroup with a cyclic quotient need not be a direct factor. In a direct product $H \times C_d$ the factor $\lbrace 1 \rbrace \times C_d$ is central, and for $n \ge 2$ the centre of $PGL_n(F)$ is trivial; so the statement fails for every $n \ge 2$ and $q$ with $d > 1$.

<!-- unit: kind=false-statement id=grp.linear.false-centre-of-sl-has-order-n check=attacked,script -->
**False: "the centre of $SL_n(\mathbb{F}_q)$ has order $n$."**

*Why it is tempting.* Over $\mathbb{C}$ the centre of $SL_n(\mathbb{C})$ is the group of $n$-th roots of unity, which has $n$ elements; and in the first examples one meets ($SL_2(\mathbb{F}_q)$ for $q$ odd) the order is indeed $n = 2$.

*Witness.* $SL_2(\mathbb{F}_2)$: here $-I = I$, and the centre is trivial. $SL_3(\mathbb{F}_3)$: the centre is trivial, as in the pair.

*Where the argument fails.* The centre is the group of $n$-th roots of $1$ in the field, and a field need not have $n$ of them. In $\mathbb{F}_q$ there are $\gcd(n, q - 1)$, because $\mathbb{F}_q^\ast$ is cyclic of order $q - 1$; in characteristic $p$, for instance, $a^p = 1$ forces $(a - 1)^p = a^p - 1 = 0$, so $a = 1$.

## Exercises

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Complete the table: for each pair $(n, q)$ give the orders of $Z(GL_n(\mathbb{F}_q))$, $Z(SL_n(\mathbb{F}_q))$, $PGL_n(\mathbb{F}_q)$ and $PSL_n(\mathbb{F}_q)$.

| $(n, q)$ | centre of $GL_n$ | centre of $SL_n$ | $PGL_n$ | $PSL_n$ |
|---|---|---|---|---|
| $(2, 2)$ | | | | |
| $(2, 3)$ | | | | |
| $(2, 4)$ | | | | |
| $(2, 5)$ | | | | |
| $(3, 2)$ | | | | |
| $(3, 3)$ | | | | |
| $(3, 4)$ | | | | |

<details>
<summary>Solution</summary>

**Answer.**

| $(n, q)$ | order of $GL_n$ | centre of $GL_n$ | centre of $SL_n$ | $PGL_n$ | $PSL_n$ |
|---|---|---|---|---|---|
| $(2, 2)$ | $6$ | $1$ | $1$ | $6$ | $6$ |
| $(2, 3)$ | $48$ | $2$ | $2$ | $24$ | $12$ |
| $(2, 4)$ | $180$ | $3$ | $1$ | $60$ | $60$ |
| $(2, 5)$ | $480$ | $4$ | $2$ | $120$ | $60$ |
| $(3, 2)$ | $168$ | $1$ | $1$ | $168$ | $168$ |
| $(3, 3)$ | $11232$ | $2$ | $1$ | $5616$ | $5616$ |
| $(3, 4)$ | $181440$ | $3$ | $3$ | $60480$ | $20160$ |

The centre of $GL_n(\mathbb{F}_q)$ has order $q - 1$ and that of $SL_n(\mathbb{F}_q)$ has order $d = \gcd(n, q - 1)$ ([[grp.linear.centre-of-gl]]). The order of $GL_n(\mathbb{F}_q)$ is $(q^n - 1)(q^n - q)\cdots(q^n - q^{n-1})$ ([[grp.linear.order-of-gl]]); for example $|GL_3(\mathbb{F}_4)| = 63 \cdot 60 \cdot 48 = 181440$. Then $|PGL_n| = |GL_n|/(q - 1)$ and $|PSL_n| = |PGL_n|/d$ ([[grp.linear.projective-groups]]). The only rows with $d > 1$ are $(2, 3)$, $(2, 5)$ and $(3, 4)$.

**Techniques.** None from the registry. Each entry is read off a formula of this lesson or of [[grp.linear.order-of-gl]].

**Where else.** The orders of the simple groups among these are listed in [[grp.linear.orders-of-simple-psl]]; the equality $60 = 60$ (for $q = 4$ and $q = 5$ in this table), and the equality $168 = 168$ of $|PSL_3(\mathbb{F}_2)|$ in this table with $|PSL_2(\mathbb{F}_7)|$ in [[grp.linear.eg-orders-of-small-projective-groups]], are explained in [[grp.linear.exceptional-isomorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.02 form=compute marking=rule level=1 check=attacked -->
**Exercise 2.** Find the centre of $SL_n(F)$, for every $n \ge 1$, when $F$ is $\mathbb{R}$, $\mathbb{C}$ and $\mathbb{Q}$.

<details>
<summary>Solution</summary>

**Answer.** For $F = \mathbb{R}$ and $F = \mathbb{Q}$: $\lbrace I \rbrace$ when $n$ is odd and $\lbrace I, -I \rbrace$ when $n$ is even. For $F = \mathbb{C}$: the $n$ matrices $\zeta I$ with $\zeta = e^{2\pi i k/n}$, $k = 0, 1, \dots, n-1$, a cyclic group of order $n$ generated by $e^{2\pi i/n} I$.

By [[grp.linear.centre-of-gl]] the centre is the set of $aI$ with $a \in F$ and $a^n = 1$. If $a$ is real and $a^n = 1$, then $|a|^n = 1$, so $|a| = 1$ and $a = \pm 1$; and $(-1)^n = 1$ exactly when $n$ is even. The rationals are real numbers, so the same holds in $\mathbb{Q}$. In $\mathbb{C}$, writing $a = re^{i\theta}$ with $r > 0$, the equation $a^n = 1$ says $r^n = 1$ and $n\theta$ is a multiple of $2\pi$, so $r = 1$ and $a$ is one of the $n$ distinct numbers $e^{2\pi i k/n}$, the $k$-th power of $e^{2\pi i/n}$.

**Techniques.** None from the registry. The theorem on centres is applied and the equation $a^n = 1$ is solved in each field.

**Where else.** The real case gives the element $-I$ of $SL_2(\mathbb{R})$ that appears in [[x.grp.linear.gl-and-sl.07]]. The finite-field analogue, where the count is $\gcd(n, q - 1)$ and not $n$, is [[grp.linear.false-centre-of-sl-has-order-n]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? Here $PSL_n(\mathbb{F}_q)$ is regarded as the subgroup $\pi(SL_n(\mathbb{F}_q))$ of $PGL_n(\mathbb{F}_q)$, as in [[grp.linear.psl-inside-pgl]].

(a) $PSL_2(\mathbb{F}_8) = PGL_2(\mathbb{F}_8)$.
(b) $PSL_3(\mathbb{F}_7) = PGL_3(\mathbb{F}_7)$.
(c) The quotient map $SL_3(\mathbb{F}_5) \to PSL_3(\mathbb{F}_5)$ is an isomorphism.
(d) $PSL_4(\mathbb{F}_5)$ has index $2$ in $PGL_4(\mathbb{F}_5)$.
(e) $SL_2(\mathbb{F}_4)$ is isomorphic to $PGL_2(\mathbb{F}_4)$.
(f) $SL_2(\mathbb{F}_5)$ is isomorphic to $PGL_2(\mathbb{F}_5)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) True. (f) False.

By [[grp.linear.psl-inside-pgl]] the index of $\pi(SL_n(\mathbb{F}_q))$ in $PGL_n(\mathbb{F}_q)$ is $d = \gcd(n, q - 1)$, and by [[grp.linear.centre-of-gl]] the kernel of $SL_n(\mathbb{F}_q) \to PSL_n(\mathbb{F}_q)$, the centre, has order $d$.

(a) $\gcd(2, 7) = 1$: index $1$. Both groups have order $504$.
(b) $\gcd(3, 6) = 3$: the index is $3$, not $1$.
(c) $\gcd(3, 4) = 1$: the kernel is trivial and the quotient map is onto, so it is an isomorphism.
(d) $\gcd(4, 4) = 4$: the index is $4$.
(e) The restriction of $\pi$ to $SL_2(\mathbb{F}_4)$ has kernel $Z(SL_2(\mathbb{F}_4))$, of order $\gcd(2, 3) = 1$, so it is injective. Both groups have order $60$, so an injective map from one to the other is a bijection, and it is an isomorphism.
(f) $Z(SL_2(\mathbb{F}_5)) = \lbrace I, -I \rbrace$ has order $2$, while $Z(PGL_2(\mathbb{F}_5))$ is trivial by [[grp.linear.projective-groups-centreless]]. An isomorphism carries the centre onto the centre, so there is none.

**Techniques.** [[tech.compare-sizes-to-force-equality]] in (e); [[tech.distinguish-by-an-invariant]] in (f).

**Where else.** Part (e) is the case $q = 4$ of the fact that $SL_2(\mathbb{F}_q) \cong PGL_2(\mathbb{F}_q)$ for every even $q$, and (f) the case $q = 5$ of its failure for every odd $q$; both are part of Exercise 15. The same comparison of centres is [[grp.linear.false-sl-isomorphic-to-pgl]] and, one lesson back, [[grp.linear.false-gl-isomorphic-to-sl-times-units]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.04 form=fill-step marking=judged level=1 check=attacked -->
**Exercise 4.** Supply the missing equation, and say why $\lambda_{u+v}$ is defined at all.

> Let $n \ge 2$ and let $g \in GL_n(F)$ fix every point of $P^{n-1}(F)$, so that for each non-zero vector $v$ there is $\lambda_v \in F$ with $gv = \lambda_v v$. Let $u, v$ be linearly independent. Then $g(u + v) = \lambda_{u+v}(u + v)$, and also $g(u + v) = gu + gv = \lambda_u u + \lambda_v v$. Subtracting, $\underline{\qquad\qquad}$. Since $u$ and $v$ are linearly independent, $\lambda_u = \lambda_{u+v} = \lambda_v$.

<details>
<summary>Solution</summary>

**Answer.** $(\lambda_{u+v} - \lambda_u)\, u + (\lambda_{u+v} - \lambda_v)\, v = 0$.

**Marking.** The equation is marked by a rule, which accepts any equation equivalent to this one by rearrangement, such as $\lambda_{u+v}(u + v) - \lambda_u u - \lambda_v v = 0$, the literal result of subtracting. The reason why $\lambda_{u+v}$ is defined is free text and is read by a person.

Linear independence then makes both coefficients zero, which is the last sentence. The number $\lambda_{u+v}$ is defined only for a non-zero vector, and $u + v \ne 0$ because $u + v = 0$ would be a non-trivial linear relation between $u$ and $v$.

**Techniques.** None from the registry. The step is the distributive law followed by a comparison of coefficients in a basis.

**Where else.** This is the central step of [[grp.linear.kernel-on-lines.proof-eigenvectors-with-different-eigenvalues-add-badly]]. The same "sum of two eigenvectors" argument shows that eigenvectors with distinct eigenvalues are linearly independent, and it reappears in [[grp.linear.fixed-points-of-mobius-maps]], where an element of $PGL_2(F)$ other than the identity is shown to fix at most two points of the projective line.

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.05 form=compute marking=judged level=2 check=attacked -->
**Exercise 5.** (a) For each of $q = 13, 9, 7, 8$, list the elements $a \in \mathbb{F}_q$ with $a^4 = 1$. For $\mathbb{F}_9$ write the elements as $x + yi$ with $x, y \in \mathbb{F}_3$ and $i^2 = -1$.
(b) Find a formula for the number of solutions of $a^n = 1$ in $\mathbb{F}_q$, and prove it.
(c) Write down the elements of the centre of $SL_4(\mathbb{F}_9)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\mathbb{F}_{13}$: $1, 5, 8, 12$. $\mathbb{F}_9$: $1, 2, i, 2i$. $\mathbb{F}_7$: $1, 6$. $\mathbb{F}_8$: $1$ only. (b) $\gcd(n, q - 1)$. (c) $I, 2I, iI, 2iI$.

**Marking.** The lists in (a), the formula in (b) and the list in (c) are marked by a rule; a list in (a) or (c) may be in any order, and in $\mathbb{F}_9$ the forms $-1$ and $-i$ of $2$ and $2i$ are accepted. The proof asked for in (b) is read by a person.

(a) In $\mathbb{F}_{13}$: $5^2 = 25 = -1$, so $5^4 = 1$, and $8 = -5$ has $8^2 = 25 = -1$ as well; with $\pm 1$ that makes four solutions, and a polynomial of degree $4$ has at most four roots in a field. In $\mathbb{F}_9$: $i^2 = -1 = 2$ gives $i^4 = 1$, and $2i = -i$ has $(2i)^4 = i^4 = 1$; with $1$ and $2 = -1$ that makes four again, and there are no more for the same reason. In $\mathbb{F}_7$: $a^6 = 1$ for every $a \ne 0$, so $a^4 = 1$ gives $a^2 = a^6 \cdot (a^4)^{-1} = 1$, so $a = \pm 1$, that is $1$ or $6$. In $\mathbb{F}_8$: $a^7 = 1$ for $a \ne 0$, so $a^4 = 1$ gives $a = a^8 \cdot (a^7)^{-1} = a^8 = (a^4)^2 = 1$.

(b) The group $\mathbb{F}_q^\ast$ is cyclic of order $q - 1$, since every finite subgroup of the multiplicative group of a field is cyclic. In a cyclic group $\langle \gamma \rangle$ of order $m$, the element $\gamma^j$ satisfies $(\gamma^j)^n = 1$ exactly when $m$ divides $jn$, that is, when $m/\gcd(n, m)$ divides $j$ (divide $m$ and $jn$ by $\gcd(n, m)$, and use that $m/\gcd(n, m)$ and $n/\gcd(n, m)$ are coprime, as in Proof A of [[grp.linear.centre-of-gl]]); there are $\gcd(n, m)$ such $j$ with $0 \le j < m$. With $m = q - 1$ this gives $\gcd(n, q - 1)$ solutions, all non-zero. The values in (a) agree: $\gcd(4, 12) = 4$, $\gcd(4, 8) = 4$, $\gcd(4, 6) = 2$, $\gcd(4, 7) = 1$.

(c) By [[grp.linear.centre-of-gl]] the centre is the set of $aI$ with $a^4 = 1$, and (a) lists those $a$ in $\mathbb{F}_9$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The same count of solutions of $x^n = e$ in a cyclic group is used in [[grp.linear.centre-of-gl.proof-commute-with-elementary-matrices]], and it is the heart of [[grp.foundations.cyclic-by-counting]] and [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** (a) Find the centraliser of $E_{12}(1)$ in $GL_2(F)$, and its order when $F = \mathbb{F}_q$.
(b) Let $n \ge 2$. For $w \in S_n$ let $P_w$ be the permutation matrix with $P_w e_j = e_{w(j)}$. Find the set of matrices in $GL_n(F)$ that commute with every $P_w$.
(c) Find the order of the set in (b) when $F = \mathbb{F}_q$, and evaluate it for $GL_3(\mathbb{F}_2)$ and $GL_3(\mathbb{F}_3)$.

<details>
<summary>Solution</summary>

**Answer.** (a) The matrices with rows $(a, b)$ and $(0, a)$ with $a \ne 0$; order $q(q - 1)$. (b) The matrices $aI + bJ$, where $J$ is the matrix with every entry $1$, $a, b \in F$, $a \ne 0$ and $a + nb \ne 0$ (with $n$ read as the element $n \cdot 1$ of $F$). (c) $(q - 1)^2$ if $p$ does not divide $n$, and $q(q - 1)$ if $p$ divides $n$; for $GL_3(\mathbb{F}_2)$ the set is $\lbrace I \rbrace$, and for $GL_3(\mathbb{F}_3)$ it has $6$ elements.

(a) The computation of $Au$ and $uA$ in the pair, which holds over any field, shows that $A$ commutes with $E_{12}(1)$ exactly when its $(2,1)$ entry is $0$ and its two diagonal entries are equal. Such a matrix has determinant $a^2$, so it is invertible exactly when $a \ne 0$: $q - 1$ choices of $a$ and $q$ of $b$.

(b) For any matrix $A = (a_{ij})$, $P_w A P_w^{-1} e_{w(j)} = P_w A e_j = P_w \sum_i a_{ij} e_i = \sum_i a_{ij} e_{w(i)}$, so the entry of $P_w A P_w^{-1}$ in position $(w(i), w(j))$ is $a_{ij}$. So $A$ commutes with every $P_w$ exactly when $a_{w(i)w(j)} = a_{ij}$ for all $w$, $i$, $j$. For any $i$ and $k$ some permutation sends $i$ to $k$, so all diagonal entries are equal, say to $s$; for any two ordered pairs $(i, j)$ and $(k, l)$ of distinct indices some permutation sends $i$ to $k$ and $j$ to $l$, so all off-diagonal entries are equal, say to $b$. Then $A = (s - b)I + bJ$; put $a = s - b$. Conversely every $aI + bJ$ satisfies the condition. It remains to see which are invertible. Add rows $2, \dots, n$ to row $1$: row $1$ becomes $a + nb$ times the row of ones. Take out the factor $a + nb$, then subtract $b$ times the new row $1$ from each other row; row $k$ becomes $a$ times the $k$-th standard row. The result is triangular with diagonal $1, a, \dots, a$, so

$$\det(aI + bJ) = (a + nb)\,a^{n-1},$$

since the determinant is linear in each row (which allows the factor $a + nb$ to be taken out of row $1$) and is unchanged by adding a multiple of one row to another. So $aI + bJ$ is invertible exactly when $a \ne 0$ and $a + nb \ne 0$.

(c) Different pairs $(a, b)$ give different matrices, since $b$ is the $(1, 2)$ entry and $a + b$ the $(1, 1)$ entry. Choose $a \ne 0$ in $q - 1$ ways. If $p$ divides $n$, then $n = 0$ in $\mathbb{F}_q$ and $a + nb = a \ne 0$ for all $q$ values of $b$. Otherwise $a + nb = 0$ for exactly one $b$, leaving $q - 1$. For $n = 3$, $q = 2$: $3 = 1$ in $\mathbb{F}_2$, so $(2 - 1)^2 = 1$, and the only element is $I$ (indeed $I + J$, with zeros on the diagonal and ones elsewhere, has determinant $(1 + 3)\cdot 1 = 0$ in $\mathbb{F}_2$). For $n = 3$, $q = 3$: $3 = 0$, so $3 \cdot 2 = 6$.

**Techniques.** None from the registry. Both centralisers are computed from the definition, entry by entry.

**Where else.** The order in (a) gives the size $|GL_2(\mathbb{F}_q)|/(q(q - 1)) = q^2 - 1$ of the conjugacy class of a transvection in [[grp.linear.conjugacy-classes-of-gl2]]. The centraliser of one diagonal matrix with pairwise distinct entries, which is $T_n(F)$, was found in [[x.grp.linear.gl-and-sl.06]]. Part (b) is a first case of a general rule: the matrices commuting with a group of permutation matrices are the combinations of the $0$-$1$ matrices of its orbits on ordered pairs of indices. $S_n$ has two such orbits, the pairs $(i, i)$ and the pairs $(i, j)$ with $i \ne j$, whose matrices are $I$ and $J - I$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.07 form=true-false marking=rule level=2 check=attacked -->
**Exercise 7.** Let $n \ge 2$, let $c$ be the $n$-cycle $(1\,2\,\cdots\,n)$, and let $P_c$ be its permutation matrix, with $P_c e_j = e_{c(j)}$. True or false, for every field $F$?

(a) A matrix in $GL_n(F)$ that commutes with every element of $T_n(F)$ is scalar.
(b) A matrix in $GL_n(F)$ that commutes with every element of $T_n(F)$ and with $P_c$ is scalar.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False; it is true for every field with at least three elements.

(a) If $|F| \ge 3$, choose $t \ne 0, 1$; then $\mathrm{diag}(t, 1, \dots, 1)$ commutes with every element of $T_n(F)$, since $T_n(F)$ is abelian, and it is not scalar. If $F = \mathbb{F}_2$, then $T_n(\mathbb{F}_2) = \lbrace I \rbrace$, and $E_{12}(1)$ commutes with $I$ without being scalar.

(b) *The witness.* $F = \mathbb{F}_2$. Again $T_n(\mathbb{F}_2) = \lbrace I \rbrace$, and $P_c$ commutes with $I$ and with itself; it is not scalar because $P_c e_1 = e_2$.

*What is true.* Let $|F| \ge 3$ and let $A = (a_{ij})$ commute with $T_n(F)$ and with $P_c$. For $D = \mathrm{diag}(d_1, \dots, d_n)$, $(AD)_{ij} = a_{ij} d_j$ and $(DA)_{ij} = d_i a_{ij}$, so $AD = DA$ says $a_{ij}(d_j - d_i) = 0$ for all $i, j$. For $i \ne j$ take $D$ with $d_i = t$, where $t \ne 0, 1$, and every other entry $1$: then $d_j - d_i = 1 - t \ne 0$, so $a_{ij} = 0$. So $A = \mathrm{diag}(a_1, \dots, a_n)$. Then $P_c A P_c^{-1} e_{c(j)} = P_c A e_j = a_j e_{c(j)}$, so $P_c A P_c^{-1}$ is diagonal with entry $a_j$ in position $c(j)$. Equality with $A$ says $a_{c(j)} = a_j$ for every $j$; since $c$ is a single cycle through all $n$ indices, all the $a_j$ are equal and $A$ is scalar.

**Techniques.** None from the registry. The centralisers are computed entry by entry.

**Where else.** The centraliser of one diagonal matrix with pairwise distinct entries, which is $T_n(F)$, was found in [[x.grp.linear.gl-and-sl.06]]. The group generated by $T_n(F)$ and the permutation matrices, the monomial matrices, is the normaliser of $T_n(F)$ for $|F| \ge 3$ ([[grp.linear.monomial-group]]); this exercise finds its centre to be the scalars. The exception $\mathbb{F}_2$ is the same one as in [[grp.linear.false-triangular-group-always-non-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.08 form=compute marking=rule level=2 check=attacked -->
**Exercise 8.** For each of $F = \mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$ and $\mathbb{F}_q$, describe the group $PGL_2(F)/\pi(SL_2(F))$: give its order, and if it is infinite say what orders its elements have.

<details>
<summary>Solution</summary>

**Answer.** $\mathbb{R}$: order $2$. $\mathbb{C}$: trivial. $\mathbb{Q}$: infinite, and every element other than the identity has order $2$. $\mathbb{F}_q$: order $2$ for $q$ odd, trivial for $q$ even.

By [[grp.linear.psl-inside-pgl]] the group is isomorphic to $F^\ast/(F^\ast)^2$.

$\mathbb{R}$: the sign map $\mathbb{R}^\ast \to \lbrace 1, -1 \rbrace$ is a surjective homomorphism whose kernel is the set of positive reals, which is the set of squares (a square of a non-zero real is positive, and a positive real is the square of its square root). So $\mathbb{R}^\ast/(\mathbb{R}^\ast)^2 \cong \lbrace 1, -1 \rbrace$.

$\mathbb{C}$: every non-zero complex number $re^{i\theta}$ is the square of $\sqrt{r}\,e^{i\theta/2}$, so the quotient is trivial.

$\mathbb{Q}$: every $a \in \mathbb{Q}^\ast$ can be written uniquely as $a = \pm \prod_p p^{e_p}$, the product over primes, with integer exponents $e_p$, all but finitely many zero. Send $a$ to its sign together with the family $(e_p \bmod 2)_p$. This is a homomorphism from $\mathbb{Q}^\ast$ onto the group of pairs (a sign, a family of elements of $\mathbb{Z}/2$ almost all zero), onto because $-1$ and each prime are sent to the corresponding generators. Its kernel is the set of positive rationals with every exponent even, which is the set of squares: such an $a$ is the square of $\prod_p p^{e_p/2}$, and a square has positive sign and even exponents. So $\mathbb{Q}^\ast/(\mathbb{Q}^\ast)^2$ is isomorphic to that group of pairs, which is infinite because there are infinitely many primes, and in which every element is its own inverse. For instance, the images in $PGL_2(\mathbb{Q})/\pi(SL_2(\mathbb{Q}))$ of $\mathrm{diag}(2, 1)$, $\mathrm{diag}(3, 1)$, $\mathrm{diag}(5, 1)$, ... are all distinct.

$\mathbb{F}_q$: the order is $\gcd(2, q - 1)$, which is $2$ for $q$ odd and $1$ for $q$ even.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** The same group $F^\ast/(F^\ast)^2$ counts the orbits of $PSL_2(F)$ on ordered triples of distinct points of the projective line ([[grp.linear.psl2-two-transitive]]). The quotient $GL_n(F)/SL_n(F) \cong F^\ast$ of [[grp.linear.sl-normal-in-gl]] was found by the same move.

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** A *hyperplane* of $F^n$ is a subspace of dimension $n - 1$. Prove that a matrix $g \in GL_n(F)$ with $gH = H$ for every hyperplane $H$ is scalar.

<details>
<summary>Solution</summary>

If $n = 1$ every matrix is scalar. Let $n \ge 2$ and let $L = \langle v \rangle$ be any point. Extend $v$ to a basis $v_1 = v, v_2, \dots, v_n$ of $F^n$, and for $k = 2, \dots, n$ let $H_k$ be the span of all the $v_j$ except $v_k$, a hyperplane containing $v$. A vector $\sum_j c_j v_j$ lies in $H_k$ exactly when $c_k = 0$, so it lies in every $H_k$ exactly when $c_2 = \cdots = c_n = 0$:

$$H_2 \cap H_3 \cap \cdots \cap H_n = L .$$

Since $g$ is a bijection of $F^n$, it carries an intersection of subsets to the intersection of their images, so $gL = gH_2 \cap \cdots \cap gH_n = H_2 \cap \cdots \cap H_n = L$. So $g$ fixes every point of $P^{n-1}(F)$, and by [[grp.linear.kernel-on-lines]] it is scalar. Conversely a non-zero scalar matrix carries every subspace to itself. $\blacksquare$

**Techniques.** [[tech.act-on-lines]].

**Where else.** The transpose-inverse map exchanges the stabilisers of lines with the stabilisers of hyperplanes ([[x.grp.linear.gl-and-sl.14]]), which gives a second proof: $g$ fixes every hyperplane exactly when $(g^{-1})^{T}$ fixes every line. Points and hyperplanes are compared as two sets on which $GL_n(F)$ acts in [[grp.linear.points-and-hyperplanes]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.10 form=compute marking=rule level=2 check=attacked -->
**Exercise 10.** (a) Let $n \ge 2$ and $|F| \ge 3$. Find the centre of $B_n(F)$, the group of invertible upper triangular matrices.
(b) Find the centres of $B_2(\mathbb{F}_2)$ and of $B_3(\mathbb{F}_2)$.

<details>
<summary>Solution</summary>

**Answer.** (a) The non-zero scalar matrices. (b) $B_2(\mathbb{F}_2) = \lbrace I, E_{12}(1) \rbrace$ is its own centre; the centre of $B_3(\mathbb{F}_2)$ is $\lbrace I, E_{13}(1) \rbrace$.

(a) Scalars commute with everything. Let $z = (z_{ij})$ be central in $B_n(F)$. It commutes with every element of $T_n(F) \subseteq B_n(F)$, so, as in Exercise 7, $z_{ij}(d_j - d_i) = 0$ for every invertible diagonal matrix $\mathrm{diag}(d_1, \dots, d_n)$; choosing $d_i = t \ne 0, 1$ and all other entries $1$ shows $z_{ij} = 0$ for $i \ne j$. So $z$ is diagonal. It also commutes with $E_{ij}(1)$ for every $i < j$, which is upper triangular, so as in the proof of [[grp.linear.centraliser-of-elementary-matrices]] the entries in position $(i, j)$ of $z e_{ij}$ and $e_{ij} z$ agree: $z_{ii} = z_{jj}$. So $z$ is scalar.

(b) Over $\mathbb{F}_2$ every diagonal entry of an invertible triangular matrix is $1$, so $B_n(\mathbb{F}_2) = U_n(\mathbb{F}_2)$. For $n = 2$ this has the two elements $I$ and $E_{12}(1)$, and a group of order $2$ is abelian. For $n = 3$, write $(a, b, c)$ for the matrix with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$. Multiplying out,

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + ab').$$

So $(a, b, c)$ commutes with $(a', b', c')$ exactly when $ab' = a'b$. For this to hold for all $a', b'$, take $(a', b') = (1, 0)$, which gives $b = 0$, and $(a', b') = (0, 1)$, which gives $a = 0$. Conversely $(0, 0, c)$ commutes with everything. The centre is $\lbrace (0, 0, 0), (0, 0, 1) \rbrace = \lbrace I, E_{13}(1) \rbrace$.

The step of (a) that fails over $\mathbb{F}_2$ is the choice of $t \ne 0, 1$: $T_n(\mathbb{F}_2)$ is trivial and imposes no condition.

**Techniques.** None from the registry. Both centres are computed entry by entry, using elements of the group that are easy to multiply by.

**Where else.** The centre of $U_n(F)$ is the set of matrices $I + a\, e_{1n}$, as part of [[grp.linear.unitriangular-group]]; for $n = 3$ this is the centre of the Heisenberg group [[grp.linear.heisenberg-group]]. Which group of order $8$ the group $B_3(\mathbb{F}_2)$ is, is settled in [[grp.linear.false-heisenberg-over-f2-is-q8]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.11 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 11.** The following argument claims to prove that $Z(SL_n(F)) = Z(GL_n(F)) \cap SL_n(F)$. The claim is true, but exactly one step of the argument is wrong. Which, and why?

> (1) Let $z \in Z(GL_n(F)) \cap SL_n(F)$.
> (2) Then $zg = gz$ for every $g \in GL_n(F)$, since $z$ is central in $GL_n(F)$.
> (3) In particular $zg = gz$ for every $g \in SL_n(F)$, since $SL_n(F) \subseteq GL_n(F)$.
> (4) As $z \in SL_n(F)$ as well, $z \in Z(SL_n(F))$. This proves $Z(GL_n(F)) \cap SL_n(F) \subseteq Z(SL_n(F))$.
> (5) Conversely, let $z \in Z(SL_n(F))$. Reading steps (2) and (3) backwards, $z$ commutes with every $g \in GL_n(F)$, so $z \in Z(GL_n(F)) \cap SL_n(F)$.
> Hence the two groups are equal.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

Step (3) passes from all of $GL_n(F)$ to the subgroup $SL_n(F)$, and that passage cannot be reversed: an element that commutes with every element of a subgroup need not commute with the elements outside it. For a general group $G$ and subgroup $H$ the inclusion $Z(H) \subseteq Z(G)$ fails; in $S_3$ with $H = \lbrace e, (1\,2) \rbrace$, $Z(H) = H$, while $Z(S_3)$ is trivial. Steps (1) to (4) are correct.

The claim is true for another reason. An element of $Z(SL_n(F))$ commutes with every $E_{ij}(1)$, since these lie in $SL_n(F)$, so for $n \ge 2$ it is scalar by [[grp.linear.centraliser-of-elementary-matrices]], and a scalar matrix commutes with every element of $GL_n(F)$. For $n = 1$ both sides are $\lbrace 1 \rbrace$. The missing inclusion needs a fact about these particular groups, not a general argument.

**Techniques.** None from the registry. Each step is tested for whether its warrant goes in the direction used.

**Where else.** Commuting with a subgroup was treated as commuting with the whole group; the same kind of unwarranted step, commuting two elements, is the flaw in [[x.grp.actions.orbit-stabiliser.10]]. The correct proof is part of [[grp.linear.centre-of-gl.proof-commute-with-elementary-matrices]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.12 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 12.** Let $n \ge 2$. The lines below, put in the right order, prove that an $n \times n$ matrix commuting with every $E_{ij}(1)$, $i \ne j$, is scalar. One line does not belong. Give the order and name the line that does not belong.

- **A.** Let $A = (a_{kl})$ be an $n \times n$ matrix with $A E_{ij}(1) = E_{ij}(1) A$ for every ordered pair $i \ne j$.
- **B.** Since $E_{ij}(1) = I + e_{ij}$, each of these equations says $A e_{ij} = e_{ij} A$.
- **C.** In the equation $A e_{ij} = e_{ij} A$ of line B, the left side has column $j$ equal to column $i$ of $A$ and every other column zero; the right side has row $i$ equal to row $j$ of $A$ and every other row zero.
- **D.** Comparing the two products in every position other than $(i, j)$ gives $a_{ki} = 0$ for $k \ne i$ and $a_{jl} = 0$ for $l \ne j$.
- **E.** With those entries zero, the only position left to compare is $(i, j)$, which gives $a_{ii} = a_{jj}$.
- **F.** As $(i, j)$ runs over all ordered pairs of distinct indices, every off-diagonal entry of $A$ is zero and all diagonal entries are equal, so $A = a_{11} I$.
- **G.** Since $A$ commutes with every $E_{ij}(1)$, it commutes with every product of them, and so with every element of $GL_n(F)$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F. Line G does not belong.

A sets up the hypothesis and B rewrites it, referring to the equations of A. C describes the two sides of the equation of B and names B, so it comes after B. D compares the two products that C describes, so it comes after C; D and E read off the comparison: D first, because E starts "with those entries zero", which are the entries D found to vanish. F collects the conditions over all pairs; it needs $n \ge 2$ so that for each off-diagonal position $(k, l)$ there is a pair $(i, j) = (l, j)$ with $j \ne l$, and D for that pair kills $a_{kl}$. Line G is not used. Its inference is invalid when $|F| \ge 3$: every product of the $E_{ij}(1)$ has determinant $1$, so these products do not make up all of $GL_n(F)$. (Over $\mathbb{F}_2$ they do, since $SL_n(\mathbb{F}_2) = GL_n(\mathbb{F}_2)$ and the transvections generate $SL_n$ ([[grp.linear.transvections-generate]]), a fact this proof does not need.) Its conclusion, that $A$ commutes with every element of $GL_n(F)$, happens to be true, but only because $A$ is scalar by F; so G cannot stand before F, and after F it adds nothing to what is to be proved.

**Techniques.** None from the registry. The proof compares entries.

**Where else.** This is [[grp.linear.centraliser-of-elementary-matrices.proof-compare-entries]]. Which matrices are products of elementary transvections is the subject of [[grp.linear.transvections-generate]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.13 form=example-hunt marking=judged level=3 check=attacked -->
**Exercise 13.** (a) Find a field $F$ and $n \ge 2$ such that $Z(SL_n(F))$ is trivial but $\pi(SL_n(F)) \ne PGL_n(F)$.
(b) Find a field $F$ and $n \ge 2$ such that $Z(SL_n(F))$ is not trivial but $\pi(SL_n(F)) = PGL_n(F)$.
(c) Show that neither can happen when $F$ is finite.

<details>
<summary>Solution</summary>

**Answer.** (a) $F = \mathbb{Q}$, $n = 3$. (b) $F = \mathbb{C}$, $n = 2$. (c) See below.

**Marking.** Many answers to (a) and (b) are correct (a second answer to (a) is given below), and the rule checks properties, not agreement with the answers above: a proposed $(F, n)$ earns the mark in (a) if $1$ is the only $n$-th root of $1$ in $F$ and some element of $F^\ast$ is not an $n$-th power, and in (b) if every element of $F^\ast$ is an $n$-th power and $F$ has an $n$-th root of $1$ other than $1$. The argument in (c) is read by a person.

Let $\rho : F^\ast \to F^\ast$ be the homomorphism $a \mapsto a^n$. By [[grp.linear.centre-of-gl]], $Z(SL_n(F))$ is isomorphic to the kernel of $\rho$, and by [[grp.linear.psl-inside-pgl]], $\pi(SL_n(F)) = PGL_n(F)$ exactly when $\rho$ is onto. So (a) asks for $\rho$ injective but not onto, and (b) for $\rho$ onto but not injective.

(a) In $\mathbb{Q}$, $a^3 = 1$ forces $a = 1$, since $x \mapsto x^3$ is strictly increasing on the reals. But $2$ is not the cube of a rational: if $(r/s)^3 = 2$ with $r/s$ in lowest terms, then $r^3 = 2s^3$, so $r$ is even, $r = 2r'$, and $s^3 = 4r'^3$ makes $s$ even, a contradiction. So $\pi(\mathrm{diag}(2, 1, 1)) \notin \pi(SL_3(\mathbb{Q}))$. Another answer: $F = \mathbb{F}_2(t)$, the field of rational functions over $\mathbb{F}_2$, with $n = 2$: there $-1 = 1$, so $a^2 = 1$ means $(a - 1)^2 = 0$ and $a = 1$, while $t$ is not a square, since $(f/g)^2 = t$ with polynomials $f, g$ would give $f^2 = t g^2$, a polynomial of even degree equal to one of odd degree.

(b) In $\mathbb{C}$, $-I \in Z(SL_2(\mathbb{C}))$, and every complex number is a square.

(c) If $F$ is finite, $\rho$ maps the finite set $F^\ast$ to itself, so it is injective if and only if it is surjective. Hence $Z(SL_n(F))$ is trivial exactly when $\pi(SL_n(F)) = PGL_n(F)$. Over $\mathbb{F}_q$ both conditions say $\gcd(n, q - 1) = 1$.

**Techniques.** [[tech.compare-sizes-to-force-equality]] in (c).

**Where else.** The power map $x \mapsto x^k$ on a finite group is a bijection when $k$ is coprime to the order, and there [[tech.bezout-on-exponents]] gives its inverse map directly, without the count. The finite case is [[grp.linear.false-psl-equals-pgl]] together with [[grp.linear.false-centre-of-sl-has-order-n]], and the real and complex cases are [[grp.linear.eg-real-and-complex-projective-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Prove that $PGL_2(\mathbb{F}_3) \cong S_4$ and $PSL_2(\mathbb{F}_3) \cong A_4$.

<details>
<summary>Solution</summary>

The set $P^1(\mathbb{F}_3)$ has $(3^2 - 1)/(3 - 1) = 4$ points, namely $\langle e_1 \rangle$, $\langle e_2 \rangle$, $\langle e_1 + e_2 \rangle$ and $\langle e_1 + 2e_2 \rangle$: each of the $8$ non-zero vectors spans a line, and each line contains $2$ of them. By [[grp.linear.kernel-on-lines]], $PGL_2(\mathbb{F}_3)$ acts faithfully on these four points. Numbering them $1, 2, 3, 4$, a faithful action is the same as an injective homomorphism $PGL_2(\mathbb{F}_3) \to S_4$ ([[grp.actions.kernel-of-action]]). Its image has $|PGL_2(\mathbb{F}_3)| = 48/2 = 24$ elements, which is $|S_4|$, so the homomorphism is onto, and $PGL_2(\mathbb{F}_3) \cong S_4$.

By [[grp.linear.psl-inside-pgl]], $PSL_2(\mathbb{F}_3)$ is isomorphic to the subgroup $\pi(SL_2(\mathbb{F}_3))$ of index $\gcd(2, 2) = 2$ in $PGL_2(\mathbb{F}_3)$. So its image $H$ in $S_4$ has order $12$ and index $2$. A subgroup of index $2$ is normal and the quotient $S_4/H$ has order $2$, so $(\sigma H)^2 = H$, that is $\sigma^2 \in H$, for every $\sigma \in S_4$. A $3$-cycle $\sigma$ has order $3$, so $\sigma = \sigma^4 = (\sigma^2)^2$ lies in $H$. So $H \cap A_4$ contains the eight $3$-cycles and the identity. It is a subgroup of $A_4$, so by Lagrange's theorem its order divides $12$; being at least $9$, it is $12$. Hence $H \cap A_4 = A_4$, and since $|H| = 12$, $H = A_4$. So $PSL_2(\mathbb{F}_3) \cong A_4$. $\blacksquare$

**Techniques.** [[tech.act-on-lines]], [[tech.identify-by-a-faithful-action-and-order]].

**Where else.** The same comparison names $PGL_2(\mathbb{F}_2) \cong S_3$ and $PGL_2(\mathbb{F}_4) \cong A_5$ in [[grp.linear.small-projective-groups-by-the-line]]. The groups $GL_2(\mathbb{F}_3)$ and $SL_2(\mathbb{F}_3)$ themselves are described in [[grp.zoo.gl2-f3]] and [[grp.linear.sl2-f3-structure]]. The count of nine elements of order $2$ in [[grp.linear.false-sl-isomorphic-to-pgl]] agrees: $S_4$ has six transpositions and three products of two disjoint transpositions.

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** For $n \ge 2$ and a prime power $q$, let $d = \gcd(n, q - 1)$ and compare the three groups $SL_n(\mathbb{F}_q)$, $PGL_n(\mathbb{F}_q)$ and $PSL_n(\mathbb{F}_q) \times C_d$, which all have the same order.

(a) List the pairs $(n, q)$ with $nq \le 12$ and find $d$ for each.
(b) Show that when $d = 1$ the three groups are isomorphic.
(c) For each pair in (a) with $d > 1$, decide which of the three groups are isomorphic.
(d) State a conjecture for all $n \ge 2$ and $q$, and say how much of it your arguments prove.

<details>
<summary>Solution</summary>

(a) The pairs and the values of $d$:

| $(n, q)$ | $(2,2)$ | $(2,3)$ | $(2,4)$ | $(2,5)$ | $(3,2)$ | $(3,3)$ | $(3,4)$ | $(4,2)$ | $(4,3)$ | $(5,2)$ | $(6,2)$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $d$ | $1$ | $2$ | $1$ | $2$ | $1$ | $1$ | $3$ | $1$ | $2$ | $1$ | $1$ |

The three groups have the same order because $|PGL_n(\mathbb{F}_q)| = |SL_n(\mathbb{F}_q)| = d\,|PSL_n(\mathbb{F}_q)|$ ([[grp.linear.projective-groups]]).

(b) If $d = 1$, the restriction of $\pi$ to $SL_n(\mathbb{F}_q)$ has trivial kernel $Z(SL_n(\mathbb{F}_q))$ and image of index $1$ ([[grp.linear.psl-inside-pgl]]), so it is an isomorphism $SL_n(\mathbb{F}_q) \cong PGL_n(\mathbb{F}_q)$. Also $PSL_n(\mathbb{F}_q) = SL_n(\mathbb{F}_q)/\lbrace I \rbrace \cong SL_n(\mathbb{F}_q)$, and $C_1$ is trivial.

(c) The pairs with $d > 1$ are $(2, 3)$, $(2, 5)$, $(3, 4)$ and $(4, 3)$, and in each the three groups are pairwise non-isomorphic.

*$PGL_n$ against the other two.* $Z(PGL_n(\mathbb{F}_q))$ is trivial ([[grp.linear.projective-groups-centreless]]). $Z(SL_n(\mathbb{F}_q))$ has order $d > 1$. The centre of $PSL_n(\mathbb{F}_q) \times C_d$ contains $\lbrace 1 \rbrace \times C_d$. An isomorphism preserves the centre, so $PGL_n(\mathbb{F}_q)$ is isomorphic to neither.

*$SL_n$ against $PSL_n \times C_d$, for $n = 2$ and $q = 3, 5$.* $SL_2(\mathbb{F}_q)$ with $q$ odd has exactly one element of order $2$, namely $-I$: a matrix $g \ne \pm I$ with $g^2 = I$ is not scalar (the only scalars $aI$ with $a^2 = 1$ are $\pm I$), so by the consequence of the Cayley–Hamilton identity used in [[grp.linear.false-sl-isomorphic-to-pgl]], $I = g^2 = -(\det g) I$, and $\det g = -1 \ne 1$. In $PSL_2(\mathbb{F}_q)$ the image $y$ of the matrix with rows $(0, -1)$ and $(1, 0)$ has order $2$, since that matrix squares to $-I$ and is not scalar. So $PSL_2(\mathbb{F}_q) \times C_2$ has at least three elements of order $2$: $(y, 1)$, $(1, c)$ and $(y, c)$.

*$SL_n$ against $PSL_n \times C_d$, for $(3, 4)$ and $(4, 3)$.* Here $SL_n(\mathbb{F}_q)$ is perfect, that is, generated by its commutators $xyx^{-1}y^{-1}$ ([[grp.linear.sl-perfect]]). A homomorphism from a perfect group to an abelian group sends every commutator to the identity, hence sends everything to the identity. But $PSL_n(\mathbb{F}_q) \times C_d$ has the projection onto $C_d$, a surjective homomorphism onto a non-trivial abelian group. So it is not perfect, and not isomorphic to $SL_n(\mathbb{F}_q)$.

(d) *Conjecture.* For $n \ge 2$, the three groups are isomorphic when $d = 1$ and pairwise non-isomorphic when $d > 1$.

*How much is proved.* Part (b) proves the first half for all $n$ and $q$. The comparison of centres proves that $PGL_n(\mathbb{F}_q)$ differs from the other two whenever $d > 1$. The perfectness argument separates $SL_n(\mathbb{F}_q)$ from $PSL_n(\mathbb{F}_q) \times C_d$ whenever $SL_n(\mathbb{F}_q)$ is perfect, which by [[grp.linear.sl-perfect]] is every case except $(2, 2)$ and $(2, 3)$; the first has $d = 1$, and the second was settled by counting elements of order $2$. So, given [[grp.linear.sl-perfect]], the conjecture holds in full.

*What else a reader might find.* The count of elements of order $2$ separates $SL_2(\mathbb{F}_q)$ from $PSL_2(\mathbb{F}_q) \times C_2$ for every odd $q$ without perfectness. A reader who tabulates element orders of $SL_2(\mathbb{F}_3)$ will find it has elements of order $4$ and $6$ but none of order $12$, and that its only subgroup of order $2$ is its centre; this is the start of [[grp.linear.sl2-f3-structure]].

**Techniques.** [[tech.tabulate-and-guess]], [[tech.distinguish-by-an-invariant]].

**Where else.** Telling groups of equal order apart by their centres and by their elements of order $2$ is also the method of [[grp.linear.false-gl-isomorphic-to-sl-times-units]] and [[grp.classification.order-8]]. Groups of equal order that are not isomorphic, among simple ones, are the subject of [[grp.linear.same-order-not-isomorphic]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.centres-and-projective-groups.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $n \ge 2$, let $(n, q)$ be neither $(2, 2)$ nor $(2, 3)$, and let $d = \gcd(n, q - 1)$.

(a) Show that every homomorphism from $PGL_n(\mathbb{F}_q)$ to an abelian group is trivial on $\pi(SL_n(\mathbb{F}_q))$.
(b) For a positive integer $m$, find the number of homomorphisms from $PGL_n(\mathbb{F}_q)$ to $C_m$.
(c) Show that the answer to (b) would be wrong for $(n, q) = (2, 2)$.

<details>
<summary>Solution</summary>

**Answer.** (b) $\gcd(d, m)$.

Write $[x, y] = xyx^{-1}y^{-1}$ for the commutator of $x$ and $y$ ([[grp.solvable.commutator]]); a group is perfect when it is generated by its commutators, that is, when it equals its derived subgroup ([[grp.solvable.derived-subgroup]]).

(a) Under the hypothesis on $(n, q)$, $SL_n(\mathbb{F}_q)$ is perfect ([[grp.linear.sl-perfect]]). Let $\varphi : PGL_n(\mathbb{F}_q) \to A$ be a homomorphism with $A$ abelian, and let $\psi = \varphi \circ \pi$ restricted to $SL_n(\mathbb{F}_q)$. For $x, y \in SL_n(\mathbb{F}_q)$, $\psi([x, y]) = \psi(x)\psi(y)\psi(x)^{-1}\psi(y)^{-1}$, which is the identity because $A$ is abelian. So $\psi$ sends every product of commutators, hence every element of $SL_n(\mathbb{F}_q)$, to the identity. That is, $\varphi$ is trivial on $\pi(SL_n(\mathbb{F}_q))$.

(b) Let $N = \pi(SL_n(\mathbb{F}_q))$, a normal subgroup, and $Q = PGL_n(\mathbb{F}_q)/N$. By (a) every homomorphism $\varphi : PGL_n(\mathbb{F}_q) \to C_m$ has $N$ in its kernel, so it factors as $\varphi = \bar\varphi \circ \kappa$ with $\kappa$ the quotient map onto $Q$ and $\bar\varphi : Q \to C_m$ a homomorphism ([[grp.homs.quotient-universal-property]]). Conversely every homomorphism $Q \to C_m$ composed with $\kappa$ is a homomorphism from $PGL_n(\mathbb{F}_q)$, and different ones give different composites because $\kappa$ is onto. So the homomorphisms $PGL_n(\mathbb{F}_q) \to C_m$ correspond one to one with the homomorphisms $Q \to C_m$.

By [[grp.linear.psl-inside-pgl]], $Q \cong \mathbb{F}_q^\ast/(\mathbb{F}_q^\ast)^n$, a quotient of the cyclic group $\mathbb{F}_q^\ast$, hence cyclic, of order $d$. Let $g$ generate $Q$. A homomorphism $Q \to C_m$ is determined by the image $x$ of $g$, which must satisfy $x^d = e$; conversely, for any $x \in C_m$ with $x^d = e$, the rule $g^k \mapsto x^k$ is well defined (if $g^k = g^l$ then $d$ divides $k - l$, so $x^k = x^l$) and is a homomorphism. The number of $x$ in the cyclic group $C_m$ with $x^d = e$ is $\gcd(d, m)$, by the count of Exercise 5(b) with $C_m$ in place of $\mathbb{F}_q^\ast$. So there are $\gcd(d, m)$ homomorphisms.

(c) For $(n, q) = (2, 2)$, $d = \gcd(2, 1) = 1$, so the formula would give one homomorphism to $C_2$. But $PGL_2(\mathbb{F}_2) = GL_2(\mathbb{F}_2)$, since $\mathbb{F}_2^\ast$ is trivial, and $GL_2(\mathbb{F}_2)$ permutes the three non-zero vectors of $\mathbb{F}_2^2$, giving an isomorphism with $S_3$ ([[grp.linear.eg-gl2-f2-is-s3]]). The sign of a permutation is a homomorphism from $S_3$ onto a group of order $2$, not trivial. So there are at least two homomorphisms to $C_2$. The proof of (a) breaks because $SL_2(\mathbb{F}_2) \cong S_3$ is not perfect: its commutators all lie in $A_3$. For $(2, 3)$ the proof of (a) also breaks, since $SL_2(\mathbb{F}_3)$ is not perfect, but the conclusions of (a) and (b) still hold there; only $(2, 2)$ is an exception to the statement, while $(2, 3)$ is an exception only to the proof. Indeed, by Exercise 14, $PGL_2(\mathbb{F}_3) \cong S_4$ with $\pi(SL_2(\mathbb{F}_3))$ corresponding to $A_4$. Every $3$-cycle is a commutator in $S_4$, for instance $(1\,2\,3) = [(1\,2), (1\,3)]$, since $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3\,2)^2 = (1\,2\,3)$; so a homomorphism to an abelian group sends every $3$-cycle to the identity, and with it $A_4$, which the eight $3$-cycles generate (as Exercise 14 shows, a subgroup of $A_4$ containing them has order $12$). That is (a) for $(2, 3)$, and the proof of (b) then gives $\gcd(2, m) = \gcd(d, m)$ homomorphisms.

**Techniques.** [[tech.factor-through-the-quotient]], [[tech.count-elements-by-order]].

**Where else.** The largest abelian quotient of a group is its quotient by the derived subgroup ([[grp.solvable.derived-subgroup]]); here it is $C_d$. The normal subgroups of $SL_n$ and $GL_n$ outside the two exceptions are found in [[grp.linear.normal-subgroups-of-sl-and-gl]], and the exceptions themselves are [[grp.linear.exceptional-cases-solvable]].

</details>

## Techniques in this lesson

**[[tech.act-on-lines]]: let the group act on the lines through the origin; the kernel is the scalars.** Used in [[grp.linear.kernel-on-lines.proof-eigenvectors-with-different-eigenvalues-add-badly]], which finds that kernel; in Proof B of [[grp.linear.centre-of-gl]], where a matrix commuting with $SL_n(F)$ is shown to fix every line; in Proof B of [[grp.linear.projective-groups-centreless]], where a central element of a projective group is shown to fix every point; and in Exercises 9 (hyperplanes reduced to lines) and 14 (four points over $\mathbb{F}_3$). Where else: [[grp.linear.small-projective-groups-by-the-line]]; [[grp.linear.iwasawa]]; [[grp.linear.psl-simple]].

**[[tech.factor-through-the-quotient]]: define a map out of a quotient by one out of the group.** Used in [[grp.linear.psl-inside-pgl.proof-determinant-modulo-nth-powers]], where the determinant modulo $n$-th powers is defined on $GL_n(F)$ and passes to $PGL_n(F)$ because the scalars lie in its kernel, and in Exercise 16. Where else: [[grp.homs.first-isomorphism]]; [[grp.homs.third-isomorphism]]; [[grp.solvable.derived-subgroup]].

**[[tech.show-normal-as-a-kernel]] and [[tech.identify-a-quotient-by-a-surjection]].** Both are used in [[grp.linear.psl-inside-pgl.proof-determinant-modulo-nth-powers]]: $\pi(SL_n(F))$ is normal as the kernel of $\bar\delta$, and the quotient is named as $F^\ast/(F^\ast)^n$ because $\bar\delta$ is onto. The second is used again in Exercise 8, for $\mathbb{R}^\ast/(\mathbb{R}^\ast)^2$ and $\mathbb{Q}^\ast/(\mathbb{Q}^\ast)^2$. Where else: [[grp.linear.sl-normal-in-gl]], where the determinant does both jobs for $SL_n(F)$; [[grp.permutations.alternating-group]]; [[grp.homs.inner-automorphisms]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves.** Used in Exercises 3(f) and 15, with the centre, the number of elements of order $2$ and perfectness as invariants; the false statements [[grp.linear.false-sl-isomorphic-to-pgl]], [[grp.linear.false-sl-is-psl-times-centre]] and [[grp.linear.false-pgl-is-psl-times-cyclic]] use the first two. Where else: [[grp.linear.false-gl-isomorphic-to-sl-times-units]]; [[grp.classification.order-8]]; [[grp.linear.same-order-not-isomorphic]].

**[[tech.compare-sizes-to-force-equality]]: prove injective, let the count give bijective.** Used in Exercise 3(e) ($SL_2(\mathbb{F}_4) \to PGL_2(\mathbb{F}_4)$) and Exercise 13(c) (the power map on $F^\ast$). Where else: [[grp.products.internal-direct-product]]; [[grp.sylow.order-pq]].

**[[tech.count-elements-by-order]]: count the solutions of $x^d = e$ in a cyclic group.** Used in Proof A of [[grp.linear.centre-of-gl]] (statement 3), in Exercise 5 and in Exercise 16(b). Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.abelian.finite-subgroup-of-field-cyclic]]; [[grp.homs.aut-of-cyclic]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed in $S_n$ by a faithful action and compare orders.** Used in Exercise 14. Where else: [[grp.linear.exceptional-isomorphisms]]; [[grp.zoo.s4]]; [[grp.sylow.simple-of-order-60]].

**[[tech.tabulate-and-guess]].** Used in Exercise 15, where the comparison of three groups is tabulated for $nq \le 12$ before a conjecture is made. Where else: [[grp.classification.order-up-to-15]].

Exercises 1, 2, 4, 6, 7, 10, 11 and 12 use none of these techniques; each says so in its solution, with what it uses in their place. Two moves recur in this lesson that the registry does not record: comparing entries after multiplying by the elementary transvections (the lemma, Proof A of each of the two main theorems, Exercises 6(a), 10 and 12; Exercises 6(b) and 7 compare entries in the same way after multiplying by permutation matrices and diagonal matrices instead), and recognising that a map with every non-zero vector as an eigenvector is scalar (the theorem on lines, Proof B of each main theorem, Exercises 4 and 9).

## Connections

- **What the results use.** The lemma uses only matrix multiplication and, for its consequence about $SL_n(F)$, the determinant of a triangular matrix. The theorem on centres uses the lemma (Proof A) or the action on lines (Proof B), and for the count over $\mathbb{F}_q$ the cyclicity of $\mathbb{F}_q^\ast$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]). The comparison of $PSL_n$ with $PGL_n$ uses the determinant as a surjective homomorphism ([[grp.linear.sl-normal-in-gl]]), the universal property of a quotient and the first isomorphism theorem ([[grp.homs.first-isomorphism]]). The kernel of the action on lines is read with [[grp.actions.kernel-of-action]].
- **The same idea as.** [[grp.linear.psl-inside-pgl]] is [[grp.linear.sl-normal-in-gl]] taken modulo the scalars: $GL_n(F)/SL_n(F) \cong F^\ast$ there, and $PGL_n(F)/\pi(SL_n(F)) \cong F^\ast/(F^\ast)^n$ here, the $n$-th powers being the determinants of the scalars that were divided out.
- **What specialises what.** With the centres found here, $\mathrm{Inn}(G) \cong G/Z(G)$ ([[grp.homs.inner-automorphisms]]) reads $\mathrm{Inn}(GL_n(F)) \cong PGL_n(F)$ and $\mathrm{Inn}(SL_n(F)) \cong PSL_n(F)$ ([[grp.linear.eg-inner-automorphisms-of-gl]]).
- **What uses them.** The faithful action of $PGL_2(\mathbb{F}_q)$ on the $q + 1$ points of the projective line identifies the small projective groups with $S_3$, $S_4$ and $A_5$ ([[grp.linear.small-projective-groups-by-the-line]]); it needs [[grp.linear.kernel-on-lines]]. Simplicity is claimed for $PSL_n(F)$, not for $SL_n(F)$ ([[grp.linear.psl-simple]]): the centre of $SL_n(F)$ is a normal subgroup, non-trivial whenever $F$ has an $n$-th root of $1$ other than $1$, and the definition in [[grp.linear.projective-groups]] divides it out.
- **What it contrasts with.** Dividing $GL_n(F)$ or $SL_n(F)$ by its centre leaves a group with trivial centre, but that is a property of these groups, not of quotients by centres in general: the Heisenberg group $H(F) = U_3(F)$ modulo its centre is $F^2$, which is abelian ([[grp.linear.heisenberg-group]]).
- **What it is easily confused with.** $PSL_n(\mathbb{F}_q)$ and $PGL_n(\mathbb{F}_q)$ coincide only when $\gcd(n, q-1) = 1$; $SL_n(\mathbb{F}_q)$ and $PGL_n(\mathbb{F}_q)$ have the same order but are isomorphic only then; neither $Z(SL_n)$ nor the quotient $PGL_n/PSL_n$ splits off as a direct factor; and the centre of $SL_n(\mathbb{F}_q)$ has order $\gcd(n, q - 1)$, not $n$. Each is a false statement above. Over an infinite field the two conditions "the centre of $SL_n$ is trivial" and "$PSL_n = PGL_n$" are independent (Exercise 13); over a finite field they coincide.
- No connection was looked for outside group theory.

## Check record

**Attack.** On 5 December 2026 one attacker, given only this file, read the whole lesson: it re-derived every proof and every solution by hand, and recomputed the concrete claims with exact arithmetic over $\mathbb{F}_2, \dots, \mathbb{F}_{11}$, $\mathbb{F}_4$, $\mathbb{F}_8$ and $\mathbb{F}_9$, and symbolically where a claim was general. It found no false mathematical statement in a theorem, proof, example or solution. It raised 22 objections: 3 errors, 2 gaps, 8 unclear, 9 nits. All three errors were false descriptions in the sections "Techniques in this lesson" and "Connections". All 22 objections were accepted and fixed. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[grp.linear.false-sl-isomorphic-to-pgl]], gap. The counts of $12$ matrices with $g^2 = I$, $g \ne \pm I$, and $6$ with $g^2 = -I$, and their description by trace and determinant, were asserted without derivation and needed the Cayley–Hamilton identity, which was not among the facts taken as known. The unit now states the consequence of Cayley–Hamilton it uses (a non-scalar $g$ with $g^2$ scalar has trace $0$ and $g^2 = -(\det g) I$), uses it for the single element of order $2$ of $SL_2(\mathbb{F}_3)$ as well, and counts the trace-$0$ matrices with $a^2 + bc = 1$ ($2 + 5 + 5$) and $a^2 + bc = 2$ ($2 + 2 + 2$). The identity is added to the facts taken as known; the script asserts the counts and the description.
2. [[x.grp.linear.centres-and-projective-groups.05]], gap. In part (b), which says "prove it", the step from "$m$ divides $jn$" to "$m/\gcd(n, m)$ divides $j$" had no warrant. Added: divide by $\gcd(n, m)$ and use that the two quotients are coprime, as in Proof A of [[grp.linear.centre-of-gl]].
3. [[x.grp.linear.centres-and-projective-groups.12]], unclear. Line C depended only on A, so A, C, B, D, E, F was as valid as the stated answer. Line C now names the equation of line B, so it must follow B; the solution derives the order from the references between lines. The answer is unchanged.
4. [[x.grp.linear.centres-and-projective-groups.12]], unclear. The solution called line G false for $|F| \ge 3$, but its conclusion is true (by F, $A$ is scalar); what fails is its inference, and over $\mathbb{F}_2$ even the inference is valid. The solution now says exactly this.
5. [[x.grp.linear.centres-and-projective-groups.16]], unclear. Part (c) suggested that the answer to (b) might fail for $(2, 3)$; it does not. The solution now says that $(2, 3)$ is an exception to the proof only, and proves (a) there: every $3$-cycle is a commutator in $S_4$, and the $3$-cycles generate $A_4$, the image of $SL_2(\mathbb{F}_3)$ by Exercise 14. The script asserts that the derived subgroup of $PGL_2(\mathbb{F}_3)$ is that image, and the commutator identity.
6. [[grp.linear.psl-inside-pgl]], unclear. "It is isomorphic to a subgroup, not a subset" did not say what was meant. Statement 1 now says that the elements of $PSL_n(F)$ are cosets of $Z(SL_n(F))$, not of $Z$, so it is not a subset of $PGL_n(F)$, and is identified with the subgroup $\pi(SL_n(F))$.
7. This record, the paragraph "Script", unclear. It said that an image of the right order confirms that the generators generate; it confirms only that their images generate the projective group (and that the kernel on points is exactly the scalars). Corrected below.
8. [[x.grp.linear.centres-and-projective-groups.04]], [[x.grp.linear.centres-and-projective-groups.05]] and [[x.grp.linear.centres-and-projective-groups.13]], unclear. Each was marked `rule` but has a part that a person must read (the reason in Exercise 4, the proof in 5(b), the argument in 13(c)), and Exercise 13 and the equation of Exercise 4 have many correct answers. Each is now marked `judged` and has a **Marking.** paragraph saying which parts a rule can mark, that the rule in Exercise 13 tests the stated properties, and which equivalent forms are accepted in Exercises 4 and 5.
9. [[x.grp.linear.centres-and-projective-groups.05]], unclear. In $\mathbb{F}_8$, the step $a = a^8 \cdot a^{-7} = (a^4)^2$ dropped a factor. Now $a = a^8 \cdot (a^7)^{-1} = a^8 = (a^4)^2 = 1$.
10. The paragraph comparing the two proofs of [[grp.linear.centre-of-gl]], nit. Proof A does not work "word for word" over a commutative ring. Now: for statements 1 and 2, with "non-zero" replaced by "a unit" and $F^\ast$ by the units; statement 3 has no analogue.
11. The opening paragraph, nit. Facts used were missing from the list taken as known: the characteristic polynomial of a triangular matrix, and Cayley–Hamilton for $2 \times 2$ matrices. Both are added, with the linearity of the determinant in a row (see 17). The minimal polynomial is no longer used.
12. [[grp.linear.false-sl-is-psl-times-centre]] and [[x.grp.linear.centres-and-projective-groups.16]], nit. Cauchy's theorem and three units cited in Exercise 16 were not in `assumes`. The citation of Cauchy's theorem is replaced by the pairing argument ($x$ with $x^{-1}$) for a group of even order; [[grp.solvable.commutator]], [[grp.solvable.derived-subgroup]] and [[grp.linear.eg-gl2-f2-is-s3]] are added to `assumes`, each with its reason.
13. "Techniques in this lesson", the entry for [[tech.distinguish-by-an-invariant]], error. It said that the false statements use the same three invariants; none uses perfectness. Now "the first two".
14. "Techniques in this lesson", the closing paragraph, error. Exercise 7 was listed among the uses of comparing entries after multiplying by elementary transvections, but it multiplies by diagonal and permutation matrices. Now Exercises 6(a), 10 and 12 are listed, and 6(b) and 7 are named as the same comparison after multiplying by permutation and diagonal matrices.
15. [[x.grp.linear.centres-and-projective-groups.01]], nit. "Where else" placed $PSL_2(\mathbb{F}_7)$ in the table of Exercise 1. It now points to [[grp.linear.eg-orders-of-small-projective-groups]] for it.
16. [[x.grp.linear.centres-and-projective-groups.05]], nit. The statement asks for elements of $\mathbb{F}_9$ as $x + yi$ with $x, y \in \mathbb{F}_3$, but the answers used $-1$ and $-i$. Now $1, 2, i, 2i$ and $I, 2I, iI, 2iI$; the marking accepts the other forms.
17. [[x.grp.linear.centres-and-projective-groups.06]], nit. Taking out the factor $a + nb$ uses that the determinant is linear in a row, which was not cited. Added.
18. [[x.grp.linear.centres-and-projective-groups.13]], nit. "Where else" tied the equivalence of injective and surjective to [[tech.bezout-on-exponents]], which gives an inverse map instead. Reworded: when $k$ is coprime to the order, that technique gives the inverse of $x \mapsto x^k$ directly, without the count.
19. Front matter, the `assumes` entry for [[grp.actions.kernel-of-action]], nit. It said Proof B of the centrelessness theorem uses the faithful action; it uses [[grp.linear.kernel-on-lines]]. The reason now names the proof of that theorem and Exercise 14.
20. This record, Exercise 3, nit. The record did not say how parts (a), (c) and (e) are checked. The paragraph below now lists every part.
21. "Connections", the item "What the results use", error. It said the lemma uses only matrix multiplication; its consequence about $SL_n(F)$ also uses the determinant of a triangular matrix. Corrected.
22. [[x.grp.linear.centres-and-projective-groups.06]] and [[x.grp.linear.centres-and-projective-groups.07]], unclear. The two "Where else" lines described [[x.grp.linear.gl-and-sl.06]] differently. That exercise finds the centraliser of one diagonal matrix with pairwise distinct entries, which is $T_n(F)$; both lines now say so.

**Changed after the attack.** The text of thirteen units changed: [[grp.linear.psl-inside-pgl]], [[grp.linear.centre-of-gl.proof-a-central-matrix-preserves-every-line]] (the paragraph comparing the two proofs, which closes that unit), [[grp.linear.false-sl-isomorphic-to-pgl]], [[grp.linear.false-sl-is-psl-times-centre]] and Exercises 1, 4, 5, 6, 7, 12, 13, 15 and 16 (in Exercises 4, 5 and 13 also the marker; in Exercise 15 the argument for the single element of order $2$ now uses the Cayley–Hamilton identity, to match item 11); so did the opening paragraph, the front matter, the sections "Techniques in this lesson" and "Connections", and this record. Every other unit changed only its `check` marker. These changes have not yet been attacked again.

**Script.** `checks/centres_and_projective_groups.py` uses exact arithmetic: integers modulo $p$ for prime fields, and $\mathbb{F}_4$, $\mathbb{F}_8$, $\mathbb{F}_9$ built as in the cluster's conventions, with their tables tested for distributivity and associativity. Projective groups are modelled as permutation groups on the points of $P^{n-1}(\mathbb{F}_q)$, generated by the images of all $E_{ij}(c)$ and, for $PGL_n$, all $\mathrm{diag}(c, 1, \dots, 1)$; since the scalars act as the identity, an image of order $|GL_n(\mathbb{F}_q)|/(q - 1)$ (or $|SL_n(\mathbb{F}_q)|/d$) confirms that the images of the generators generate the projective group and that the kernel of the action on points is exactly the scalars. It does not by itself show that the generators generate $GL_n(\mathbb{F}_q)$ or $SL_n(\mathbb{F}_q)$; where that is needed, it is shown by a separate closure computation. The script runs in a few seconds and asserts, unit by unit:

- [[grp.linear.pair-centres-of-sl2-f3-and-sl3-f3]]: the four products $Au$, $uA$, $Al$, $lA$ for all $81$ matrices $A$ over $\mathbb{F}_3$; that the elements of $SL_2(\mathbb{F}_3)$ commuting with $u$ and $l$, and its centre found by brute force, are $I$ and $2I$; that $a^3 = a$ in $\mathbb{F}_3$; that $|SL_3(\mathbb{F}_3)| = 5616$, that the six $E_{ij}(1)$ generate it, that among all $3^9$ matrices over $\mathbb{F}_3$ those commuting with all six are exactly the $aI$, and that only $I$ among them lies in $SL_3(\mathbb{F}_3)$; the square roots of $1$ in $\mathbb{F}_5$ and the cube roots of $1$ in $\mathbb{F}_7$; and the quotient order $12$.
- [[grp.linear.eg-centres-of-small-special-linear-groups]]: the number of $n$-th roots of $1$ in $\mathbb{F}_q$ for the six groups, equal to $\gcd(n, q - 1)$, and the listed roots in $\mathbb{F}_4$, $\mathbb{F}_5$, $\mathbb{F}_7$.
- [[grp.linear.eg-orders-of-small-projective-groups]]: the orders of $PGL_2(\mathbb{F}_q)$ and $PSL_2(\mathbb{F}_q)$ for $q = 2, 3, 4, 5, 7, 8, 9, 11$, and of $PGL_3(\mathbb{F}_2)$ and $PSL_3(\mathbb{F}_2)$, as permutation groups.
- The five false statements: the orders $12$ and $24$, the determinants $c^2 = 1$ of $s \cdot cI$ and that $\pi(\mathrm{diag}(2, 1))$ is not in the image of $SL_2(\mathbb{F}_3)$; the single element of order $2$ of $SL_2(\mathbb{F}_3)$, the nine of $PGL_2(\mathbb{F}_3)$ from the $12$ and $6$ matrices described, with their traces and determinants, and the trivial centre of $PGL_2(\mathbb{F}_3)$ by brute force; that the non-scalar matrices with scalar square are exactly the $18$ invertible matrices of trace $0$, and the counts $2 + 5 + 5$ and $2 + 2 + 2$ of the solutions of $a^2 + bc = 1$ and $a^2 + bc = 2$; the matrix $y$, the three elements of order $2$ of $PSL_2(\mathbb{F}_3)$ and the seven of $PSL_2(\mathbb{F}_3) \times C_2$; the trivial centres of $SL_2(\mathbb{F}_2)$ and $SL_3(\mathbb{F}_3)$.
- The answers to Exercises 1 and 3. In Exercise 1 the centres of $GL_n(\mathbb{F}_q)$ and $SL_n(\mathbb{F}_q)$ are found by brute force for every pair except $(3, 4)$, after a closure computation shows that the elementary transvections (with the matrices $\mathrm{diag}(c, 1, \dots, 1)$ for $GL_n$) generate the group; all the projective orders, including those for $(3, 4)$, are computed as permutation groups. In Exercise 3: (a) the orders of $PGL_2(\mathbb{F}_8)$ and of the image of $SL_2(\mathbb{F}_8)$, both $504$, as permutation groups on $9$ points; (b) and (d) the indices $3$ and $4$, as orders of permutation groups on $57$ and $156$ points; (c) that $1$ is the only cube root of $1$ in $\mathbb{F}_5$; (e) that $SL_2(\mathbb{F}_4)$ has $60$ elements, of which only $I$ is scalar, and that $PGL_2(\mathbb{F}_4)$ has order $60$; (f) that the matrices of $SL_2(\mathbb{F}_5)$ commuting with $E_{12}(1)$ and $E_{21}(1)$ are $I$ and $4I$, and that $PGL_2(\mathbb{F}_5)$ has trivial centre, by testing commutation up to scalars with three generators of $GL_2(\mathbb{F}_5)$ (a closure computation shows that they generate it).
- [[grp.linear.centraliser-of-elementary-matrices]]: symbolically, for $n = 2, 3, 4, 5$, that the entries of $Ae_{ij} - e_{ij}A$ are exactly $0$, $a_{ki}$, $-a_{jl}$ and $a_{ii} - a_{jj}$ in the positions the proof says, so that the conditions force every off-diagonal entry to vanish and every diagonal entry to agree over any field. This does not earn the mark `script`, which is for concrete claims.

It also asserts instances only, which do not earn the mark `script`: for Exercise 5, the lists in (a) for $\mathbb{F}_{13}$, $\mathbb{F}_9$ (as $1, 2, i, 2i$), $\mathbb{F}_7$, $\mathbb{F}_8$ and the four elements of (c), against the formula of (b); for Exercise 7, the witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$, and the positive statement for $(n, q) = (3, 3), (2, 3), (2, 4)$ by brute force; for [[grp.linear.eg-diagonal-matrices-not-central]], the two products over $\mathbb{F}_3$ and that $T_2(\mathbb{F}_2)$ is trivial; for [[grp.linear.eg-inner-automorphisms-of-gl]], that $GL_2(\mathbb{F}_3)$ induces $24$ distinct conjugations on itself and on $SL_2(\mathbb{F}_3)$, of which $SL_2(\mathbb{F}_3)$ induces $12$; for Exercise 6, the centraliser of $E_{12}(1)$ in $GL_2(\mathbb{F}_q)$ for $q \le 5$, the centraliser of the permutation matrices for $(n, q) = (2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3)$, matched against the matrices $aI + bJ$, and the determinant formula symbolically for $n \le 5$; for Exercise 10, the centres of $B_2(\mathbb{F}_2)$, $B_3(\mathbb{F}_2)$, and of $B_n(\mathbb{F}_q)$ for $(n, q) = (2, 3), (3, 3), (2, 4), (2, 5)$; for Exercise 14, that the image of $SL_2(\mathbb{F}_3)$ on the four points has order $12$ and consists of even permutations; for Exercise 15, the list of pairs and of those with $d > 1$, the element orders $1, 2, 3, 4, 6$ of $SL_2(\mathbb{F}_3)$, the single element of order $2$ of $SL_2(\mathbb{F}_5)$ and the matrix squaring to $-I$ over $\mathbb{F}_5$; for Exercise 16, that $PGL_2(\mathbb{F}_2)$ has order $6$ and acts by some odd permutation, that the derived subgroup of $PGL_2(\mathbb{F}_3)$, as a permutation group on four points, is the image of $SL_2(\mathbb{F}_3)$, and that $(1\,2\,3) = [(1\,2), (1\,3)]$ in $S_4$.
