---
id: lesson.grp.linear.projective-space
title: PGL_n acting on points, lines and frames of projective space
cluster: grp.linear
state: draft
assumes:
  - id: grp.linear.kernel-on-lines
    reason: The definition takes from it the action of GL_n(F) on the lines of F^n and that only scalar matrices fix every point, so that PGL_n(F) acts faithfully.
  - id: grp.linear.projective-groups
    reason: PGL_n(F), PSL_n(F), the quotient map and the orders over F_q are defined there; the theorem on frames and Exercise 4 use |PGL_n(F_q)| = |GL_n(F_q)|/(q - 1).
  - id: grp.linear.psl-inside-pgl
    reason: PSL_n(F) is treated as the image of SL_n(F) in PGL_n(F); the paragraph on dropping hypotheses uses the index of that image to count orbits on frames.
  - id: grp.linear.centre-of-gl
    reason: The definition uses that the scalar matrices of determinant 1 form the centre of SL_n(F), of order gcd(n, q - 1), for the kernel of SL_n(F) on points and for the false statement on faithfulness.
  - id: grp.linear.regular-action-on-bases
    reason: Proof A of 2-transitivity, the proof for triples, Proof A for frames and Exercises 5(c), 14 and 18(c) use that exactly one matrix carries one ordered basis to another; the example on line stabilisers uses transitivity on subspaces.
  - id: grp.linear.counting-subspaces
    reason: The definition takes the number of lines of P^(n-1)(F_q) from it; Exercises 1 and 14 use it.
  - id: grp.linear.order-of-gl
    reason: The orders 6, 168, 11232 and 20160 are used in the pair, in Proof B of the Fano theorem, in Proof B for frames and in Exercises 4, 6 and 19.
  - id: grp.linear.transvection
    reason: The theorem on the stabiliser of a point identifies the subgroup Q with the transvections of direction <e_1>; Exercises 9 and 13 use the definition.
  - id: grp.linear.transvection-properties
    reason: The proof for the point stabiliser, Exercise 9 and Exercise 13(c) use that t_(u,f) determines u up to a scalar.
  - id: grp.linear.conjugacy-of-transvections
    reason: Statement 5 on the point stabiliser and Exercises 9 and 13 use the formula g t_(u,f) g^(-1) = t_(gu, f g^(-1)).
  - id: grp.linear.transvections-generate
    reason: Exercise 13(b) uses that the transvections generate SL_n(F).
  - id: grp.linear.row-reduction-in-gl
    reason: Exercise 10 uses the generating set of GL_n(F) given there.
  - id: grp.linear.sl-perfect
    reason: The second reason in Exercise 10(a) uses that SL_3(F_2) is perfect.
  - id: grp.linear.triangular-and-diagonal-groups
    reason: Exercises 6(c) and 18(a) identify a flag stabiliser with the upper triangular group.
  - id: grp.linear.eg-counting-transvections
    reason: Exercise 9 takes from it that GL_3(F_2) has 21 transvections and that they are its elements of order 2.
  - id: grp.linear.eg-heisenberg-over-f2-is-d4
    reason: Exercise 18(a) uses that U_3(F_2) is dihedral of order 8.
  - id: grp.linear.pgl2-sharply-three-transitive
    reason: The theorem on frames is compared with it for n = 2, and the proof for collinear triples repeats the adapted-pair step of its Proof B.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B for frames, the example on the point stabiliser and Exercises 6 and 19 compute an orbit or a stabiliser from the other.
  - id: grp.actions.stabilisers-conjugate
    reason: Statement 5 on the point stabiliser, Proof B for frames, the example on the two kinds of S_4 and Exercise 18(c) use that stabilisers along an orbit are conjugate.
  - id: grp.actions.equivariant-map
    reason: Statement 3 of the theorem on points and hyperplanes is the statement that no equivariant bijection exists; the definition of isomorphic actions is taken from there.
  - id: grp.actions.orbit-counting
    reason: Exercises 8, 9 and 17 read numbers of orbits as averages of fixed-point counts.
  - id: grp.actions.orbits-on-pairs
    reason: Exercise 8 proves its formula for a 2-transitive action and Exercise 14 uses the correspondence between orbits on pairs and orbits of a stabiliser.
  - id: grp.actions.class-size
    reason: Exercise 9 counts the elements of order 4 as the index of a centraliser.
  - id: grp.permutations.k-transitive
    reason: The definition of a k-transitive action is restated at the top and used in every theorem.
  - id: grp.permutations.block
    reason: The definition of a block is restated at the top; statement 2 on 2-transitivity and Exercise 14(d) use it.
  - id: grp.permutations.primitive-group
    reason: Statement 2 of the theorem on 2-transitivity says that the action on points is primitive; the definition is restated at the top.
  - id: grp.permutations.sign
    reason: Exercise 10 decides parity from the cycle type.
  - id: grp.permutations.alternating-group
    reason: Exercise 10 uses that the even permutations form a subgroup.
  - id: grp.homs.first-isomorphism
    reason: The proof for the point stabiliser identifies P/Q with F^* x GL_(n-1)(F).
  - id: grp.homs.kernel-normal
    reason: The proof for the point stabiliser shows that Q is normal as a kernel.
  - id: grp.products.complement
    reason: Statement 2 on the point stabiliser exhibits a complement to Q in P.
  - id: grp.cosets.lagrange
    reason: The example on an element of order 7 uses that a group of order 24 has no element of order 7.
  - id: grp.cosets.normaliser
    reason: Exercise 19(c) counts the conjugates of a subgroup as the index of its normaliser.
  - id: grp.sylow.conjugacy
    reason: Exercise 18(c) uses that all Sylow 2-subgroups are conjugate; restated there in words.
  - id: grp.zoo.s4
    reason: The examples identify the stabilisers of a point and of a line in GL_3(F_2) with S_4, and use its normal Klein four-group and its quotient S_3.
techniques: [tech.act-on-lines, tech.extend-to-a-basis, tech.duality-by-transpose, tech.compare-sizes-to-force-equality, tech.identify-by-a-faithful-action-and-order, tech.show-normal-as-a-kernel, tech.restrict-the-action-to-a-subgroup, tech.count-orbits-by-averaging, tech.compute-order-by-orbit-and-stabiliser, tech.count-by-successive-choices, tech.count-two-ways, tech.stabilise-a-flag, tech.classify-matrices-by-canonical-form, tech.act-by-conjugation-on-elements, tech.expand-one-plus-nilpotent-binomially, tech.check-on-generators, tech.abelianise, tech.transport-structure-along-an-isomorphism, tech.reach-a-known-generating-set, tech.fibres-are-cosets, tech.interpret-the-fixed-points, tech.act-by-conjugation-on-subgroups]
connections:
  - from: grp.linear.projective-frames
    rel: generalises
    to: grp.linear.pgl2-sharply-three-transitive
    reason: For n = 2 a projective frame is an ordered triple of distinct points, and simple transitivity on frames is sharp 3-transitivity; Proof A here is Proof B there in dimension n.
  - from: grp.linear.sl-two-transitive-on-points
    rel: uses
    to: grp.linear.regular-action-on-bases
    reason: Proof A completes two independent vectors to a basis and takes the one matrix carrying one basis to the other, then rescales one basis vector to make the determinant 1.
  - from: grp.linear.sl-two-transitive-on-points
    rel: uses
    to: grp.permutations.primitive-group
    reason: Statement 2 deduces from 2-transitivity that the action on points is primitive, which is the hypothesis Iwasawa's criterion needs.
  - from: grp.linear.point-stabiliser-structure
    rel: illuminates
    to: grp.linear.iwasawa
    reason: The subgroup Q_x of transvections with direction x is an abelian normal subgroup of the stabiliser of x whose conjugates generate SL_n(F) (Exercise 13), which is the remaining hypothesis of the criterion.
  - from: grp.linear.collinear-triples
    rel: illuminates
    to: grp.permutations.false-2-transitive-is-3-transitive
    reason: For n >= 3 the group PGL_n(F) is 2-transitive on points and has exactly two orbits on ordered triples of distinct points.
  - from: grp.linear.points-and-hyperplanes
    rel: illuminates
    to: grp.actions.false-equal-fixed-point-counts-isomorphic
    reason: Points and hyperplanes are two transitive actions in which every element has the same number of fixed points, and for n >= 3 they are not isomorphic.
  - from: grp.linear.fano-plane
    rel: illuminates
    to: grp.linear.aut-of-elementary-abelian
    reason: Proof A shows that a permutation of the non-zero vectors of F_2^3 preserving the triples {x, y, x+y} is additive, so the collineations are the automorphisms of C_2^3.
  - from: grp.linear.projective-frames
    rel: same-idea-as
    to: grp.linear.isometry-determined-by-three-points
    reason: Both say that a group element is determined by the image of a rigid configuration of points, and both are proved by moving the configuration to a standard position and finding what fixes it.
checks:
  scripts: [checks/projective_space.py]
  attack: {date: "2026-12-10", objections: 4, open: 0, note: "Mathematical review and independent SageMath checks of projective incidence and the Fano plane."}
---

# PGL_n acting on points, lines and frames of projective space

Throughout, $F$ is a field, $F^\ast$ its group of non-zero elements, and $n \ge 2$. Vectors are columns and a matrix acts on the left; $e_1, \dots, e_n$ is the standard basis of $F^n$. $Z = \lbrace aI : a \in F^\ast \rbrace$ is the centre of $GL_n(F)$ ([[grp.linear.centre-of-gl]]), $PGL_n(F) = GL_n(F)/Z$, and $\pi : GL_n(F) \to PGL_n(F)$ is the quotient map ([[grp.linear.projective-groups]]). $PSL_n(F)$ is identified with the subgroup $\pi(SL_n(F))$ of $PGL_n(F)$, as in [[grp.linear.psl-inside-pgl]]. For $i \ne j$, $E_{ij}(c) = I + c\,e_{ij}$ is an elementary transvection.

Facts of linear algebra taken as known: every linearly independent list of vectors of $F^n$ can be extended to a basis; the determinant is multiplicative, and multiplying one column of a matrix by $c$ multiplies its determinant by $c$; a matrix and its transpose have the same rank; an invertible matrix carries a $k$-dimensional subspace to a $k$-dimensional subspace; two subspaces $U, W$ of $F^n$ satisfy $\dim(U \cap W) = \dim U + \dim W - \dim(U + W)$; and eigenvectors of one matrix with different eigenvalues are linearly independent. A *linear form* is a linear map $f : F^n \to F$; it is written as a row, so that $f(v)$ is the product of the row $f$ with the column $v$, and the kernel of a non-zero form is a subspace of dimension $n - 1$.

An action of a group $G$ on a set $X$ with at least $k$ points is *$k$-transitive* if for any two ordered $k$-tuples $(x_1, \dots, x_k)$ and $(y_1, \dots, y_k)$ of distinct points of $X$ some $g \in G$ has $g \cdot x_i = y_i$ for every $i$ ([[grp.permutations.k-transitive]]). For a transitive action, a *block* is a non-empty subset $B \subseteq X$ such that for every $g \in G$ either $gB = B$ or $gB \cap B = \emptyset$ ([[grp.permutations.block]]); the one-point subsets and $X$ itself are always blocks, and the action is *primitive* if there are no others ([[grp.permutations.primitive-group]]).

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-three-points-and-seven-points check=attacked,script -->
**Three points on a line, seven points in a plane.**

Over the field $\mathbb{F}_2$ a line through $0$ contains exactly one non-zero vector, so the points of $P^{n-1}(\mathbb{F}_2)$ are the non-zero vectors of $\mathbb{F}_2^n$, and a matrix permutes them. Write the vector $(a, b, c)$ as the string $abc$, and $(a, b)$ as $ab$.

*Case 1: $\mathbb{F}_2^2$, three points.* The points are $10$, $01$, $11$. The group $GL_2(\mathbb{F}_2)$ has $(4 - 1)(4 - 2) = 6$ elements. A matrix is determined by its columns, which are the images of $10$ and $01$, and the columns may be any two different points (two different non-zero vectors of $\mathbb{F}_2^2$ are independent). So for each of the $3 \cdot 2 = 6$ ordered pairs of distinct points there is exactly one matrix carrying $(10, 01)$ to it, and the six matrices give all six permutations of the three points ([[grp.linear.eg-gl2-f2-is-s3]]).

*Case 2: $\mathbb{F}_2^3$, seven points.* The points are $100, 010, 001, 110, 101, 011, 111$. The group $GL_3(\mathbb{F}_2)$ has $(8 - 1)(8 - 2)(8 - 4) = 168$ elements. There are $7 \cdot 6 \cdot 5 = 210$ ordered triples of distinct points, more than $168$, so not every triple can be reached from $(100, 010, 001)$. Which are missed? The columns of an invertible matrix are independent, and three different non-zero vectors $x, y, z$ of $\mathbb{F}_2^3$ are dependent exactly when $z = x + y$. So the triples reached from $(100, 010, 001)$ are the $7 \cdot 6 \cdot 4 = 168$ triples with $z \ne x + y$, each by exactly one matrix, and the $7 \cdot 6 \cdot 1 = 42$ triples $(x, y, x + y)$ are missed. Yet the group does not ignore those: the matrix with columns $x$, $y$ and any third vector outside $\lbrace 0, x, y, x + y \rbrace$ carries $(100, 010, 110)$ to $(x, y, x + y)$, and there are $4$ such third vectors.

**Prompt.** In each case, how many matrices carry one ordered pair of distinct points to another? In Case 2, the $210$ triples fall into two kinds. Describe the two kinds without mentioning coordinates, and say why no matrix can carry a triple of one kind to a triple of the other. Why is there only one kind in Case 1?

<details>
<summary>What the two cases share</summary>

In both cases any ordered pair of distinct points can be carried to any other: in Case 1 by exactly one matrix, in Case 2 by exactly $168/(7 \cdot 6) = 4$ matrices, because two distinct points are two independent vectors and can be completed to a basis. That is $2$-transitivity, and it holds for every dimension and every field, even for matrices of determinant $1$ ([[grp.linear.sl-two-transitive-on-points]]).

The two kinds of triple in Case 2 are those whose three points lie in a common two-dimensional subspace (here $\lbrace 0, x, y, x + y \rbrace$), called *collinear*, and those that do not. A matrix carries subspaces to subspaces of the same dimension, so it keeps the kinds apart; within each kind it can do everything: $168$ non-collinear triples form one orbit, and the $42$ collinear ones form another ([[grp.linear.collinear-triples]]). In Case 1 the whole space is two-dimensional, so every triple is collinear and nothing separates them. Being collinear is the first thing a group of matrices cannot change about a set of points, and the seven sets $\lbrace x, y, x + y \rbrace$ are the seven lines of the *Fano plane*; the last theorem of this lesson says that the $168$ matrices are all the permutations of the seven points that respect these lines ([[grp.linear.fano-plane]]).

</details>

## Statements

<!-- unit: kind=definition id=grp.linear.projective-space-action check=attacked -->
**Definition and proposition (projective space and the action on its points).** Let $n \ge 2$. *Projective space* $P^{n-1}(F)$ is the set of one-dimensional subspaces of $F^n$, called *points*; $\langle v \rangle$ is the point spanned by a non-zero vector $v$ ([[grp.linear.kernel-on-lines]]). A subspace $W$ of $F^n$ of dimension $k \ge 1$ is identified with the set of points it contains (it is the union of them, so it is determined by that set). With this, a *line* of $P^{n-1}(F)$ is a subspace of dimension $2$, a *plane* one of dimension $3$, and a *hyperplane* one of dimension $n - 1$. Points are *collinear* if some line contains them all. A matrix $g \in GL_n(F)$ acts on points by $g \cdot \langle v \rangle = \langle gv \rangle$ and on subspaces by $g \cdot W = gW$.

1. *Incidence.* Two distinct points $\langle u \rangle, \langle v \rangle$ lie on exactly one line, $\langle u, v \rangle$. If $n = 3$, two distinct lines meet in exactly one point. Every $g \in GL_n(F)$ carries lines to lines and hyperplanes to hyperplanes, and a point $x$ lies on a subspace $W$ exactly when $g \cdot x$ lies on $g \cdot W$; so $g$ carries collinear points to collinear points and non-collinear points to non-collinear points.
2. *Kernels.* A matrix fixes every point exactly when it is scalar. So $PGL_n(F)$ acts faithfully on $P^{n-1}(F)$ by $gZ \cdot \langle v \rangle = \langle gv \rangle$, and so does its subgroup $PSL_n(F)$; the kernel of the action of $SL_n(F)$ is $Z(SL_n(F)) = \lbrace aI : a^n = 1 \rbrace$.
3. *Fixed points.* $g$ fixes the point $\langle v \rangle$ exactly when $v$ is an eigenvector of $g$. For $\lambda \in F^\ast$ let $E_\lambda(g) = \ker(g - \lambda I)$. The fixed points of $g$ are the points of the subspaces $E_\lambda(g)$, and no point lies in two of them.
4. *Counts over $\mathbb{F}_q$.* $P^{n-1}(\mathbb{F}_q)$ has $(q^n - 1)/(q - 1) = 1 + q + \dots + q^{n-1}$ points and as many hyperplanes; a subspace of dimension $k$ contains $(q^k - 1)/(q - 1)$ points, so each line has $q + 1$ points; the number of lines is $\binom{n}{2}_q = \frac{(q^n - 1)(q^{n-1} - 1)}{(q^2 - 1)(q - 1)}$; each point lies on $(q^{n-1} - 1)/(q - 1)$ lines. An element $g$ fixes exactly $\sum_{\lambda \in \mathbb{F}_q^\ast} (q^{d_\lambda} - 1)/(q - 1)$ points, where $d_\lambda = \dim E_\lambda(g)$.

<!-- unit: kind=theorem id=grp.linear.sl-two-transitive-on-points check=attacked -->
**Theorem ($SL_n$ is $2$-transitive on points).** Let $n \ge 2$ and let $F$ be any field.

1. For any two ordered pairs $(x_1, x_2)$ and $(y_1, y_2)$ of distinct points of $P^{n-1}(F)$ there is $g \in SL_n(F)$ with $g \cdot x_1 = y_1$ and $g \cdot x_2 = y_2$. So $SL_n(F)$ acts $2$-transitively on $P^{n-1}(F)$, and therefore so do $GL_n(F)$, $PGL_n(F)$ and $PSL_n(F)$.
2. The action of each of these four groups on $P^{n-1}(F)$ is primitive.

The hypothesis $n \ge 2$ is needed only to have two points. For $n = 2$ the theorem is part of [[grp.linear.psl2-two-transitive]].

<!-- unit: kind=theorem id=grp.linear.point-stabiliser-structure check=attacked -->
**Theorem (the stabiliser of a point).** Let $n \ge 2$ and let $P$ be the stabiliser of the point $\langle e_1 \rangle$ in $GL_n(F)$. Write a matrix in blocks, with a first row and first column split off from an $(n-1) \times (n-1)$ block.

1. $P$ is the group of matrices

$$\begin{pmatrix} a & u \\ 0 & A \end{pmatrix}, \qquad a \in F^\ast,\quad u \text{ a row of length } n - 1,\quad A \in GL_{n-1}(F).$$

2. The map $P \to F^\ast \times GL_{n-1}(F)$ sending this matrix to $(a, A)$ is a surjective homomorphism. Its kernel is

$$Q = \left\lbrace q_u = \begin{pmatrix} 1 & u \\ 0 & I \end{pmatrix} : u \in F^{n-1} \right\rbrace ,$$

and $u \mapsto q_u$ is an isomorphism from the additive group of rows of length $n - 1$ to $Q$. So $Q$ is an abelian normal subgroup of $P$ with $Q \cong (F^{n-1}, +)$ and $P/Q \cong F^\ast \times GL_{n-1}(F)$. The matrices of $P$ with $u = 0$ form a complement to $Q$ in $P$.
3. For $g \in P$ with blocks $a, u, A$ and any row $w$: $\ g\, q_w\, g^{-1} = q_{\,a w A^{-1}}$.
4. The elements of $Q$ other than $I$ are exactly the transvections with direction $\langle e_1 \rangle$, that is, the maps $v \mapsto v + f(v)\,e_1$ with $f$ a non-zero linear form vanishing at $e_1$ ([[grp.linear.transvection]]). In particular $Q \le SL_n(F)$.
5. For any point $x = g \cdot \langle e_1 \rangle$, $g \in GL_n(F)$, the stabiliser of $x$ is $gPg^{-1}$, and $Q_x = gQg^{-1}$ is an abelian normal subgroup of it that consists of $I$ and the transvections with direction $x$; it does not depend on the choice of $g$.
6. Over $\mathbb{F}_q$: $|P| = q^{n-1}(q - 1)\,|GL_{n-1}(\mathbb{F}_q)|$ and $|Q| = q^{n-1}$.

<!-- unit: kind=theorem id=grp.linear.collinear-triples check=attacked -->
**Theorem (orbits on triples of points).** Let $n \ge 3$. Call an ordered triple of distinct points of $P^{n-1}(F)$ *collinear* if its three points lie on one line.

1. $SL_n(F)$ acts transitively on the set of non-collinear ordered triples of points, and transitively on the set of collinear ordered triples of distinct points. Both sets are non-empty, and no element of $GL_n(F)$ carries a triple of one set to a triple of the other.
2. So each of $SL_n(F)$, $GL_n(F)$, $PSL_n(F)$, $PGL_n(F)$ has exactly two orbits on ordered triples of distinct points, and none of them is $3$-transitive on $P^{n-1}(F)$.
3. Over $\mathbb{F}_q$, with $N = (q^n - 1)/(q - 1)$ points, there are $N(N-1)(q-1)$ collinear ordered triples of distinct points and $N(N-1)(N-q-1)$ non-collinear ones.

For $n = 2$ every triple is collinear, $PGL_2(F)$ has one orbit on triples of distinct points ([[grp.linear.pgl2-sharply-three-transitive]]), and $SL_2(F)$ may have more than one ([[grp.linear.psl2-two-transitive]]); the hypothesis $n \ge 3$ is used in the proof to have a basis vector to spare for correcting the determinant.

<!-- unit: kind=theorem id=grp.linear.projective-frames check=attacked -->
**Theorem ($PGL_n$ is simply transitive on projective frames).** Let $n \ge 2$. An *ordered projective frame* of $P^{n-1}(F)$ is an ordered $(n+1)$-tuple of points $(x_1, \dots, x_{n+1})$ such that every $n$ of them span $F^n$ (that is, vectors spanning those $n$ points form a basis). The *standard frame* is $(\langle e_1 \rangle, \dots, \langle e_n \rangle, \langle e_1 + \dots + e_n \rangle)$.

1. *Adapted bases.* For a frame $(x_1, \dots, x_{n+1})$ there are vectors $v_1, \dots, v_n$ with $x_i = \langle v_i \rangle$ for $i \le n$ and $x_{n+1} = \langle v_1 + \dots + v_n \rangle$. They form a basis, and they are unique up to multiplying all of them by one scalar of $F^\ast$.
2. For any two ordered projective frames exactly one element of $PGL_n(F)$ carries the first to the second. In particular the only elements of $GL_n(F)$ fixing every point of a frame are the scalar matrices.
3. Over $\mathbb{F}_q$ the number of ordered projective frames of $P^{n-1}(\mathbb{F}_q)$ is $|PGL_n(\mathbb{F}_q)| = |GL_n(\mathbb{F}_q)|/(q - 1)$.

For $n = 2$ a frame is an ordered triple of distinct points and the theorem is [[grp.linear.pgl2-sharply-three-transitive]]. If "every $n$ span" is weakened to "the points are distinct", statement 2 fails for $n \ge 3$ ([[grp.linear.false-pgl3-three-transitive]]).

<!-- unit: kind=theorem id=grp.linear.points-and-hyperplanes check=attacked -->
**Theorem (points and hyperplanes).** Let $n \ge 2$, let $\mathcal{H}$ be the set of hyperplanes of $P^{n-1}(F)$, on which $GL_n(F)$ acts by $g \cdot H = gH$, and write $g^{-T}$ for the transpose of $g^{-1}$. The map $g \mapsto g^{-T}$ is an automorphism of $GL_n(F)$ that is its own inverse.

1. Every hyperplane is $\ker f$ for a non-zero linear form $f$ (a row), unique up to a scalar of $F^\ast$. So $\delta : \mathcal{H} \to P^{n-1}(F)$, $\delta(\ker f) = \langle f^T \rangle$, is a well-defined bijection, and for every $g \in GL_n(F)$ and $H \in \mathcal{H}$

$$\delta(g \cdot H) = g^{-T} \cdot \delta(H).$$

In words: $g$ moves hyperplanes the way $g^{-T}$ moves points.
2. For each $g \in GL_n(F)$ there is a bijection between the set of points fixed by $g$ and the set of hyperplanes fixed by $g$. Over $\mathbb{F}_q$, each element fixes exactly as many hyperplanes as points.
3. If $n = 2$, hyperplanes are points and the two actions are the same action. If $n \ge 3$, the actions of $SL_n(F)$ on $P^{n-1}(F)$ and on $\mathcal{H}$ are not isomorphic: there is no bijection $\varphi : P^{n-1}(F) \to \mathcal{H}$ with $\varphi(g \cdot x) = g \cdot \varphi(x)$ for all $g \in SL_n(F)$ and all points $x$ ([[grp.actions.equivariant-map]]). The same then holds for $GL_n(F)$, $PGL_n(F)$ and $PSL_n(F)$.

<!-- unit: kind=theorem id=grp.linear.fano-plane check=attacked,script -->
**Theorem (the collineations of the Fano plane).** The *Fano plane* is $P^2(\mathbb{F}_2)$. Its seven points are the non-zero vectors of $\mathbb{F}_2^3$, and its seven lines are the sets $\lbrace x, y, x + y \rbrace$ with $x \ne y$ non-zero. Each line has three points, each point lies on three lines, two distinct points lie on exactly one line, and two distinct lines meet in exactly one point. A *collineation* is a permutation $\sigma$ of the seven points such that $\sigma(\ell)$ is a line for every line $\ell$.

Every $g \in GL_3(\mathbb{F}_2)$ acts on the points as a collineation, different matrices give different collineations, and every collineation arises from a matrix. So the collineations form a group isomorphic to $GL_3(\mathbb{F}_2)$, of order $168$; and $GL_3(\mathbb{F}_2) = SL_3(\mathbb{F}_2) = PGL_3(\mathbb{F}_2) = PSL_3(\mathbb{F}_2)$, since $\mathbb{F}_2^\ast = \lbrace 1 \rbrace$.

## Proofs

<!-- unit: kind=proof id=grp.linear.projective-space-action.proof-count-vectors-and-read-off-eigenvectors of=grp.linear.projective-space-action check=attacked -->
**Proof of the four statements about projective space.**

*Idea.* Each statement is a statement about subspaces of $F^n$ read off from linear algebra: a point is a line through $0$, a fixed point is a line spanned by an eigenvector, and over $\mathbb{F}_q$ points are counted by counting non-zero vectors and dividing by $q - 1$.

*Statement 1.* If $\langle u \rangle \ne \langle v \rangle$ then $u, v$ are independent, so $\langle u, v \rangle$ has dimension $2$ and contains both points; a two-dimensional subspace containing both contains $\langle u, v \rangle$ and has the same dimension, so equals it. If $n = 3$ and $U \ne W$ are lines, then $U + W$ contains $U$ properly, so it has dimension $3$, and $\dim(U \cap W) = 2 + 2 - 3 = 1$: one point. An invertible matrix carries a subspace to a subspace of the same dimension, so lines go to lines and hyperplanes to hyperplanes. If $x \subseteq W$ then $gx \subseteq gW$; applying $g^{-1}$ gives the converse. So if points lie on a line $W$ their images lie on the line $gW$, and if the images lie on a line $W'$ the points lie on the line $g^{-1}W'$.

*Statement 2.* That only scalar matrices fix every point, and that $PGL_n(F)$ therefore acts faithfully, is [[grp.linear.kernel-on-lines]]. The restriction of a faithful action to the subgroup $PSL_n(F) = \pi(SL_n(F))$ is faithful. The elements of $SL_n(F)$ fixing every point are the scalar matrices in $SL_n(F)$, which form $Z(SL_n(F)) = \lbrace aI : a^n = 1 \rbrace$ by statement 2 of [[grp.linear.centre-of-gl]].

*Statement 3.* $g \cdot \langle v \rangle = \langle v \rangle$ means $gv \in \langle v \rangle$, that is $gv = \lambda v$ for some $\lambda \in F$; and $\lambda \ne 0$ because $g$ is invertible and $v \ne 0$. So the fixed points are the points $\langle v \rangle$ with $v \in E_\lambda(g)$ for some $\lambda \in F^\ast$. If $v \ne 0$ lies in $E_\lambda(g)$ and in $E_\mu(g)$ then $\lambda v = gv = \mu v$, so $\lambda = \mu$.

*Statement 4.* A $k$-dimensional subspace of $\mathbb{F}_q^n$ has $q^k - 1$ non-zero vectors; each of its points contains $q - 1$ of them, and different points share none. That gives $(q^k - 1)/(q - 1)$ points; take $k = n$ for the whole space and $k = 2$ for a line. The number of lines is the number of two-dimensional subspaces, given by [[grp.linear.counting-subspaces]] with $k = 2$. By statement 1 of [[grp.linear.points-and-hyperplanes]] (whose proof does not use the present statement) the hyperplanes are in bijection with the points. Fix a point $x$. Each of the other $N - 1 = (q^n - q)/(q - 1)$ points lies on exactly one line through $x$, by statement 1, and each line through $x$ contains $q$ points other than $x$; so there are $(q^n - q)/(q(q - 1)) = (q^{n-1} - 1)/(q - 1)$ lines through $x$. The count of fixed points is statement 3 together with the count of points of each $E_\lambda(g)$. $\blacksquare$

*Uses.* [[grp.linear.kernel-on-lines]], [[grp.linear.centre-of-gl]], [[grp.linear.counting-subspaces]], [[grp.linear.psl-inside-pgl]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.sl-two-transitive-on-points.proof-extend-to-a-basis-and-fix-the-determinant of=grp.linear.sl-two-transitive-on-points check=attacked -->
**Proof A: extend to a basis and fix the determinant.**

*Idea.* Two distinct points are two independent vectors, and independent vectors can be completed to a basis. One matrix carries one basis to another; its determinant can be brought to $1$ by rescaling one basis vector, which does not change the point that vector spans.

*Statement 1.* Write $x_i = \langle v_i \rangle$ and $y_i = \langle u_i \rangle$ for $i = 1, 2$. Since $x_1 \ne x_2$, the vectors $v_1, v_2$ are independent; extend them to a basis $v_1, \dots, v_n$ of $F^n$. In the same way extend $u_1, u_2$ to a basis $u_1, \dots, u_n$. By [[grp.linear.regular-action-on-bases]] there is $A \in GL_n(F)$ with $Av_i = u_i$ for every $i$. Put $\delta = \det A \ne 0$. The list $\delta^{-1}u_1, u_2, \dots, u_n$ is still a basis, so there is $A' \in GL_n(F)$ with $A'v_1 = \delta^{-1}u_1$ and $A'v_i = u_i$ for $i \ge 2$. Now $A' = AD$, where $D$ is the linear map with $Dv_1 = \delta^{-1}v_1$ and $Dv_i = v_i$ for $i \ge 2$; in the basis $v_1, \dots, v_n$ the matrix of $D$ is $\mathrm{diag}(\delta^{-1}, 1, \dots, 1)$, so $\det D = \delta^{-1}$ and $\det A' = \det A \cdot \det D = 1$. And $A' \cdot x_1 = \langle \delta^{-1}u_1 \rangle = y_1$, $A' \cdot x_2 = \langle u_2 \rangle = y_2$.

$GL_n(F)$ contains $SL_n(F)$ and acts by the same rule, so it is $2$-transitive too. $PGL_n(F)$ and $PSL_n(F)$ act through the images of the same matrices, so they are $2$-transitive.

*Statement 2.* Let a group $G$ act $2$-transitively on a set $X$ with at least two points, and let $B$ be a block with at least two points, say $x \ne y$ in $B$. Let $z \in X$, $z \ne x$. By $2$-transitivity some $g \in G$ has $g \cdot x = x$ and $g \cdot y = z$. Then $x \in gB \cap B$, so $gB = B$ by the definition of a block, and $z = g \cdot y \in B$. So $B = X$. The only blocks are therefore the one-point sets and $X$, and the action, which is transitive because it is $2$-transitive, is primitive. This is [[grp.permutations.two-transitive-is-primitive]], proved here because it is short. $\blacksquare$

*Uses.* [[grp.linear.regular-action-on-bases]], [[grp.permutations.k-transitive]], [[grp.permutations.block]], [[grp.permutations.primitive-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.sl-two-transitive-on-points.proof-a-point-stabiliser-moves-the-other-points of=grp.linear.sl-two-transitive-on-points check=attacked -->
**Proof B of statement 1: clear a column, then work inside the stabiliser of a point.**

*Idea.* Elementary transvections clear the coordinates of a vector one at a time, as in row reduction, so they move any point to $\langle e_1 \rangle$. The matrices of determinant $1$ that fix $\langle e_1 \rangle$ still move every other point to $\langle e_2 \rangle$. A transitive action whose point stabiliser is transitive on the remaining points is $2$-transitive.

*Step 1: every point can be moved to $\langle e_1 \rangle$, for every $n \ge 2$.* Let $v = (v_1, \dots, v_n) \ne 0$. Left multiplication by $E_{ij}(c)$ adds $c$ times coordinate $j$ to coordinate $i$. If $v_1 = 0$, choose $j$ with $v_j \ne 0$ and replace $v$ by $E_{1j}(1)v$, whose first coordinate is $v_j \ne 0$. Then for each $i \ge 2$ in turn apply $E_{i1}(-v_i/v_1)$, which makes coordinate $i$ zero and changes no other coordinate. The result is $v_1 e_1$. So some product $h$ of elementary transvections has $h \cdot \langle v \rangle = \langle e_1 \rangle$, and $h \in SL_n(F)$ because each $E_{ij}(c)$ has determinant $1$.

*Step 2: the stabiliser $S$ of $\langle e_1 \rangle$ in $SL_n(F)$ moves every other point to $\langle e_2 \rangle$.* Let $\langle v \rangle \ne \langle e_1 \rangle$ and write $v = (v_1, v')$ with $v'$ the column of the last $n - 1$ coordinates; $v' \ne 0$, since otherwise $v \in \langle e_1 \rangle$. Use the block notation of [[grp.linear.point-stabiliser-structure]]. First bring $v'$ to a multiple $c\,e'_1$ of the first basis vector of $F^{n-1}$, with $c \ne 0$. If $n = 2$, $v' = (c)$ already. If $n \ge 3$, Step 1 in $F^{n-1}$ gives $A \in SL_{n-1}(F)$ with $Av' = c\,e'_1$, and the block matrix with $a = 1$, $u = 0$ and this $A$ lies in $S$ and sends $v$ to $(v_1, c, 0, \dots, 0)$. Next, the matrix $q_u$ with $u = (-v_1/c, 0, \dots, 0)$ lies in $S$ and sends $(v_1, c, 0, \dots, 0)$ to $(v_1 - v_1, c, 0, \dots, 0) = c\,e_2$. So some $s \in S$ has $s \cdot \langle v \rangle = \langle e_2 \rangle$.

*Step 3.* Let $(x_1, x_2)$ be an ordered pair of distinct points. By Step 1 some $h \in SL_n(F)$ has $h \cdot x_1 = \langle e_1 \rangle$; then $h \cdot x_2 \ne \langle e_1 \rangle$, and by Step 2 some $s \in S$ has $sh \cdot x_2 = \langle e_2 \rangle$, while $sh \cdot x_1 = s \cdot \langle e_1 \rangle = \langle e_1 \rangle$. So $g_1 = sh$ carries $(x_1, x_2)$ to $(\langle e_1 \rangle, \langle e_2 \rangle)$. Likewise some $g_2 \in SL_n(F)$ carries $(y_1, y_2)$ to $(\langle e_1 \rangle, \langle e_2 \rangle)$, and $g_2^{-1} g_1$ carries $(x_1, x_2)$ to $(y_1, y_2)$. $\blacksquare$

*Uses.* [[grp.linear.point-stabiliser-structure]] (statement 1, for the shape of the matrices of $S$), [[grp.permutations.k-transitive-by-stabilisers]] (Step 3 is its case $k = 2$, proved inline).
*Packaging.* Direct; Step 2 calls Step 1 in dimension $n - 1$.

**Comparing the two proofs.** Proof A chooses bases and never looks at a matrix entry; Proof B writes the group element as a product of named matrices and never chooses a basis. They are less far apart than they look: clearing a column by elementary transvections is a way of producing the matrix that Proof A obtains from the regular action on bases, so the two share the idea "move the configuration to a standard one by a matrix of determinant $1$", and differ in how the matrix is found. What Proof A shows that Proof B hides is the reason the determinant is no obstacle: a point does not notice a rescaling of its spanning vector. What Proof B shows that Proof A hides is which elements do the work: transvections alone move any point to any other, and inside the stabiliser of $\langle e_1 \rangle$ the subgroup $Q$ of [[grp.linear.point-stabiliser-structure]] slides a point along the line joining it to $\langle e_1 \rangle$. Proof A generalises to triples and to frames ([[grp.linear.collinear-triples]], [[grp.linear.projective-frames]]). Proof B is the pattern "transitive, with a transitive point stabiliser" used for affine groups ([[grp.linear.affine-two-transitive]]), and its Step 2 is what Iwasawa's criterion looks at ([[grp.linear.iwasawa]]).

<!-- unit: kind=proof id=grp.linear.point-stabiliser-structure.proof-read-off-the-first-column of=grp.linear.point-stabiliser-structure check=attacked -->
**Proof: read off the first column, then multiply blocks.**

*Idea.* Fixing $\langle e_1 \rangle$ is a condition on the first column only. Everything else follows from the rule for multiplying two block matrices of this shape.

*Statement 1.* $g$ fixes $\langle e_1 \rangle$ exactly when $ge_1 = a e_1$ for some $a$, that is, when the first column of $g$ is $(a, 0, \dots, 0)$. Expanding the determinant along the first column gives $\det g = a \det A$, so such a matrix is invertible exactly when $a \ne 0$ and $A$ is invertible.

*Statement 2.* Block multiplication gives

$$\begin{pmatrix} a & u \\ 0 & A \end{pmatrix}\begin{pmatrix} a' & u' \\ 0 & A' \end{pmatrix} = \begin{pmatrix} aa' & au' + uA' \\ 0 & AA' \end{pmatrix}. \qquad (\ast)$$

So $g \mapsto (a, A)$ is a homomorphism to $F^\ast \times GL_{n-1}(F)$; it is surjective because the matrix with $u = 0$ and given $a$, $A$ lies in $P$. Its kernel is the set of matrices with $a = 1$ and $A = I$, which is $Q$. By $(\ast)$ with $a = 1$, $A' = I$: $q_u q_{u'} = q_{u + u'}$, and $u \mapsto q_u$ is a bijection onto $Q$, so it is an isomorphism from $(F^{n-1}, +)$. A kernel is a normal subgroup ([[grp.homs.kernel-normal]]) and $P/Q \cong F^\ast \times GL_{n-1}(F)$ by the first isomorphism theorem ([[grp.homs.first-isomorphism]]). The matrices of $P$ with $u = 0$ form a subgroup $L$ by $(\ast)$, $L \cap Q = \lbrace I \rbrace$, and by $(\ast)$ every element of $P$ is $q_{uA^{-1}}$ times the element of $L$ with the same $a$ and $A$; so $P = QL$ and $L$ is a complement ([[grp.products.complement]]).

*Statement 3.* By $(\ast)$ the inverse of $g$ has blocks $a^{-1}$, $-a^{-1}uA^{-1}$, $A^{-1}$. By $(\ast)$ again, $g q_w$ has blocks $a$, $aw + u$, $A$, and $g q_w g^{-1}$ has blocks $1$, $\ a(-a^{-1}uA^{-1}) + (aw + u)A^{-1} = awA^{-1}$, $\ I$.

*Statement 4.* For $v = (v_1, v')$, $q_u v = (v_1 + uv', v') = v + f(v)e_1$ with $f$ the form given by the row $(0, u)$; $f(e_1) = 0$, and $f \ne 0$ exactly when $u \ne 0$. So $q_u$, $u \ne 0$, is the transvection $t_{e_1, f}$, with direction $\langle e_1 \rangle$. Conversely a transvection with direction $\langle e_1 \rangle$ is $t_{ce_1, f}$ with $c \ne 0$ and $f$ a non-zero form vanishing at $e_1$ (the direction of a transvection is well defined by part 2 of [[grp.linear.transvection-properties]]); it sends $v$ to $v + cf(v)e_1$, and $cf$ is the row $(0, u)$ for some $u \ne 0$, so it is $q_u$. Each $q_u$ is upper triangular with ones on the diagonal, so it has determinant $1$.

*Statement 5.* The stabiliser of $g \cdot \langle e_1 \rangle$ is $gPg^{-1}$ by [[grp.actions.stabilisers-conjugate]], and conjugation by $g$ is an isomorphism from $P$ to $gPg^{-1}$, so $gQg^{-1}$ is an abelian normal subgroup of it. By part 1 of [[grp.linear.conjugacy-of-transvections]], $g\,t_{e_1, f}\,g^{-1} = t_{ge_1,\, f \circ g^{-1}}$, a transvection with direction $x$. Conversely let $t_{w, h}$ have direction $x$, so $w = c\,ge_1$ with $c \ne 0$; then $g^{-1} t_{w,h}\, g = t_{g^{-1}w,\, h \circ g} = t_{ce_1,\, h \circ g}$ has direction $\langle e_1 \rangle$ and lies in $Q$ by statement 4. So $gQg^{-1}$ is the set consisting of $I$ and the transvections with direction $x$, a description in which $g$ does not appear.

*Statement 6.* There are $q - 1$ choices of $a$, $q^{n-1}$ of $u$ and $|GL_{n-1}(\mathbb{F}_q)|$ of $A$. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.products.complement]], [[grp.linear.transvection]], [[grp.linear.transvection-properties]], [[grp.linear.conjugacy-of-transvections]], [[grp.actions.stabilisers-conjugate]].
*Packaging.* Direct. Normality of $Q$ is shown by exhibiting it as a kernel; statement 3 shows it a second time by a conjugation formula, which is the same computation $(\ast)$ and not a second idea.

<!-- unit: kind=proof id=grp.linear.collinear-triples.proof-reduce-to-a-line-or-a-frame-of-a-plane of=grp.linear.collinear-triples check=attacked -->
**Proof: three independent vectors, or two vectors and their sum.**

*Idea.* A non-collinear triple is three independent vectors, which extend to a basis. A collinear triple of distinct points is, after rescaling, two independent vectors and their sum, which also extend to a basis. In both cases a matrix carrying one basis to the other carries the triple, and a basis vector not needed for the triple is rescaled to make the determinant $1$.

*Collinear means dependent.* For non-zero $v_1, v_2, v_3 \in F^n$: the points $\langle v_i \rangle$ lie in a common two-dimensional subspace exactly when $v_1, v_2, v_3$ are linearly dependent. (If they lie in a two-dimensional subspace, three vectors in it are dependent. If they are dependent, they span a subspace of dimension at most $2$, which lies in a two-dimensional subspace because $n \ge 2$.) So $(\langle e_1 \rangle, \langle e_2 \rangle, \langle e_3 \rangle)$ is non-collinear, using $n \ge 3$, and $(\langle e_1 \rangle, \langle e_2 \rangle, \langle e_1 + e_2 \rangle)$ is a collinear triple of distinct points. By statement 1 of [[grp.linear.projective-space-action]] no element of $GL_n(F)$ carries a collinear triple to a non-collinear one or back.

*Non-collinear triples.* Let $(\langle v_1 \rangle, \langle v_2 \rangle, \langle v_3 \rangle)$ and $(\langle u_1 \rangle, \langle u_2 \rangle, \langle u_3 \rangle)$ be non-collinear. Then $v_1, v_2, v_3$ are independent; extend to a basis $v_1, \dots, v_n$, and likewise $u_1, \dots, u_n$. Let $A$ be the matrix with $Av_i = u_i$ ([[grp.linear.regular-action-on-bases]]) and $\delta = \det A$. As in Proof A of [[grp.linear.sl-two-transitive-on-points]], the matrix $A'$ with $A'v_1 = \delta^{-1}u_1$ and $A'v_i = u_i$ for $i \ge 2$ has determinant $1$, and it carries $\langle v_i \rangle$ to $\langle u_i \rangle$ for $i = 1, 2, 3$.

*Collinear triples.* Let $(x_1, x_2, x_3)$ be a collinear triple of distinct points. Choose $v_1, v_2$ spanning $x_1, x_2$ and $w$ spanning $x_3$. The line containing the three points is $\langle v_1, v_2 \rangle$ (statement 1 of the definition), so $w = \alpha v_1 + \beta v_2$. If $\beta = 0$ then $x_3 = x_1$, and if $\alpha = 0$ then $x_3 = x_2$; so $\alpha, \beta \ne 0$. Replace $v_1$ by $\alpha v_1$ and $v_2$ by $\beta v_2$: now $x_1 = \langle v_1 \rangle$, $x_2 = \langle v_2 \rangle$, $x_3 = \langle v_1 + v_2 \rangle$. Extend $v_1, v_2$ to a basis $v_1, v_2, v_3, \dots, v_n$; here $n \ge 3$ guarantees that there is a $v_3$. Do the same for a second such triple $(y_1, y_2, y_3)$, obtaining a basis $u_1, \dots, u_n$ with $y_1 = \langle u_1 \rangle$, $y_2 = \langle u_2 \rangle$, $y_3 = \langle u_1 + u_2 \rangle$. Let $Av_i = u_i$ for all $i$ and $\delta = \det A$, and let $A'$ be the matrix with $A'v_3 = \delta^{-1}u_3$ and $A'v_i = u_i$ for $i \ne 3$. As before $\det A' = 1$. Since $A'$ agrees with $A$ on $v_1$ and $v_2$, it sends $x_1 \mapsto y_1$, $x_2 \mapsto y_2$ and $x_3 = \langle v_1 + v_2 \rangle \mapsto \langle u_1 + u_2 \rangle = y_3$.

*Statement 2.* Each of the two sets is carried to itself by $GL_n(F)$ and is a single orbit of the subgroup $SL_n(F)$, hence a single orbit of $GL_n(F)$. $PSL_n(F)$ and $PGL_n(F)$ have the same orbits as $SL_n(F)$ and $GL_n(F)$. Two orbits on triples of distinct points means that the action is not $3$-transitive.

*Statement 3.* Choose $x_1$ in $N$ ways and $x_2 \ne x_1$ in $N - 1$ ways. The line through them has $q + 1$ points, so $x_3$ can be chosen on it in $q - 1$ ways and off it in $N - (q + 1)$ ways. $\blacksquare$

*Uses.* [[grp.linear.projective-space-action]], [[grp.linear.regular-action-on-bases]], [[grp.linear.sl-two-transitive-on-points.proof-extend-to-a-basis-and-fix-the-determinant]].
*Packaging.* Direct, in two cases. One proof is given: the collinear case is the adapted-pair argument of Proof B of [[grp.linear.pgl2-sharply-three-transitive]] carried out on a line of the larger space, and the non-collinear case is Proof A above with three vectors; no second idea was found.

<!-- unit: kind=proof id=grp.linear.projective-frames.proof-rescale-the-basis-vectors of=grp.linear.projective-frames check=attacked -->
**Proof A: rescale the basis vectors until their sum hits the last point.**

*Idea.* The first $n$ points of a frame give a basis, with each vector free up to its own scalar. The last point ties the $n$ scalars together, leaving one common scalar; and a matrix is determined by what it does to a basis.

*Statement 1.* Choose $v_i$ spanning $x_i$ for $i \le n$, and $w$ spanning $x_{n+1}$. The points $x_1, \dots, x_n$ span $F^n$, so $v_1, \dots, v_n$ is a basis and $w = \alpha_1 v_1 + \dots + \alpha_n v_n$. If some $\alpha_j = 0$, then $w$ lies in the span of the $v_i$ with $i \ne j$, so the $n$ points $x_i$ ($i \ne j$) and $x_{n+1}$ lie in a subspace of dimension $n - 1$ and do not span $F^n$, against the definition of a frame. So every $\alpha_i \ne 0$, and $(\alpha_1 v_1, \dots, \alpha_n v_n)$ is as required: call such a list *adapted* to the frame. If $(v'_1, \dots, v'_n)$ is also adapted, then $v'_i = \lambda_i v_i$ with $\lambda_i \in F^\ast$ (taking $v_i$ adapted now), and $\sum_i \lambda_i v_i = \mu \sum_i v_i$ for some $\mu$, since both sums span $x_{n+1}$. Comparing coefficients in the basis $v_1, \dots, v_n$ gives $\lambda_i = \mu$ for every $i$.

*Statement 2, existence.* Let $(v_i)$ be adapted to $(x_1, \dots, x_{n+1})$ and $(u_i)$ adapted to $(y_1, \dots, y_{n+1})$. Both are bases, so there is $A \in GL_n(F)$ with $Av_i = u_i$ for all $i$ ([[grp.linear.regular-action-on-bases]]). Then $A \cdot x_i = y_i$ for $i \le n$, and $A \cdot x_{n+1} = \langle A(v_1 + \dots + v_n) \rangle = \langle u_1 + \dots + u_n \rangle = y_{n+1}$.

*Statement 2, uniqueness.* Let $B \in GL_n(F)$ also carry the first frame to the second. Then $(Bv_1, \dots, Bv_n)$ is adapted to the second frame: $Bv_i$ spans $y_i$, and $\sum_i Bv_i = B(\sum_i v_i)$ spans $y_{n+1}$. By statement 1, $Bv_i = \lambda u_i = \lambda A v_i$ for one $\lambda \in F^\ast$ and all $i$. So $B = \lambda A$ and $\pi(B) = \pi(A)$. Taking both frames equal, where the identity is one such element, shows that only scalar matrices fix every point of a frame.

*Statement 3.* The standard frame is a frame: $e_1, \dots, e_n$ is a basis, and replacing $e_j$ by $s = e_1 + \dots + e_n$ gives a basis again because the coefficient of $e_j$ in $s$ is not zero. An element of $PGL_n(F)$ carries frames to frames, because matrices carry bases to bases. By statement 2 the map sending $g \in PGL_n(F)$ to the image of the standard frame under $g$ is a bijection from $PGL_n(F)$ to the set of ordered projective frames. $\blacksquare$

*Uses.* [[grp.linear.regular-action-on-bases]], [[grp.linear.projective-groups]].
*Packaging.* Direct. For $n = 2$ this is, word for word, Proof B of [[grp.linear.pgl2-sharply-three-transitive]].

<!-- unit: kind=proof id=grp.linear.projective-frames.proof-count-the-frames-over-a-finite-field of=grp.linear.projective-frames check=attacked -->
**Proof B of statements 2 and 3, over $\mathbb{F}_q$ only: a trivial stabiliser and a count.**

*Idea.* Only the identity of $PGL_n(\mathbb{F}_q)$ fixes the standard frame, so its orbit has $|PGL_n(\mathbb{F}_q)|$ frames. Counting all frames directly gives the same number, so the orbit is everything.

*The stabiliser of the standard frame.* If $g \in GL_n(F)$ fixes each $\langle e_i \rangle$ then $ge_i = d_i e_i$, so $g$ is diagonal. If it also fixes $\langle e_1 + \dots + e_n \rangle$ then $\sum_i d_i e_i = \lambda \sum_i e_i$ for some $\lambda$, so every $d_i = \lambda$ and $g = \lambda I$. So the stabiliser of the standard frame in $PGL_n(F)$ is trivial, and over $\mathbb{F}_q$ the orbit of the standard frame has exactly $|PGL_n(\mathbb{F}_q)|$ elements ([[grp.actions.orbit-stabiliser]]), all of them frames.

*The number of frames.* A frame is built in two steps. First choose $(x_1, \dots, x_n)$ spanning $\mathbb{F}_q^n$. Each such list of points comes from exactly $(q - 1)^n$ ordered bases $(v_1, \dots, v_n)$, one for each choice of a spanning vector in each point, so there are $|GL_n(\mathbb{F}_q)|/(q - 1)^n$ lists ([[grp.linear.regular-action-on-bases]] counts the ordered bases). Then choose $x_{n+1} = \langle w \rangle$ with $w = \sum_i \alpha_i v_i$. For each $j$, the vectors $v_i$ ($i \ne j$) together with $w$ form a basis exactly when $\alpha_j \ne 0$. So $(x_1, \dots, x_{n+1})$ is a frame exactly when every $\alpha_i \ne 0$: that is $(q - 1)^n$ vectors $w$, hence $(q - 1)^{n-1}$ points. Altogether there are

$$\frac{|GL_n(\mathbb{F}_q)|}{(q - 1)^n} \cdot (q - 1)^{n-1} = \frac{|GL_n(\mathbb{F}_q)|}{q - 1} = |PGL_n(\mathbb{F}_q)|$$

frames. This is statement 3.

*Conclusion.* The orbit of the standard frame is a set of $|PGL_n(\mathbb{F}_q)|$ frames inside a set of $|PGL_n(\mathbb{F}_q)|$ frames, so it is the set of all frames: the action on frames is transitive. The stabiliser of any frame is then conjugate to the stabiliser of the standard frame ([[grp.actions.stabilisers-conjugate]]), so it is trivial. A transitive action with trivial stabilisers has exactly one group element carrying any given point to any other, which is statement 2. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.actions.stabilisers-conjugate]], [[grp.linear.regular-action-on-bases]], [[grp.linear.order-of-gl]], [[tech.compare-sizes-to-force-equality]].
*Packaging.* Direct; an inclusion of finite sets of equal size.

**Comparing the two proofs.** The ideas differ. Proof A constructs the matrix and works over every field; it shows where the number $n + 1$ comes from ($n$ points leave $n$ independent scalars free and one more point ties them to one). Proof B constructs nothing: it finds the stabiliser of one frame, counts, and lets the count give transitivity. It needs a finite field, and it shows what Proof A hides, that the order of $PGL_n(\mathbb{F}_q)$ can be read as a count of configurations of points: for $P^2(\mathbb{F}_2)$, $7 \cdot 6 \cdot 4 \cdot 1 = 168$. The first paragraph of Proof B (the stabiliser of the standard frame) is valid over any field and is the uniqueness half of Proof A in coordinates. Proof A generalises to infinite fields; Proof B generalises to any situation where a stabiliser and a count are available, as in [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]] read backwards.

<!-- unit: kind=proof id=grp.linear.points-and-hyperplanes.proof-eigenlines-of-a-matrix-and-of-its-transpose of=grp.linear.points-and-hyperplanes check=attacked -->
**Proof: hyperplanes are kernels of rows, and rows are moved by the inverse transpose.**

*Idea.* A hyperplane is the kernel of a row, determined up to a scalar, so hyperplanes are the points of a second copy of projective space, on which $g$ acts as $g^{-T}$. Fixed hyperplanes are then eigenlines of the transpose, and a matrix and its transpose have eigenspaces of equal dimensions. A point stabiliser, though, fixes no hyperplane when $n \ge 3$.

*The automorphism.* $(gh)^{-T} = (h^{-1}g^{-1})^T = (g^{-1})^T (h^{-1})^T = g^{-T}h^{-T}$, and $(g^{-T})^{-T} = g$; so $g \mapsto g^{-T}$ is a homomorphism that is its own inverse.

*Statement 1.* Let $H$ be a hyperplane. Choose a basis of $H$ and one more vector $w$ to make a basis of $F^n$, and let $f$ be the form that vanishes on the basis of $H$ and has $f(w) = 1$. Then $H \subseteq \ker f$, and both have dimension $n - 1$, so $H = \ker f$. If also $H = \ker f'$, put $c = f'(w)$; the form $f' - cf$ vanishes on $H$ and at $w$, so it is $0$, and $c \ne 0$ because $f' \ne 0$. So $f$ is unique up to a non-zero scalar, and $\delta$ is well defined. It is injective because $\langle f^T \rangle = \langle f'^T \rangle$ means $f' = cf$, which gives $\ker f' = \ker f$; it is surjective because every non-zero row has a kernel of dimension $n - 1$. For $g \in GL_n(F)$,

$$g \cdot \ker f = \lbrace gv : f(v) = 0 \rbrace = \lbrace w : f(g^{-1}w) = 0 \rbrace = \ker(fg^{-1}),$$

where $fg^{-1}$ is the product of the row $f$ with the matrix $g^{-1}$. Its transpose is $(g^{-1})^T f^T = g^{-T} f^T$. So $\delta(g \cdot \ker f) = \langle g^{-T}f^T \rangle = g^{-T} \cdot \delta(\ker f)$.

*Statement 2.* By statement 1, $g$ fixes $H = \ker f$ exactly when $g^{-T}$ fixes the point $\langle f^T \rangle$, that is, when $f^T$ is an eigenvector of $g^{-T}$ (statement 3 of [[grp.linear.projective-space-action]]). Now $g^{-T}z = \mu z$ is the same as $g^T z = \mu^{-1} z$. So $\delta$ restricts to a bijection from the hyperplanes fixed by $g$ to the points of the eigenspaces $E_\lambda(g^T)$, $\lambda \in F^\ast$. For each $\lambda$,

$$\dim E_\lambda(g^T) = n - \mathrm{rank}\big((g - \lambda I)^T\big) = n - \mathrm{rank}(g - \lambda I) = \dim E_\lambda(g),$$

because a matrix and its transpose have the same rank. Choose for each $\lambda$ a linear isomorphism $E_\lambda(g) \to E_\lambda(g^T)$; it carries the points of the first space bijectively to the points of the second. Since no point lies in two eigenspaces of one matrix, these bijections fit together to a bijection from the fixed points of $g$ to the points of the spaces $E_\lambda(g^T)$, and composing with $\delta^{-1}$ gives a bijection to the fixed hyperplanes of $g$. Over $\mathbb{F}_q$ both sets are finite, so they have the same number of elements.

*Statement 3.* For $n = 2$ a hyperplane is a one-dimensional subspace, that is a point, and $g \cdot H = gH$ is the action on points. Let $n \ge 3$ and suppose $\varphi$ exists. Let $S$ be the stabiliser of $\langle e_1 \rangle$ in $SL_n(F)$ and $H_0 = \varphi(\langle e_1 \rangle) = \ker f$. For $g \in S$, $g \cdot H_0 = \varphi(g \cdot \langle e_1 \rangle) = H_0$. So every $g \in S$ fixes $H_0$; applying this to $g^{-1} \in S$ and using $g^{-1} \cdot \ker f = \ker(fg)$ gives: for every $g \in S$ there is $c_g \in F^\ast$ with $fg = c_g f$. Write $f = (f_1, f')$ with $f'$ a row of length $n - 1$.

Take $g = q_u \in S$ ([[grp.linear.point-stabiliser-structure]]): $fq_u = (f_1, f_1 u + f')$. If $f_1 \ne 0$, comparing first entries gives $c_g = 1$ and then $f_1 u = 0$ for every row $u$, which is false for $u \ne 0$. So $f_1 = 0$ and $f' \ne 0$. Choose $i$ with $f'_i \ne 0$ and $j \ne i$ among the indices $1, \dots, n - 1$; this needs $n - 1 \ge 2$. Take $g \in S$ with blocks $a = 1$, $u = 0$, $A = E_{ij}(1) \in SL_{n-1}(F)$. Then $fg = (0, f'E_{ij}(1))$, and right multiplication by $E_{ij}(1)$ adds entry $i$ to entry $j$: $f'E_{ij}(1)$ has entry $i$ equal to $f'_i$ and entry $j$ equal to $f'_j + f'_i$. From $fg = c_g f$, entry $i$ gives $c_g = 1$, and then entry $j$ gives $f'_i = 0$, a contradiction. So no $\varphi$ exists.

A bijection that is equivariant for $GL_n(F)$ is equivariant for its subgroup $SL_n(F)$; and $PGL_n(F)$ and $PSL_n(F)$ act on both sets through the matrices of $GL_n(F)$ and $SL_n(F)$. So none of the four groups has such a bijection. $\blacksquare$

*Uses.* [[grp.linear.projective-space-action]], [[grp.linear.point-stabiliser-structure]], [[grp.actions.equivariant-map]], [[grp.actions.stabilisers-under-equivariant-maps]] (the step "$S$ fixes $\varphi(\langle e_1 \rangle)$", proved inline).
*Packaging.* Statements 1 and 2 direct; statement 3 by contradiction. One proof is given. Over $\mathbb{F}_q$ there is also a proof using incidence. Let $M$ be the rational matrix with one row per point and one column per hyperplane, with entry $1$ for incidence and $0$ otherwise. The diagonal entries of $MM^T$ are $r=(q^{n-1}-1)/(q-1)$, the number of hyperplanes through a point. The off-diagonal entries are $s=(q^{n-2}-1)/(q-1)$, the number through the line spanned by two distinct points. Both counts follow by counting nonzero linear forms on the corresponding quotient and dividing by $q-1$. Thus $MM^T=(r-s)I+sJ$, where $J$ is the all-ones matrix. It is positive definite since $r-s=q^{n-2}>0$ and $s\ge0$. The point and hyperplane counts agree, so $M$ is square and invertible. It intertwines the permutation matrices of the two actions, by preservation of incidence. Those matrices therefore have the same trace, which counts their fixed objects.

<!-- unit: kind=proof id=grp.linear.fano-plane.proof-a-collineation-is-additive of=grp.linear.fano-plane check=attacked,script -->
**The facts about the plane, and Proof A: a collineation is additive.**

*The plane.* Over $\mathbb{F}_2$ a one-dimensional subspace is $\lbrace 0, x \rbrace$, so points are non-zero vectors; a two-dimensional subspace is $\lbrace 0, x, y, x + y \rbrace$ with $x \ne y$ non-zero, so the line through $x$ and $y$ is $\lbrace x, y, x + y \rbrace$. By statement 4 of [[grp.linear.projective-space-action]] with $q = 2$, $n = 3$ there are $7$ points and $7$ lines, $3$ points on a line and $3$ lines through a point; by statement 1 two points lie on one line and two lines meet in one point. By the same statement 1, each $g \in GL_3(\mathbb{F}_2)$ carries lines to lines, so it acts as a collineation; and different matrices send some basis vector, hence some point, to different places.

*Idea of Proof A.* The lines record addition: the third point of the line through $x$ and $y$ is $x + y$. A permutation that respects lines therefore respects sums, and an additive bijection of $\mathbb{F}_2^3$ is linear.

Let $\sigma$ be a collineation, and extend it to all of $\mathbb{F}_2^3$ by $\sigma(0) = 0$. Claim: $\sigma(x + y) = \sigma(x) + \sigma(y)$ for all $x, y \in \mathbb{F}_2^3$.

- If $x = 0$ or $y = 0$, both sides are equal because $\sigma(0) = 0$.
- If $x = y \ne 0$: $\sigma(x + x) = \sigma(0) = 0 = \sigma(x) + \sigma(x)$, since every vector is its own negative.
- If $x \ne y$ are both non-zero: $\lbrace x, y, x + y \rbrace$ is a line, so its image $\lbrace \sigma(x), \sigma(y), \sigma(x + y) \rbrace$ is a line containing the distinct points $\sigma(x)$ and $\sigma(y)$. The only line through them is $\lbrace \sigma(x), \sigma(y), \sigma(x) + \sigma(y) \rbrace$. Since $\sigma$ is injective, $\sigma(x + y)$ is the third point: $\sigma(x + y) = \sigma(x) + \sigma(y)$.

So $\sigma$ is additive. The only scalars are $0$ and $1$, and $\sigma(0 \cdot x) = 0 = 0 \cdot \sigma(x)$, $\sigma(1 \cdot x) = 1 \cdot \sigma(x)$; so $\sigma$ is linear. It is a bijection of $\mathbb{F}_2^3$. So $\sigma$ is $x \mapsto gx$ for a matrix $g \in GL_3(\mathbb{F}_2)$, whose columns are $\sigma(e_1), \sigma(e_2), \sigma(e_3)$. $\blacksquare$

*Uses.* [[grp.linear.projective-space-action]], [[grp.linear.general-linear-group]].
*Packaging.* Direct, by cases on $x, y$.

<!-- unit: kind=proof id=grp.linear.fano-plane.proof-count-ordered-triangles of=grp.linear.fano-plane check=attacked,script -->
**Proof B: count ordered triangles.**

*Idea.* A collineation that fixes three non-collinear points fixes all seven, so a collineation is determined by the images of three non-collinear points. That leaves room for at most $7 \cdot 6 \cdot 4 = 168$ collineations, and the matrices already supply $168$.

*Inverses.* Let $\sigma$ be a collineation. It sends different lines to different lines, because it is injective on points. So it permutes the finite set of seven lines, every line is $\sigma(\ell)$ for some line $\ell$, and $\sigma^{-1}$ carries lines to lines. Hence if $\sigma(a), \sigma(b), \sigma(c)$ lie on a line $m$, then $a, b, c$ lie on the line $\sigma^{-1}(m)$: a collineation carries non-collinear triples to non-collinear triples. Composites and inverses of collineations are collineations, so they form a group.

*Three fixed points force seven.* Let $\rho$ be a collineation fixing three non-collinear points $a, b, c$. The line through $a$ and $b$ is $\lbrace a, b, a + b \rbrace$; its image is a line containing $a$ and $b$, so it is the same line, and $\rho$ fixes its third point $a + b$. In the same way $\rho$ fixes $a + c$ and $b + c$. Finally $a \ne b + c$ because the triple is not collinear, and the third point of the line through $a$ and $b + c$ is $a + b + c$; so $\rho$ fixes it. Since $a, b, c$ are independent, the seven vectors $a, b, c, a + b, a + c, b + c, a + b + c$ are all the non-zero vectors. So $\rho$ is the identity.

*The count.* Send a collineation $\sigma$ to the triple $(\sigma(e_1), \sigma(e_2), \sigma(e_3))$, which is non-collinear. If $\sigma$ and $\tau$ have the same triple, then $\tau^{-1}\sigma$ is a collineation fixing $e_1, e_2, e_3$, so $\sigma = \tau$. So the number of collineations is at most the number of non-collinear ordered triples, which is $7 \cdot 6 \cdot 4 = 168$ (statement 3 of [[grp.linear.collinear-triples]] with $N = 7$, $q = 2$; or directly: $7$ choices, then $6$, then the $4$ points off the line through the first two). The $168$ matrices of $GL_3(\mathbb{F}_2)$ give $168$ different collineations ([[grp.linear.order-of-gl]]). So there are exactly $168$ collineations and all come from matrices. $\blacksquare$

*Uses.* [[grp.linear.order-of-gl]], [[grp.linear.collinear-triples]], [[tech.compare-sizes-to-force-equality]].
*Packaging.* Direct; an upper bound met by a lower bound.

**Comparing the two proofs.** The ideas differ. Proof A shows why a collineation is a matrix: the lines are the addition table of $\mathbb{F}_2^3$ in disguise. It needs no count and works unchanged for the points and lines of $P^{n-1}(\mathbb{F}_2)$ for every $n \ge 3$; it also shows that $GL_3(\mathbb{F}_2)$ is the automorphism group of the group $C_2^3$ seen through its subgroups of order $4$ ([[grp.linear.aut-of-elementary-abelian]]). It does not generalise to other fields as it stands: over $\mathbb{F}_4$ there are collineations that are additive and not linear (Exercise 15). Proof B uses the order of the group, and shows what Proof A hides: a collineation is pinned down by a triangle, which is the statement that the stabiliser of a frame is trivial ([[grp.linear.projective-frames]]; over $\mathbb{F}_2$ three non-collinear points determine the fourth point of a frame). Proof B is the pattern used to recognise groups acting on small configurations, as in [[grp.linear.psl2-f7-is-gl3-f2]].

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-fano-plane-and-a-point-stabiliser check=attacked,script -->
**Example (the Fano plane, and the stabiliser of a point).** Write the vector $(a, b, c) \in \mathbb{F}_2^3$ as $abc$. Each line of $P^2(\mathbb{F}_2)$ is the kernel of one of the seven non-zero forms:

| form | line | | form | line |
|---|---|---|---|---|
| $x_1$ | $\lbrace 010, 001, 011 \rbrace$ | | $x_1 + x_2$ | $\lbrace 110, 001, 111 \rbrace$ |
| $x_2$ | $\lbrace 100, 001, 101 \rbrace$ | | $x_1 + x_3$ | $\lbrace 101, 010, 111 \rbrace$ |
| $x_3$ | $\lbrace 100, 010, 110 \rbrace$ | | $x_2 + x_3$ | $\lbrace 100, 011, 111 \rbrace$ |
| $x_1 + x_2 + x_3$ | $\lbrace 110, 101, 011 \rbrace$ | | | |

Let $P$ be the stabiliser of the point $100$ in $GL_3(\mathbb{F}_2)$. The action on the seven points is transitive, so $|P| = 168/7 = 24$ ([[grp.actions.orbit-stabiliser]]), in agreement with statement 6 of [[grp.linear.point-stabiliser-structure]]: $2^2 \cdot 1 \cdot |GL_2(\mathbb{F}_2)| = 4 \cdot 6$. On points, $P$ has the orbits $\lbrace 100 \rbrace$ and the six other points (Step 2 of Proof B of [[grp.linear.sl-two-transitive-on-points]]). On lines, $P$ permutes the three lines through $100$ (the kernels of $x_2$, $x_3$, $x_2 + x_3$) and the four lines not through $100$:

$$\ell_1 = \lbrace 010, 001, 011 \rbrace,\quad \ell_2 = \lbrace 110, 001, 111 \rbrace,\quad \ell_3 = \lbrace 101, 010, 111 \rbrace,\quad \ell_4 = \lbrace 110, 101, 011 \rbrace .$$

*$P$ is isomorphic to $S_4$.* An element of $P$ that fixes each of $\ell_1, \dots, \ell_4$ fixes the point where two of them meet. The six meeting points are $\ell_1 \cap \ell_2 = 001$, $\ell_1 \cap \ell_3 = 010$, $\ell_1 \cap \ell_4 = 011$, $\ell_2 \cap \ell_3 = 111$, $\ell_2 \cap \ell_4 = 110$, $\ell_3 \cap \ell_4 = 101$: all six points other than $100$. So such an element fixes all seven points and is the identity. The action of $P$ on $\lbrace \ell_1, \ell_2, \ell_3, \ell_4 \rbrace$ is therefore faithful, and a group of order $24$ acting faithfully on four objects is all of $S_4$.

*The normal subgroup $Q$.* Here $Q = \lbrace q_u : u \in \mathbb{F}_2^2 \rbrace$ has order $4$ and each $q_u$ is its own inverse, so $Q \cong V_4$; and $P/Q \cong \mathbb{F}_2^\ast \times GL_2(\mathbb{F}_2) \cong S_3$. Under the isomorphism with $S_4$, $Q$ is the Klein four-group of double transpositions (the script lists the four permutations), and $P/Q \cong S_3$ is the quotient of [[grp.permutations.s4-modulo-v4]].

<!-- unit: kind=example id=grp.linear.eg-two-classes-of-s4-in-gl3-f2 check=attacked,script -->
**Example (two kinds of subgroup $S_4$ in $GL_3(\mathbb{F}_2)$).** The stabiliser of a line $\ell$ of the Fano plane also has order $168/7 = 24$, since $GL_3(\mathbb{F}_2)$ is transitive on the seven lines (statement 3 of [[grp.linear.regular-action-on-bases]]). By statement 1 of [[grp.linear.points-and-hyperplanes]], $g$ fixes the line $\ker f$ exactly when $g^{-T}$ fixes the point $f^T$; so the automorphism $g \mapsto g^{-T}$ carries each line stabiliser onto a point stabiliser, and line stabilisers are isomorphic to $S_4$ too. Directly: the stabiliser of $\ell$ acts faithfully on the four points off $\ell$, because those four points contain three non-collinear ones (a line meets $\ell$, so it has at most two points off $\ell$) and a matrix fixing three independent vectors is $I$.

The seven point stabilisers are conjugate to one another and so are the seven line stabilisers ([[grp.actions.stabilisers-conjugate]]). They are fourteen different subgroups: a point stabiliser fixes exactly one point, so different points have different stabilisers, likewise for lines; and a point stabiliser fixes no line, having orbits of sizes $3$ and $4$ on lines. So no point stabiliser is conjugate to a line stabiliser: $GL_3(\mathbb{F}_2)$ has two conjugacy classes of subgroups isomorphic to $S_4$, with seven subgroups in each, exchanged by the automorphism $g \mapsto g^{-T}$. An inner automorphism carries every subgroup to a conjugate of itself, so $g \mapsto g^{-T}$ is not an inner automorphism of $GL_3(\mathbb{F}_2)$.

By the exhaustive search in the check script, these fourteen are all the subgroups of order $24$ of $GL_3(\mathbb{F}_2)$; that fact is computed there and not proved here.

<!-- unit: kind=example id=grp.linear.eg-small-projective-spaces check=attacked,script -->
**Example (the next projective spaces).** From statement 4 of [[grp.linear.projective-space-action]]:

- $P^2(\mathbb{F}_3)$ has $(27 - 1)/2 = 13$ points and $13$ lines; each line has $4$ points and each point lies on $(9 - 1)/2 = 4$ lines.
- $P^3(\mathbb{F}_2)$ has $15$ points, $\binom{4}{2}_2 = \frac{15 \cdot 7}{3 \cdot 1} = 35$ lines and $15$ planes. Each line has $3$ points, each point lies on $7$ lines, each plane is a Fano plane with $7$ points and $7$ lines, and each line lies in $3$ planes (the planes containing a line $W$ correspond to the $3$ points of the two-dimensional space $\mathbb{F}_2^4/W$). Counting incident pairs two ways: $35 \cdot 3 = 15 \cdot 7 = 105$ for points and lines, and $35 \cdot 3 = 15 \cdot 7 = 105$ for lines and planes.
- In a projective plane $P^2(\mathbb{F}_q)$ there are $q^2 + q + 1$ points and as many lines, $q + 1$ points on each line and $q + 1$ lines through each point.

<!-- unit: kind=example id=grp.linear.eg-element-of-order-seven check=attacked,script -->
**Example (an element of order $7$ moves the seven points in one cycle).** Let $C \in GL_3(\mathbb{F}_2)$ be the matrix with $Ce_1 = e_2$, $Ce_2 = e_3$, $Ce_3 = e_1 + e_2$, that is, with rows $(0, 0, 1)$, $(1, 0, 1)$, $(0, 1, 0)$. Following $100$:

$$100 \mapsto 010 \mapsto 001 \mapsto 110 \mapsto 011 \mapsto 111 \mapsto 101 \mapsto 100 .$$

So $C$ has order $7$ and permutes the seven points of the Fano plane in a single cycle. Every element $g$ of order $7$ does: its cycles on the seven points have length $1$ or $7$, and if $g$ fixed a point it would lie in the stabiliser of that point, a group of order $24$, which has no element of order $7$ ([[grp.cosets.lagrange]]). The matrix $C$ is multiplication by $t$ on $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3 + t + 1)$ in the basis $1, t, t^2$; elements of this kind are studied in [[grp.linear.singer-cycle]].

<!-- unit: kind=example id=grp.linear.eg-a-map-between-two-frames check=attacked,script -->
**Example (finding the map between two frames).** In $P^2(\mathbb{Q})$, find the element of $PGL_3(\mathbb{Q})$ carrying the standard frame to

$$\big(\langle (1, 0, 1) \rangle,\ \langle (0, 1, 1) \rangle,\ \langle (1, 1, 0) \rangle,\ \langle (1, 2, 4) \rangle\big).$$

Follow Proof A of [[grp.linear.projective-frames]]. Write the fourth vector in terms of the first three: $\alpha(1, 0, 1) + \beta(0, 1, 1) + \gamma(1, 1, 0) = (1, 2, 4)$ means $\alpha + \gamma = 1$, $\beta + \gamma = 2$, $\alpha + \beta = 4$. Adding, $\alpha + \beta + \gamma = 7/2$, so $\gamma = -1/2$, $\alpha = 3/2$, $\beta = 5/2$. All three are non-zero, which confirms that the four points form a frame (the first three vectors are independent: the determinant of the matrix with these columns is $-2$). An adapted basis is $\tfrac{3}{2}(1, 0, 1)$, $\tfrac{5}{2}(0, 1, 1)$, $-\tfrac{1}{2}(1, 1, 0)$; multiply all three by $2$. The matrix with these columns,

$$A = \begin{pmatrix} 3 & 0 & -1 \\ 0 & 5 & -1 \\ 3 & 5 & 0 \end{pmatrix},$$

sends $e_1, e_2, e_3$ to multiples of the first three vectors and $e_1 + e_2 + e_3$ to $(2, 4, 8) = 2(1, 2, 4)$. Its determinant is $30$. The answer is $\pi(A)$, and every matrix doing the same is a non-zero rational multiple of $A$.

<!-- unit: kind=example id=grp.linear.eg-collinear-points-stay-collinear check=attacked,script -->
**Non-example (three collinear points cannot be pulled apart).** In the Fano plane no matrix carries $(100, 010, 110)$ to $(100, 010, 001)$: a matrix fixing $100$ and $010$ is linear, so it sends $110 = 100 + 010$ to $100 + 010 = 110$. On the other hand four matrices fix all of $100, 010, 110$: the third column may be any of the four vectors outside $\lbrace 000, 100, 010, 110 \rbrace$. So for three collinear points the rule "a matrix is determined by the images of the points" fails in both directions: some targets cannot be reached, and those that can are reached more than once. Compare a frame of the Fano plane, $(100, 010, 001, 111)$: its image determines the matrix and can be any frame.

**Dropping hypotheses.** *"$n \ge 3$" in the theorem on triples:* for $n = 2$ there are no non-collinear triples, and $SL_2(F)$ need not be transitive on the collinear ones ([[grp.linear.false-psl2-three-transitive]]). *"Every $n$ of the points span" in the theorem on frames:* with distinct points only, both existence and uniqueness fail, as the non-example shows. *$PGL_n$ replaced by $PSL_n$ in the theorem on frames:* since $PGL_n(F)$ acts simply transitively on frames, the orbits of the subgroup $\pi(SL_n(F))$ on frames correspond to its cosets in $PGL_n(F)$, so their number is the index $|F^\ast/(F^\ast)^n|$ (statement 2 of [[grp.linear.psl-inside-pgl]]); $PSL_n(F)$ is transitive on frames only when every element of $F^\ast$ is an $n$-th power. *"$n \ge 3$" in statement 3 of the theorem on points and hyperplanes:* for $n = 2$ the two actions coincide.

<!-- unit: kind=false-statement id=grp.linear.false-pgl3-three-transitive check=attacked,script -->
**False: "For $n \ge 3$, $PGL_n(F)$ is $3$-transitive on the points of $P^{n-1}(F)$."**

*Why it is tempting.* $PGL_2(F)$ is sharply $3$-transitive on the projective line, $PGL_n(F)$ is $2$-transitive for every $n$, and a larger space seems to give more room. The argument that suggests itself: extend three points to a basis and map basis to basis.

*Witness.* $PGL_3(\mathbb{F}_2)$ has order $168$, and $P^2(\mathbb{F}_2)$ has $7 \cdot 6 \cdot 5 = 210$ ordered triples of distinct points; one orbit would need at least $210$ elements. Concretely, nothing carries $(100, 010, 110)$ to $(100, 010, 001)$ ([[grp.linear.eg-collinear-points-stay-collinear]]). This is the smallest witness, and by [[grp.linear.collinear-triples]] the statement fails for every $n \ge 3$ and every field.

*Where the argument fails.* At "extend three points to a basis": three distinct points are spanned by three vectors that are pairwise independent, and they need not be independent as a triple. Exercise 11 asks for this step in a written-out argument.

<!-- unit: kind=false-statement id=grp.linear.false-points-and-lines-equivalent check=attacked,script -->
**False: "The actions of $GL_3(\mathbb{F}_2)$ on the seven points and on the seven lines of the Fano plane are isomorphic."**

*Why it is tempting.* Both are $2$-transitive actions on seven objects, the stabilisers have order $24$ and are isomorphic to $S_4$ in both, every element fixes as many lines as points, and there is even a natural bijection $\delta$ between lines and points.

*Witness.* The stabiliser $P$ of the point $100$ has orbits of sizes $3$ and $4$ on the lines, so it fixes no line ([[grp.linear.eg-fano-plane-and-a-point-stabiliser]]). An equivariant bijection $\varphi$ from points to lines would make $\varphi(100)$ a line fixed by $P$.

*Where the argument fails.* The bijection $\delta$ satisfies $\delta(g \cdot H) = g^{-T} \cdot \delta(H)$, not $\delta(g \cdot H) = g \cdot \delta(H)$: it matches the two actions only after the group is twisted by an automorphism. And transitive actions are isomorphic when the stabilisers are conjugate subgroups, not when they are isomorphic groups ([[grp.actions.coset-actions-isomorphic-iff-conjugate]], [[grp.actions.false-isomorphic-stabilisers-isomorphic-actions]]); here the two kinds of $S_4$ are not conjugate ([[grp.linear.eg-two-classes-of-s4-in-gl3-f2]]).

<!-- unit: kind=false-statement id=grp.linear.false-same-fixed-points-means-equivalent check=attacked,script -->
**False: "If a finite group acts on two finite sets and every element fixes the same number of points in both, the two actions are isomorphic."**

*Why it is tempting.* The numbers of fixed points determine a great deal: the number of orbits of the group, and of every subgroup, on each set (by [[grp.actions.orbit-counting]]), hence the sizes of the sets and whether each action is transitive or $2$-transitive.

*Witness.* $GL_3(\mathbb{F}_2)$ on the points and on the lines of the Fano plane. Every element fixes as many lines as points (statement 2 of [[grp.linear.points-and-hyperplanes]]), and the actions are not isomorphic ([[grp.linear.false-points-and-lines-equivalent]]). The group has order $168$ and both sets have $7$ elements. The unit [[grp.actions.false-equal-fixed-point-counts-isomorphic]] gives an intransitive witness; this one shows that the statement fails even for two $2$-transitive actions.

*Where the argument fails.* An isomorphism of actions must match the fixed points of each *subgroup*, not only of each element. The subgroup $P$ fixes one point and no line, although each single element of $P$ fixes as many lines as points; what the element counts do force is that $P$ has as many orbits on lines as on points, namely two (Exercise 17).

<!-- unit: kind=false-statement id=grp.linear.false-sl-faithful-on-points check=attacked,script -->
**False: "$SL_n(F)$ acts faithfully on the points of $P^{n-1}(F)$."**

*Why it is tempting.* The matrices that fix every point are the scalars, and asking for determinant $1$ looks like a way of choosing one matrix out of each family of scalar multiples.

*Witness.* $-I \in SL_2(\mathbb{F}_3)$: it has determinant $(-1)^2 = 1$, it is not $I$ because $-1 \ne 1$ in $\mathbb{F}_3$, and it fixes all four points of $P^1(\mathbb{F}_3)$. This is the smallest witness: $SL_2(\mathbb{F}_2)$ acts faithfully. In general the kernel is $\lbrace aI : a^n = 1 \rbrace$, of order $\gcd(n, q - 1)$ over $\mathbb{F}_q$ ([[grp.linear.centre-of-gl]]); the statement is true exactly when $1$ is the only $n$-th root of unity in $F$, for example for $SL_3(\mathbb{F}_2)$, $SL_3(\mathbb{F}_3)$ and $SL_2(\mathbb{F}_4)$.

*Where the argument fails.* $\det(aI) = a^n$, not $a$. The group that acts faithfully is the quotient $PSL_n(F)$.

<!-- unit: kind=false-statement id=grp.linear.false-point-stabiliser-is-smaller-gl check=attacked,script -->
**False: "The stabiliser of a point of $P^{n-1}(\mathbb{F}_q)$ in $GL_n(\mathbb{F}_q)$ is isomorphic to $GL_{n-1}(\mathbb{F}_q)$."**

*Why it is tempting.* In $S_n$ the stabiliser of a point is $S_{n-1}$. A matrix fixing $\langle e_1 \rangle$ acts on the quotient space $\mathbb{F}_q^n/\langle e_1 \rangle$, which has dimension $n - 1$; and the matrices with first row and column $(1, 0, \dots, 0)$ are a copy of $GL_{n-1}(\mathbb{F}_q)$ inside the stabiliser.

*Witness.* $n = 2$, $q = 2$: the stabiliser of $10$ in $GL_2(\mathbb{F}_2)$ is $\lbrace I, E_{12}(1) \rbrace$, of order $2$, and $GL_1(\mathbb{F}_2)$ is trivial. The statement is false for every $n \ge 2$ and every $q$: the stabiliser has order $q^{n-1}(q - 1)\,|GL_{n-1}(\mathbb{F}_q)|$, which is larger than $|GL_{n-1}(\mathbb{F}_q)|$ because $q^{n-1} \ge 2$.

*Where the argument fails.* The map from the stabiliser to $GL_{n-1}(\mathbb{F}_q)$, sending a matrix to its block $A$, is a surjective homomorphism, and it is not injective: its kernel consists of the matrices with $A = I$, of which there are $q^{n-1}(q - 1)$. The first row is forgotten by the quotient space. The stabiliser is built from $Q$, $F^\ast$ and $GL_{n-1}$ as in [[grp.linear.point-stabiliser-structure]].

## Exercises

<!-- unit: kind=exercise id=x.grp.linear.projective-space.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find:

(a) the number of points and the number of lines of $P^2(\mathbb{F}_4)$, the number of points on each line, and the number of lines through each point;
(b) the number of points, of lines and of planes of $P^3(\mathbb{F}_3)$, and the number of lines through each point;
(c) the number of pairs (point, line) in $P^3(\mathbb{F}_3)$ with the point on the line;
(d) the number of triples (point, line, plane) in $P^3(\mathbb{F}_2)$ with the point on the line and the line in the plane.

<details>
<summary>Solution</summary>

**Answer.** (a) $21$ points, $21$ lines, $5$ points on a line, $5$ lines through a point. (b) $40$ points, $130$ lines, $40$ planes, $13$ lines through a point. (c) $520$. (d) $315$.

All counts come from statement 4 of [[grp.linear.projective-space-action]].

(a) $n = 3$, $q = 4$: $(4^3 - 1)/(4 - 1) = 21$ points, and as many hyperplanes, which here are the lines. A line has $q + 1 = 5$ points and a point lies on $(4^2 - 1)/(4 - 1) = 5$ lines.

(b) $n = 4$, $q = 3$: $(81 - 1)/2 = 40$ points and $40$ hyperplanes, which are the planes. Lines: $\binom{4}{2}_3 = \frac{(81 - 1)(27 - 1)}{(9 - 1)(3 - 1)} = \frac{80 \cdot 26}{16} = 130$. Lines through a point: $(27 - 1)/2 = 13$.

(c) Each of the $40$ points lies on $13$ lines: $40 \cdot 13 = 520$. Counting by lines instead, each of the $130$ lines has $4$ points: $130 \cdot 4 = 520$.

(d) $P^3(\mathbb{F}_2)$ has $15$ points; each lies on $(8 - 1)/1 = 7$ lines; each line $W$ lies in $3$ planes, one for each point of the two-dimensional space $\mathbb{F}_2^4/W$. So there are $15 \cdot 7 \cdot 3 = 315$ triples.

**Techniques.** [[tech.count-by-successive-choices]] in (c) and (d); (c) is also an instance of [[tech.count-two-ways]].

**Where else.** The triples in (d) are the complete flags of $\mathbb{F}_2^4$, and $315 = |GL_4(\mathbb{F}_2)|/|B_4(\mathbb{F}_2)| = 20160/64$ ([[grp.linear.flag-action]]); subspaces are counted in [[grp.linear.counting-subspaces]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** For each matrix, find the number of points of the projective plane that it fixes, and the number of lines that it fixes. Matrices are given by their rows.

(a) Over $\mathbb{F}_2$: $(0, 0, 1), (1, 0, 0), (0, 1, 0)$.
(b) Over $\mathbb{F}_3$: $\mathrm{diag}(1, 1, 2)$.
(c) Over $\mathbb{F}_3$: $E_{12}(1)$, with rows $(1, 1, 0), (0, 1, 0), (0, 0, 1)$.
(d) Over $\mathbb{F}_3$: $(1, 1, 0), (0, 1, 1), (0, 0, 1)$.
(e) Over $\mathbb{F}_3$: $(0, 2, 0), (1, 0, 0), (0, 0, 1)$.
(f) Over $\mathbb{F}_2$: $(0, 0, 1), (1, 0, 1), (0, 1, 0)$.

<details>
<summary>Solution</summary>

**Answer.** Fixed points: (a) $1$, (b) $5$, (c) $4$, (d) $1$, (e) $1$, (f) $0$. In each case the number of fixed lines is the same as the number of fixed points.

Fixed points are the points of the eigenspaces (statement 3 of [[grp.linear.projective-space-action]]), and a subspace of dimension $d$ over $\mathbb{F}_q$ has $(q^d - 1)/(q - 1)$ points.

(a) The matrix sends $(v_1, v_2, v_3)$ to $(v_3, v_1, v_2)$. Over $\mathbb{F}_2$ the only possible eigenvalue is $1$, and $v$ is fixed exactly when $v_1 = v_2 = v_3$. One point, $111$.

(b) $E_1 = \langle e_1, e_2 \rangle$ has $4$ points and $E_2 = \langle e_3 \rangle$ has $1$. Five points.

(c) $E_{12}(1)v = (v_1 + v_2, v_2, v_3)$. Eigenvalue $1$: $v_2 = 0$, a space of dimension $2$ with $4$ points. Eigenvalue $2$: the second and third coordinates give $v_2 = v_3 = 0$ and then the first gives $v_1 = 2v_1$, so $v = 0$. Four points.

(d) The matrix sends $v$ to $(v_1 + v_2, v_2 + v_3, v_3)$. Eigenvalue $1$: $v_2 = 0$ and $v_3 = 0$; one point, $\langle e_1 \rangle$. Eigenvalue $2$: the third coordinate gives $v_3 = 0$, then the second gives $v_2 = 0$, then the first gives $v_1 = 0$. One point.

(e) The matrix sends $v$ to $(2v_2, v_1, v_3)$. Eigenvalue $1$: $v_1 = 2v_2$ and $v_2 = v_1$ give $v_2 = 2v_2$, so $v_1 = v_2 = 0$; one point, $\langle e_3 \rangle$. Eigenvalue $2$: $v_3 = 2v_3$ gives $v_3 = 0$; $2v_2 = 2v_1$ and $v_1 = 2v_2$ give $v_1 = 2v_1$, so $v = 0$. One point.

(f) The matrix sends $v$ to $(v_3, v_1 + v_3, v_2)$. A fixed vector has $v_3 = v_1$, $v_2 = v_1 + v_3 = 0$ and $v_3 = v_2 = 0$, so $v = 0$. No point.

In $P^2$ the hyperplanes are the lines, and each element fixes as many hyperplanes as points (statement 2 of [[grp.linear.points-and-hyperplanes]]).

**Techniques.** None from the registry. Each part solves $gv = \lambda v$ and counts the points of the solution spaces.

**Where else.** The same reading of fixed points as eigenlines sorts Möbius maps in [[grp.linear.fixed-points-of-mobius-maps]]; the matrix in (f) is that of [[grp.linear.eg-element-of-order-seven]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Supply the missing step (3) in this proof that a matrix fixing every point of the standard frame is scalar.

> Let $g \in GL_n(F)$ fix each of the points $\langle e_1 \rangle, \dots, \langle e_n \rangle$ and $\langle e_1 + \dots + e_n \rangle$.
> (1) Since $g$ fixes $\langle e_i \rangle$, there is $d_i \in F^\ast$ with $ge_i = d_i e_i$.
> (2) Since $g$ fixes $\langle e_1 + \dots + e_n \rangle$, there is $\lambda \in F^\ast$ with $g(e_1 + \dots + e_n) = \lambda(e_1 + \dots + e_n)$.
> (3) $\underline{\qquad\qquad}$
> (4) So $ge_i = \lambda e_i$ for every $i$, and $g = \lambda I$.

<details>
<summary>Solution</summary>

**Answer.** (3) By linearity and (1), $g(e_1 + \dots + e_n) = d_1 e_1 + \dots + d_n e_n$. With (2), $d_1 e_1 + \dots + d_n e_n = \lambda e_1 + \dots + \lambda e_n$, and comparing coefficients in the basis $e_1, \dots, e_n$ gives $d_i = \lambda$ for every $i$.

Any answer is right that computes $g(e_1 + \dots + e_n)$ from (1) and compares it with (2) coefficient by coefficient. The comparison uses that $e_1, \dots, e_n$ are linearly independent.

**Techniques.** None from the registry. The step is linearity of $g$ and the uniqueness of coordinates in a basis.

**Where else.** This is the first paragraph of Proof B of [[grp.linear.projective-frames]]; for $n = 2$ it says that a Möbius map fixing $\infty$, $0$ and $1$ is the identity ([[grp.linear.pgl2-sharply-three-transitive]]); the same comparison of coefficients finds the centre in [[grp.linear.centre-of-gl.proof-a-central-matrix-preserves-every-line]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** (a) How many ordered $4$-tuples $(x_1, x_2, x_3, x_4)$ of distinct points of $P^2(\mathbb{F}_3)$ have no three of the points on a line?
(b) How many elements of $PGL_3(\mathbb{F}_3)$ fix each of $\langle e_1 \rangle, \langle e_2 \rangle, \langle e_3 \rangle$?
(c) How many of the elements in (b) send $\langle e_1 + e_2 + e_3 \rangle$ to $\langle e_1 + e_2 + 2e_3 \rangle$?
(d) How many ordered $5$-tuples of distinct points of $P^3(\mathbb{F}_2)$ have no four of the points in a plane?

<details>
<summary>Solution</summary>

**Answer.** (a) $13 \cdot 12 \cdot 9 \cdot 4 = 5616$. (b) $4$. (c) $1$. (d) $15 \cdot 14 \cdot 12 \cdot 8 \cdot 1 = 20160$.

(a) $P^2(\mathbb{F}_3)$ has $13$ points and $4$ points on each line. Choose $x_1$ ($13$ ways), then $x_2 \ne x_1$ ($12$ ways), then $x_3$ off the line $x_1x_2$ ($13 - 4 = 9$ ways). The three lines $x_1x_2$, $x_1x_3$, $x_2x_3$ are different and meet pairwise in $x_1, x_2, x_3$, so their union has $3 \cdot 4 - 3 = 9$ points, and $x_4$ must avoid them: $4$ ways. These $4$-tuples are the ordered projective frames (three points of a plane span $\mathbb{F}_3^3$ exactly when they are not collinear), and $5616 = 11232/2 = |PGL_3(\mathbb{F}_3)|$, as [[grp.linear.projective-frames]] says it must be.

(b) A matrix fixing the three points is diagonal, $\mathrm{diag}(d_1, d_2, d_3)$, with $2^3 = 8$ choices; two of them give the same element of $PGL_3(\mathbb{F}_3)$ exactly when they differ by a scalar $\pm 1$. So $8/2 = 4$ elements, represented by $\mathrm{diag}(1, 1, 1)$, $\mathrm{diag}(1, 1, 2)$, $\mathrm{diag}(1, 2, 1)$, $\mathrm{diag}(1, 2, 2)$.

(c) $(\langle e_1 \rangle, \langle e_2 \rangle, \langle e_3 \rangle, \langle e_1 + e_2 + 2e_3 \rangle)$ is a frame, because all three coordinates of the last vector are non-zero. So exactly one element of $PGL_3(\mathbb{F}_3)$ carries the standard frame to it; it is the image of $\mathrm{diag}(1, 1, 2)$. This agrees with (a) and (b): the $4$ elements of (b) send $\langle e_1 + e_2 + e_3 \rangle$ to the $4$ possible fourth points of a frame.

(d) In $P^3(\mathbb{F}_2)$ points are non-zero vectors, and the condition says that every four of the five vectors are independent. Choose an ordered basis of $\mathbb{F}_2^4$: $15 \cdot 14 \cdot 12 \cdot 8$ ways. The fifth vector must have all four coordinates non-zero in that basis, so it is the sum of the four: $1$ way. The total, $20160$, is $|GL_4(\mathbb{F}_2)| = |PGL_4(\mathbb{F}_2)|$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** The same count for $n = 2$ gives $|PGL_2(\mathbb{F}_q)| = (q + 1)q(q - 1)$ ([[grp.linear.pgl2-sharply-three-transitive]]); counting ordered bases gives $|GL_n(\mathbb{F}_q)|$ ([[grp.linear.order-of-gl.proof-count-ordered-bases]]); the general statement behind it is [[grp.permutations.order-of-k-transitive-group]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** Let $n \ge 3$, let $x$ be a point of $P^{n-1}(F)$, let $P_x$ be its stabiliser in $GL_n(F)$, and let $Q_x \le P_x$ be the subgroup consisting of $I$ and the transvections with direction $x$. True or false, for every field $F$?

(a) $P_x$ acts transitively on the points other than $x$.
(b) $P_x$ acts transitively on the lines through $x$.
(c) $P_x$ acts transitively on the lines not through $x$.
(d) $P_x$ acts $2$-transitively on the points other than $x$.
(e) $Q_x$ acts transitively on the points other than $x$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) True. (d) False. (e) False.

Since all point stabilisers are conjugate, take $x = \langle e_1 \rangle$, $P_x = P$, $Q_x = Q$ as in [[grp.linear.point-stabiliser-structure]].

(a) $GL_n(F)$ is $2$-transitive on points ([[grp.linear.sl-two-transitive-on-points]]): for $y, z \ne x$ some $g$ carries $(x, y)$ to $(x, z)$, and this $g$ lies in $P_x$.

(b) A line through $x$ is the line joining $x$ to some point $y \ne x$. If $m$ joins $x$ to $y$ and $m'$ joins $x$ to $z$, the element $g \in P_x$ of (a) with $g \cdot y = z$ carries $m$ to the line through $g \cdot x = x$ and $z$, which is $m'$.

(c) Let $W, W'$ be two-dimensional subspaces not containing $e_1$. Choose a basis $w_2, w_3$ of $W$; then $e_1, w_2, w_3$ are independent, and extend to a basis $e_1, w_2, w_3, \dots, w_n$. Do the same for $W'$. The matrix carrying the first basis to the second ([[grp.linear.regular-action-on-bases]]) fixes $e_1$ and carries $W$ to $W'$.

(d) Let $y = \langle e_2 \rangle$, $z = \langle e_1 + e_2 \rangle$, $z' = \langle e_3 \rangle$. The points $x, y, z$ are collinear and $x, y, z'$ are not, so no matrix carries $(x, y, z)$ to $(x, y, z')$ (statement 1 of [[grp.linear.projective-space-action]]); in particular no element of $P_x$ carries the pair $(y, z)$ to the pair $(y, z')$. In the Fano plane: with $x = 100$, nothing fixing $100$ carries $(010, 110)$ to $(010, 001)$.

(e) For $v = (v_1, v')$ with $v' \ne 0$, $q_u v = v + (uv')e_1$, and $uv'$ takes every value in $F$ as $u$ varies, because $v' \ne 0$. So the orbit of $\langle v \rangle$ under $Q$ is $\lbrace \langle v + ce_1 \rangle : c \in F \rbrace$, the set of points other than $x$ on the line through $x$ and $\langle v \rangle$. As $n \ge 3$ there is more than one line through $x$, so $Q$ has more than one orbit on the points other than $x$. (For $n = 2$ there is one line and $Q$ is transitive on the other points: the translations $z \mapsto z + b$ on $F$.)

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]]: each part asks how an orbit of the whole group breaks up under a subgroup.

**Where else.** Parts (a) and (d) say that $P_x$ has two orbits on pairs of other points, which is the theorem [[grp.linear.collinear-triples]] seen from the stabiliser ([[grp.permutations.k-transitive-by-stabilisers]]); part (e) for $n = 2$ is the group of translations in [[grp.linear.stabilisers-on-the-line]]; orbits of a normal subgroup forming a system of blocks, as the orbits of $Q_x$ do here, is [[grp.permutations.orbits-of-a-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** In $GL_3(\mathbb{F}_q)$, find the order of (a) the stabiliser of a point of $P^2(\mathbb{F}_q)$; (b) the stabiliser of a line; (c) the subgroup fixing both a line and a point on it. Give each as a formula in $q$ and as a number for $q = 3$. (d) How many pairs (point, line) with the point on the line are there in $P^2(\mathbb{F}_q)$?

<details>
<summary>Solution</summary>

**Answer.** (a) $q^3(q - 1)^3(q + 1)$; for $q = 3$, $864$. (b) The same. (c) $q^3(q - 1)^3$; for $q = 3$, $216$. (d) $(q^2 + q + 1)(q + 1)$; for $q = 3$, $52$.

(a) By statement 6 of [[grp.linear.point-stabiliser-structure]], $|P| = q^2(q - 1)\,|GL_2(\mathbb{F}_q)| = q^2(q - 1)(q^2 - 1)(q^2 - q) = q^3(q - 1)^3(q + 1)$. For $q = 3$: $27 \cdot 8 \cdot 4 = 864$, and $864 \cdot 13 = 11232 = |GL_3(\mathbb{F}_3)|$.

(b) $GL_3(\mathbb{F}_q)$ is transitive on lines (statement 3 of [[grp.linear.regular-action-on-bases]]), and there are as many lines as points, $q^2 + q + 1$. By [[grp.actions.orbit-stabiliser]] the stabiliser of a line has order $|GL_3(\mathbb{F}_q)|/(q^2 + q + 1)$, the same as in (a).

(c) Take the point $\langle e_1 \rangle$ on the line $\langle e_1, e_2 \rangle$. A matrix fixes both exactly when $ge_1 \in \langle e_1 \rangle$ and $ge_2 \in \langle e_1, e_2 \rangle$, that is, when it is upper triangular. So the subgroup is $B_3(\mathbb{F}_q)$ ([[grp.linear.triangular-and-diagonal-groups]]), with $(q - 1)^3$ choices of diagonal and $q^3$ of the entries above it. For $q = 3$: $8 \cdot 27 = 216$. Any other such pair is carried to this one by a matrix (send a basis $v_1, v_2, v_3$ with $v_1$ in the point and $v_1, v_2$ in the line to $e_1, e_2, e_3$), so its stabiliser is a conjugate, of the same order.

(d) Each of the $q^2 + q + 1$ lines has $q + 1$ points. For $q = 3$: $13 \cdot 4 = 52 = 11232/216$, as orbit–stabiliser requires.

**Techniques.** [[tech.compute-order-by-orbit-and-stabiliser]] in (b) and in the check in (d); [[tech.stabilise-a-flag]] in (c).

**Where else.** The group in (c) is the Borel subgroup and the pairs in (d) are the complete flags ([[grp.linear.borel-subgroup]], [[grp.linear.flag-action]]); the groups in (a) and (b) are the two proper subgroups containing it other than itself ([[grp.linear.parabolic-subgroups]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** In the Fano plane let $\ell_1 = \lbrace 010, 001, 011 \rbrace$, $\ell_2 = \lbrace 110, 001, 111 \rbrace$, $\ell_3 = \lbrace 101, 010, 111 \rbrace$, $\ell_4 = \lbrace 110, 101, 011 \rbrace$ be the four lines not through the point $100$. Find a matrix in $GL_3(\mathbb{F}_2)$ fixing $100$ that

(a) exchanges $\ell_1$ and $\ell_2$ and fixes $\ell_3$ and $\ell_4$;
(b) sends $\ell_1 \mapsto \ell_2 \mapsto \ell_3 \mapsto \ell_4 \mapsto \ell_1$.

<details>
<summary>Solution</summary>

**Answer.** (a) The matrix with rows $(1, 1, 0), (0, 1, 0), (0, 1, 1)$. (b) The matrix with rows $(1, 1, 1), (0, 1, 1), (0, 0, 1)$. Each answer is the only one: the stabiliser of $100$ acts faithfully on the four lines ([[grp.linear.eg-fano-plane-and-a-point-stabiliser]]), so at most one of its elements induces a given permutation of them. An answer is checked by applying the matrix to the three points of each line.

*How to find them.* The lines are the kernels of the forms $f_1 = (1, 0, 0)$, $f_2 = (1, 1, 0)$, $f_3 = (1, 0, 1)$, $f_4 = (1, 1, 1)$, and $g \cdot \ker f = \ker(fg^{-1})$ (statement 1 of [[grp.linear.points-and-hyperplanes]]). Over $\mathbb{F}_2$ a form is determined by its kernel, so $g$ sends $\ell_i$ to $\ell_j$ exactly when $f_i h = f_j$, where $h = g^{-1}$. Write $r_1, r_2, r_3$ for the rows of $h$; then $f_1 h = r_1$, $f_2 h = r_1 + r_2$, $f_3 h = r_1 + r_3$, $f_4 h = r_1 + r_2 + r_3$.

(a) We need $r_1 = f_2 = (1, 1, 0)$, $r_1 + r_2 = f_1$, so $r_2 = (0, 1, 0)$, and $r_1 + r_3 = f_3$, so $r_3 = (0, 1, 1)$. Then $r_1 + r_2 + r_3 = (1, 1, 1) = f_4$, as required. This $h$ has first column $(1, 0, 0)$, so it fixes $100$, and $h^2 = I$, so $g = h$. Check on points: $g$ sends $010 \mapsto 111$, $001 \mapsto 001$, $011 \mapsto 110$, so $g\ell_1 = \ell_2$.

(b) We need $r_1 = f_2 = (1, 1, 0)$, $r_1 + r_2 = f_3$, so $r_2 = (0, 1, 1)$, and $r_1 + r_3 = f_4$, so $r_3 = (0, 0, 1)$. Then $r_1 + r_2 + r_3 = (1, 0, 0) = f_1$, as required. So $h$ has rows $(1, 1, 0), (0, 1, 1), (0, 0, 1)$, and its inverse $g$ has rows $(1, 1, 1), (0, 1, 1), (0, 0, 1)$. Check on points: $g$ sends $010 \mapsto 110$, $001 \mapsto 111$, $011 \mapsto 001$, so $g\ell_1 = \ell_2$.

A transposition and a $4$-cycle on adjacent letters generate $S_4$ ([[grp.permutations.transposition-and-n-cycle]]), so these two matrices generate the stabiliser of $100$.

**Techniques.** [[tech.duality-by-transpose]]: the action on lines is computed as an action on forms, through the inverse transpose.

**Where else.** The automorphism $g \mapsto g^{-T}$ used here is studied in [[x.grp.linear.gl-and-sl.14]]; naming a group by a faithful action on four objects is done for the rotations of a cube in [[grp.actions.cube-is-s4]] and for $PGL_2(\mathbb{F}_3)$ in [[grp.linear.pair-four-points-and-five-points]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let a finite group $G$ act $2$-transitively on a finite set $X$ with at least two elements, and write $\mathrm{fix}(g)$ for the number of elements of $X$ fixed by $g$.

(a) Prove that $\sum_{g \in G} \mathrm{fix}(g) = |G|$ and $\sum_{g \in G} \mathrm{fix}(g)^2 = 2|G|$.
(b) In $GL_3(\mathbb{F}_2)$ acting on the seven points of the Fano plane, exactly $1$ element fixes $7$ points and exactly $21$ elements fix $3$ points; every other element fixes $1$ point or none. How many fix exactly $1$ point, and how many fix none?

<details>
<summary>Solution</summary>

(a) The number of orbits of $G$ on a finite set is the average number of fixed points ([[grp.actions.orbit-counting]]). On $X$ there is one orbit, so $\sum_g \mathrm{fix}(g) = |G|$. Let $G$ act on $X \times X$ by $g \cdot (x, y) = (g \cdot x, g \cdot y)$. A pair $(x, y)$ is fixed by $g$ exactly when $x$ and $y$ both are, so $g$ fixes $\mathrm{fix}(g)^2$ pairs. The orbits on $X \times X$ are: the pairs $(x, x)$, one orbit because $G$ is transitive; and the pairs $(x, y)$ with $x \ne y$, which exist because $|X| \ge 2$ and form one orbit because $G$ is $2$-transitive. No element carries a pair of the first kind to one of the second. So there are exactly two orbits, and $\sum_g \mathrm{fix}(g)^2 = 2|G|$.

(b) The action is $2$-transitive ([[grp.linear.sl-two-transitive-on-points]]) and $|G| = 168$. Let $a$ elements fix exactly one point and $b$ none. Then $7 + 21 \cdot 3 + a = 168$, so $a = 98$, and $b = 168 - 1 - 21 - 98 = 48$. This agrees with the second formula of (a): $7^2 + 21 \cdot 3^2 + 98 \cdot 1 = 49 + 189 + 98 = 336 = 2 \cdot 168$.

**Techniques.** [[tech.count-orbits-by-averaging]], read backwards: the number of orbits is known and the sum of fixed points is wanted.

**Where else.** The second formula is [[grp.actions.orbits-on-pairs]]; the same check is made for $PGL_2(\mathbb{F}_q)$ on the projective line in [[x.grp.linear.projective-line.09]]; an element fixing no point exists in every transitive action on more than one point ([[grp.actions.derangement-exists]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.09 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 9.** $GL_3(\mathbb{F}_2)$ acts on the seven points of the Fano plane. For each order that an element can have, give the number of elements of that order and their cycle type on the seven points.

<details>
<summary>Solution</summary>

**Answer.**

| order | number of elements | cycle type | fixed points |
|---|---|---|---|
| $1$ | $1$ | $1^7$ | $7$ |
| $2$ | $21$ | $2^2\,1^3$ | $3$ |
| $3$ | $56$ | $3^2\,1$ | $1$ |
| $4$ | $42$ | $4\,2\,1$ | $1$ |
| $7$ | $48$ | $7$ | $0$ |

No element has any other order. Write $G = GL_3(\mathbb{F}_2)$.

*Sorting by fixed points.* Over $\mathbb{F}_2$ the only possible eigenvalue of $g$ is $1$, so $g$ fixes $2^d - 1$ points, where $d = \dim\ker(g - I)$: that is $7$, $3$, $1$ or $0$ points.

- $d = 3$: $g = I$.
- $d = 2$: $g - I$ has rank $1$, so $g = I + uf$ for a non-zero vector $u$ and a non-zero form $f$, and $(g - I)^2 = f(u)(g - I)$. If $f(u) = 1$ then $(g - I)^2 = g - I$, so $(g - I)(g - 2I) = 0$, which is $g(g - I) = 0$ because $2 = 0$; this is impossible for an invertible $g \ne I$. So $f(u) = 0$ and $g$ is a transvection ([[grp.linear.transvection]]). There are $21$ transvections, and they are exactly the elements of order $2$ ([[grp.linear.eg-counting-transvections]]). Such a $g$ fixes $3$ points and has order $2$, so its cycle type is $2^2\,1^3$.
- $d = 1$ or $d = 0$: by Exercise 8(b), or directly from $\sum_g \mathrm{fix}(g) = 168$ ([[grp.actions.orbit-counting]]), $98$ elements fix exactly one point and $48$ fix none.

*The elements fixing no point have order $7$.* Let $g$ fix no point and let $\chi$ be its characteristic polynomial, a monic cubic over $\mathbb{F}_2$. It has no root in $\mathbb{F}_2$: not $0$, since $g$ is invertible, and not $1$, since $1$ is not an eigenvalue. The cubics with $\chi(0) = \chi(1) = 1$ are $x^3 + x + 1$ and $x^3 + x^2 + 1$. Both divide $x^7 - 1$, because over $\mathbb{F}_2$

$$(x + 1)(x^3 + x + 1)(x^3 + x^2 + 1) = (x + 1)(x^6 + x^5 + x^4 + x^3 + x^2 + x + 1) = x^7 + 1 .$$

By the Cayley–Hamilton theorem $\chi(g) = 0$, so $g^7 = I$, and $g \ne I$; so $g$ has order $7$. Conversely an element of order $7$ fixes no point ([[grp.linear.eg-element-of-order-seven]]). So there are $48$ elements of order $7$, each a $7$-cycle.

*The elements fixing one point have order $3$ or $4$.* Let $g$ fix exactly one point, and let $m$ be its order, a divisor of $168 = 2^3 \cdot 3 \cdot 7$. If $7$ divided $m$, a power of $g$ would have order $7$ and fix no point, yet every power of $g$ fixes the point that $g$ fixes. So $m$ divides $24$. Also $m \ne 1, 2$, since those elements fix $7$ or $3$ points.

Suppose $3$ divides $m$ and $m > 3$. Then $m$ is $6$, $12$ or $24$, and the powers $s = g^{m/3}$ and $t = g^{m/2}$ have orders $3$ and $2$ and commute. As $t$ has order $2$ it is a transvection $t_{u, f}$, and $s t s^{-1} = t_{su,\, f \circ s^{-1}}$ ([[grp.linear.conjugacy-of-transvections]]). From $sts^{-1} = t$ and part 2 of [[grp.linear.transvection-properties]] (over $\mathbb{F}_2$ the only scalar is $1$): $su = u$ and $f \circ s^{-1} = f$. So $s$ fixes the point $u$ and carries the line $\ker f$, which contains $u$, to itself. The cycles of $s$ have length $1$ or $3$, so $s$ cannot exchange the other two points of that line; it fixes them. Then $s$ fixes three points, so by the sorting above $s$ is $I$ or a transvection, of order $1$ or $2$, not $3$. This contradiction shows that $m$ is $3$, $4$ or $8$. If $m$ is a power of $2$, then $(g - I)^m = g^m - I = 0$ in characteristic $2$, so $g - I$ is a nilpotent $3 \times 3$ matrix, $(g - I)^3 = 0$, and $g^4 = I + (g - I)^4 = I$. So $m = 3$ or $m = 4$.

*Cycle types.* An element of order $3$ fixing one point has type $3^2\,1$. An element $g$ of order $4$ fixes one point, and its cycles on the other six points have lengths $2$ or $4$ and are not all of length $2$; so its type is $4\,2\,1$.

*Counting the elements of order $4$.* By the last paragraph these are the $g$ with $N = g - I$ nilpotent and $N^2 \ne 0$. For such $N$ choose $v$ with $N^2v \ne 0$; then $N^2v, Nv, v$ is a basis (apply $N^2$, then $N$, to a linear relation among them), in which $N$ has the matrix $J_0$ with rows $(0, 1, 0), (0, 0, 1), (0, 0, 0)$. So these elements form one conjugacy class, that of $J = I + J_0$. A matrix commuting with $J_0$ is determined by its last column $w$, since it sends $e_3, e_2 = J_0e_3, e_1 = J_0^2e_3$ to $w, J_0w, J_0^2w$; so the matrices commuting with $J_0$ are the $8$ matrices $aI + bJ_0 + cJ_0^2$, of which the $4$ with $a = 1$ are invertible. The class of $J$ has $168/4 = 42$ elements ([[grp.actions.class-size]]). So $42$ elements have order $4$, and $98 - 42 = 56$ have order $3$. Total: $1 + 21 + 56 + 42 + 48 = 168$.

**Techniques.** [[tech.classify-matrices-by-canonical-form]] (sorting by $\ker(g - I)$, the characteristic polynomial, the nilpotent normal form); [[tech.count-orbits-by-averaging]] for the number $98$; [[tech.act-by-conjugation-on-elements]] for the number $42$; [[tech.expand-one-plus-nilpotent-binomially]] for $g^4 = I$.

**Where else.** The table gives the Sylow counts of this group: $48/6 = 8$ subgroups of order $7$ and $56/2 = 28$ of order $3$ ([[grp.sylow.counting]]); cycle types of some elements of $PGL_2(\mathbb{F}_5)$ on six points are worked out in [[grp.linear.eg-cycle-types-on-p1-f5]]; the group reappears as $PSL_2(\mathbb{F}_7)$ in [[grp.linear.psl2-f7-is-gl3-f2]] and in [[grp.zoo.psl2-f7]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** Each group permutes the points of its projective space. True or false: every element of the group acts as an even permutation of the points?

(a) $GL_3(\mathbb{F}_2)$ on the $7$ points of $P^2(\mathbb{F}_2)$.
(b) $GL_2(\mathbb{F}_2)$ on the $3$ points of $P^1(\mathbb{F}_2)$.
(c) $GL_3(\mathbb{F}_3)$ on the $13$ points of $P^2(\mathbb{F}_3)$.
(d) $GL_4(\mathbb{F}_3)$ on the $40$ points of $P^3(\mathbb{F}_3)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

The even permutations form a subgroup ([[grp.permutations.alternating-group]]), so a group acts by even permutations as soon as each member of a generating set does. $GL_n(F)$ is generated by the elementary transvections $E_{ij}(c)$ and the matrices $\mathrm{diag}(1, \dots, 1, d)$ ([[grp.linear.row-reduction-in-gl]]). A permutation is even exactly when it has an even number of cycles of even length ([[grp.permutations.sign]]).

(a) Over $\mathbb{F}_2$ the generators are the $E_{ij}(1)$. Each sends $v$ to $v + v_j e_i$: it fixes the three points with $v_j = 0$ and exchanges the other four in pairs $v \leftrightarrow v + e_i$. Two transpositions: even.

(b) $E_{12}(1)$ fixes $10$ and exchanges $01$ and $11$: a transposition.

(c) Over $\mathbb{F}_3$, $E_{ij}(c)$ with $c \ne 0$ has order $3$, so all its cycles have length $1$ or $3$: even. The matrix $\mathrm{diag}(1, 1, 2)$ fixes the four points with $v_3 = 0$ and the point $\langle e_3 \rangle$; each of the remaining $8$ points is $\langle (a, b, 1) \rangle$ with $(a, b) \ne (0, 0)$, and it goes to $\langle (a, b, 2) \rangle = \langle (2a, 2b, 1) \rangle$, a different point, which comes back in one more step. So there are $4$ transpositions: even.

(d) $\mathrm{diag}(1, 1, 1, 2)$ fixes the $13$ points with $v_4 = 0$ and the point $\langle e_4 \rangle$. The remaining $26$ points $\langle (v', 1) \rangle$, $v' \ne 0$, are exchanged in pairs $\langle (v', 1) \rangle \leftrightarrow \langle (2v', 1) \rangle$: $13$ transpositions, an odd permutation.

For (a) there is a second reason: $GL_3(\mathbb{F}_2) = SL_3(\mathbb{F}_2)$ is perfect ([[grp.linear.sl-perfect]]), and a homomorphism from a perfect group to the abelian group $\lbrace \pm 1 \rbrace$ is trivial, because it kills every commutator.

**Techniques.** [[tech.check-on-generators]]; for the second reason in (a), [[tech.abelianise]].

**Where else.** The same test is made on the projective line in [[x.grp.linear.projective-line.15]]. Part (a) places $GL_3(\mathbb{F}_2)$ inside $A_7$ with index $2520/168 = 15$; subgroups of small index in alternating groups are the subject of [[grp.permutations.small-index-in-an]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.11 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 11.** The following argument claims that for $n \ge 3$ the group $PGL_n(F)$ is $3$-transitive on $P^{n-1}(F)$. Exactly one step is wrong. Which, and why?

> Let $(x_1, x_2, x_3)$ and $(y_1, y_2, y_3)$ be ordered triples of distinct points.
> (1) Choose non-zero vectors $v_i \in x_i$ and $u_i \in y_i$ for $i = 1, 2, 3$.
> (2) Since $x_1 \ne x_2$, the vectors $v_1, v_2$ are independent; likewise $v_1, v_3$ are independent and $v_2, v_3$ are independent.
> (3) So $v_1, v_2, v_3$ are independent, and since $n \ge 3$ they extend to a basis $v_1, \dots, v_n$ of $F^n$. Likewise $u_1, u_2, u_3$ extend to a basis $u_1, \dots, u_n$.
> (4) There is a matrix $A \in GL_n(F)$ with $Av_i = u_i$ for every $i$.
> (5) Then $A \cdot x_i = y_i$ for $i = 1, 2, 3$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

Three vectors can be independent in pairs without being independent: $e_1, e_2, e_1 + e_2$. Step (2) is correct, and steps (4) and (5) follow correctly from (3) by [[grp.linear.regular-action-on-bases]]. So the argument proves exactly this: any non-collinear triple can be carried to any non-collinear triple. The conclusion is false ([[grp.linear.false-pgl3-three-transitive]]): a collinear triple cannot be carried to a non-collinear one.

**Techniques.** None from the registry. Each step is tested on the triple $e_1, e_2, e_1 + e_2$.

**Where else.** The correct statement, with the collinear case treated separately, is [[grp.linear.collinear-triples]]; the same slip between "distinct" and "in general position" is the hypothesis "every $n$ span" in [[grp.linear.projective-frames]]; a parallel wrong step on the projective line is [[x.grp.linear.projective-line.13]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.12 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 12.** The lines below, put in the right order, prove that every collineation of the Fano plane comes from a matrix in $GL_3(\mathbb{F}_2)$. It may be used that collineations form a group, that they carry non-collinear triples to non-collinear triples, and that the line through two points $x \ne y$ is $\lbrace x, y, x + y \rbrace$. Two lines do not belong. Give the order, and name the two lines that do not belong.

- **A.** Hence two collineations $\sigma, \tau$ that agree at $e_1, e_2, e_3$ are equal, since $\tau^{-1}\sigma$ fixes $e_1, e_2, e_3$.
- **B.** Since $a \ne b + c$, the points $a$ and $b + c$ lie on the line $\lbrace a, b + c, a + b + c \rbrace$, whose image under $\rho$ contains $a$ and $b + c$; so $\rho$ fixes $a + b + c$.
- **C.** Since $\rho$ fixes $a$, $b$ and $c$ and is linear, it fixes every sum of them.
- **D.** Let $\rho$ be a collineation fixing three non-collinear points $a, b, c$.
- **E.** The $168$ matrices of $GL_3(\mathbb{F}_2)$ act as $168$ different collineations; so every collineation comes from a matrix.
- **F.** The image under $\rho$ of the line $\lbrace a, b, a + b \rbrace$ is a line containing $a$ and $b$, hence the same line; so $\rho$ fixes $a + b$. In the same way it fixes $a + c$ and $b + c$.
- **G.** There are $7 \cdot 6 \cdot 5 = 210$ ordered triples of distinct points, so there are at most $210$ collineations.
- **H.** As $a, b, c$ are independent, the vectors $a, b, c, a + b, a + c, b + c, a + b + c$ are all seven points; so $\rho$ is the identity.
- **I.** A collineation carries $(e_1, e_2, e_3)$ to a non-collinear triple, and there are $7 \cdot 6 \cdot 4 = 168$ of those; so there are at most $168$ collineations.

<details>
<summary>Solution</summary>

**Answer.** D, F, B, H, A, I, E. Lines C and G do not belong.

D introduces $\rho$, $a$, $b$, $c$. F needs only that $a$ and $b$ are fixed. B needs $b + c$ to be fixed, which is F. H needs all seven points fixed, from D, F and B. A uses H for the collineation $\tau^{-1}\sigma$. I needs A: only because a collineation is determined by the image of $(e_1, e_2, e_3)$ does the number of possible images bound the number of collineations. E compares the bound of I with the $168$ matrices.

Line C assumes that $\rho$ is linear, which is what the whole argument is proving. Line G is a true statement that leads nowhere: $210 > 168$, so it does not show that the matrices are all the collineations.

**Techniques.** None from the registry. The order is read off from which line uses what an earlier line established.

**Where else.** This is Proof B of [[grp.linear.fano-plane]]. The step in A, "two maps that agree on a rigid configuration are equal because their quotient fixes it", is the uniqueness half of [[grp.linear.projective-frames]] and of [[grp.linear.isometry-determined-by-three-points]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $n \ge 2$. For a point $x$ of $P^{n-1}(F)$ let $Q_x$ be the set consisting of $I$ and all transvections with direction $x$; by statement 5 of the theorem on the stabiliser of a point it is an abelian subgroup of $SL_n(F)$.

(a) Prove that $gQ_xg^{-1} = Q_{g \cdot x}$ for every $g \in GL_n(F)$.
(b) Prove that the subgroups $gQ_xg^{-1}$ with $g \in SL_n(F)$ together generate $SL_n(F)$.
(c) Is $Q_x$ a normal subgroup of $SL_n(F)$?

<details>
<summary>Solution</summary>

(a) Let $t_{u, f} \in Q_x$, so $x = \langle u \rangle$. By part 1 of [[grp.linear.conjugacy-of-transvections]], $g\,t_{u, f}\,g^{-1} = t_{gu,\, f \circ g^{-1}}$, a transvection with direction $\langle gu \rangle = g \cdot x$. So $gQ_xg^{-1} \subseteq Q_{g \cdot x}$. Applying this to $g^{-1}$ and the point $g \cdot x$ gives $g^{-1}Q_{g \cdot x}\,g \subseteq Q_x$, that is $Q_{g \cdot x} \subseteq gQ_xg^{-1}$.

(b) Let $t$ be any transvection and $y$ its direction. $SL_n(F)$ is transitive on points ([[grp.linear.sl-two-transitive-on-points]]), so $y = g \cdot x$ for some $g \in SL_n(F)$, and $t \in Q_y = gQ_xg^{-1}$ by (a). So the subgroup generated by the conjugates $gQ_xg^{-1}$, $g \in SL_n(F)$, contains every transvection. The transvections generate $SL_n(F)$ ([[grp.linear.transvections-generate]]), and each $gQ_xg^{-1}$ lies in $SL_n(F)$. So the conjugates generate $SL_n(F)$.

(c) No. Choose a point $y \ne x$ and $g \in SL_n(F)$ with $g \cdot x = y$. Then $gQ_xg^{-1} = Q_y$. A transvection has only one direction (part 2 of [[grp.linear.transvection-properties]]), so $Q_x \cap Q_y = \lbrace I \rbrace$; and $Q_y \ne \lbrace I \rbrace$ because $n \ge 2$ gives a non-zero form vanishing on $y$. So $gQ_xg^{-1} \ne Q_x$.

Note that (b) does not use that all transvections are conjugate in $SL_n(F)$, which is false for $n = 2$ over many fields ([[grp.linear.transvections-conjugate]]); it uses only that every direction is reached.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (a): conjugation by $g$ carries "transvection with direction $x$" to "transvection with direction $g \cdot x$". [[tech.reach-a-known-generating-set]] in (b).

**Where else.** The pair "an abelian normal subgroup of a point stabiliser whose conjugates generate the group" is the hypothesis of Iwasawa's criterion ([[grp.linear.iwasawa]]), and this exercise is the verification of it used for the simplicity of $PSL_n(F)$ ([[grp.linear.psl-simple]]); in $A_5$ the role of $Q_x$ is played by a Klein four-group ([[grp.linear.a5-by-iwasawa]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.14 form=explore marking=judged level=4 check=attacked -->
**Exercise 14.** Let $G = GL_4(\mathbb{F}_q)$ act on the set $\Lambda$ of lines of $P^3(\mathbb{F}_q)$, let $\ell$ be a line and $G_\ell$ its stabiliser.

(a) For $q = 2$, find the orbits of $G_\ell$ on the $35$ lines and their sizes.
(b) Do the same for general $q$, and check that the sizes add up to the number of lines.
(c) How many orbits has $G$ on ordered pairs of distinct lines? Is the action of $G$ on $\Lambda$ $2$-transitive?
(d) Is the action of $G$ on $\Lambda$ primitive?

<details>
<summary>Solution</summary>

**Answer.** (a) Three orbits: $\lbrace \ell \rbrace$; the $18$ lines that meet $\ell$ in a point; the $16$ lines that do not meet $\ell$. (b) Three orbits, of sizes $1$, $q(q + 1)^2$ and $q^4$. (c) Two orbits; not $2$-transitive. (d) Yes, primitive.

*An invariant.* Two different lines are two-dimensional subspaces $U \ne W$ of $\mathbb{F}_q^4$, and $\dim(U \cap W) = 4 - \dim(U + W)$ is $1$ or $0$, since $U + W$ has dimension $3$ or $4$. So two different lines either meet in exactly one point (and span a plane) or do not meet (and span the whole space); call them *meeting* or *skew*. A matrix preserves dimensions of intersections, so $G_\ell$ cannot carry a line meeting $\ell$ to a line skew to $\ell$.

*Transitivity on each kind.* Let $m, m'$ both meet $\ell$ in a point. Choose $v_1$ spanning $\ell \cap m$, then $v_2$ with $\ell = \langle v_1, v_2 \rangle$ and $v_3$ with $m = \langle v_1, v_3 \rangle$; the vectors $v_1, v_2, v_3$ are independent (they span $\ell + m$, of dimension $3$); extend by $v_4$ to a basis. Choose $u_1, \dots, u_4$ in the same way for $m'$. The matrix $A$ with $Av_i = u_i$ ([[grp.linear.regular-action-on-bases]]) sends $\ell = \langle v_1, v_2 \rangle$ to $\langle u_1, u_2 \rangle = \ell$ and $m$ to $m'$. If $m, m'$ are both skew to $\ell$: take bases $v_1, v_2$ of $\ell$ and $v_3, v_4$ of $m$, which together form a basis of $\mathbb{F}_q^4$ because $\ell + m$ is everything; do the same with $m'$; the matrix carrying one basis to the other fixes $\ell$ and sends $m$ to $m'$. So the orbits of $G_\ell$ are $\lbrace \ell \rbrace$, the lines meeting $\ell$, and the lines skew to $\ell$.

*Sizes.* A line meeting $\ell$ is found by choosing its point $x$ on $\ell$ ($q + 1$ ways) and then a line through $x$ other than $\ell$. There are $(q^3 - 1)/(q - 1) = q^2 + q + 1$ lines through $x$ (statement 4 of [[grp.linear.projective-space-action]]), so $q^2 + q$ choices. Each meeting line is counted once, because it meets $\ell$ in one point. That gives $(q + 1)(q^2 + q) = q(q + 1)^2$. The total number of lines is $\binom{4}{2}_q = (q^2 + 1)(q^2 + q + 1) = q^4 + q^3 + 2q^2 + q + 1$, so the number of skew lines is $q^4 + q^3 + 2q^2 + q + 1 - 1 - (q^3 + 2q^2 + q) = q^4$. For $q = 2$: $1 + 18 + 16 = 35$. (Directly: a line skew to $\langle e_1, e_2 \rangle$ has a unique basis of the form $e_3 + a$, $e_4 + b$ with $a, b \in \langle e_1, e_2 \rangle$, which gives $q^2 \cdot q^2$ lines.)

(c) $G$ is transitive on $\Lambda$, so the orbits of $G$ on ordered pairs of distinct lines correspond to the orbits of $G_\ell$ on $\Lambda$ without $\ell$: an orbit of pairs is sent to the set of $m$ with $(\ell, m)$ in it. There are two. A $2$-transitive action would have one.

(d) Let $B$ be a block containing $\ell$ with more than one element. If $g \in G_\ell$ then $\ell \in gB \cap B$, so $gB = B$. So $B$ is a union of orbits of $G_\ell$: it is $\lbrace \ell \rbrace$ together with the meeting lines, or with the skew lines, or with both. The translates $gB$, $g \in G$, are blocks of the same size which cover $\Lambda$, and two of them are equal or disjoint (if $gB \cap hB \ne \emptyset$ then $h^{-1}gB \cap B \ne \emptyset$, so $h^{-1}gB = B$). So $|B|$ divides $|\Lambda| = 1 + q(q + 1)^2 + q^4$ ([[grp.permutations.block-size-divides-degree]]).

- If $|B| = 1 + q(q + 1)^2$, then $|B|$ divides $|\Lambda| - |B| = q^4$. But $|B| = q^3 + 2q^2 + q + 1$ leaves remainder $1$ on division by the prime $p$ of which $q$ is a power, so it is coprime to $q^4$; and $|B| > 1$. Impossible.
- If $|B| = 1 + q^4$, then $|B|$ divides $|\Lambda| - |B| = q(q + 1)^2 = q^3 + 2q^2 + q$. For $q \ge 3$, $q^4 \ge 3q^3 \ge q^3 + 6q^2 > q^3 + 2q^2 + q$, so $0 < q(q + 1)^2 < |B|$, and $|B|$ cannot divide it. For $q = 2$, $|B| = 17$ does not divide $18$. Impossible.

So $B = \Lambda$, and the action is primitive.

*What else a reader might find.* The action on lines is primitive and not $2$-transitive, so the converse of "a $2$-transitive action is primitive" fails here too ([[grp.permutations.false-primitive-is-2-transitive]]). The same argument sorts pairs of $k$-dimensional subspaces of $\mathbb{F}_q^n$ by the dimension of their intersection, and shows that $GL_n(\mathbb{F}_q)$ is transitive on the pairs with a given dimension of intersection. For points the invariant is empty, which is $2$-transitivity. A reader may also notice that the three orbit sizes for $q = 2$ are $1$, $18$, $16$ while for the action of $A_7$ or $S_7$ on the $35$ three-element subsets of a seven-element set the corresponding sizes are $1$, $12$, $18$, $4$.

**Techniques.** [[tech.extend-to-a-basis]] for the transitivity; [[tech.restrict-the-action-to-a-subgroup]] for the passage from orbits on pairs to orbits of $G_\ell$; [[tech.count-by-successive-choices]] for the sizes.

**Where else.** The orbits of $G$ on pairs of subspaces are the simplest case of the relative position of two flags ([[grp.linear.bruhat]]); primitivity says that $G_\ell$ is a maximal subgroup ([[grp.permutations.primitive-iff-stabiliser-maximal]]), one of the maximal parabolic subgroups of [[grp.linear.parabolic-subgroups]]; orbits of a point stabiliser as a way to count orbits on pairs is [[grp.actions.orbits-on-pairs]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $\mathbb{F}_4 = \lbrace 0, 1, w, w^2 \rbrace$ with $w^2 = w + 1$, and define $\varphi : \mathbb{F}_4^3 \to \mathbb{F}_4^3$ by $\varphi(a, b, c) = (a^2, b^2, c^2)$.

(a) Prove that $\langle v \rangle \mapsto \langle \varphi(v) \rangle$ is a well-defined permutation of the points of $P^2(\mathbb{F}_4)$ that carries lines to lines.
(b) Prove that this permutation is not the action of any element of $PGL_3(\mathbb{F}_4)$.
(c) How many points does it fix?

<details>
<summary>Solution</summary>

(a) In $\mathbb{F}_4$, $(a + b)^2 = a^2 + 2ab + b^2 = a^2 + b^2$ because $2 = 0$; $(ab)^2 = a^2b^2$; and $a^4 = a$ for every $a$ (for $a \ne 0$ because $\mathbb{F}_4^\ast$ has order $3$). So $\varphi$ is additive, $\varphi(cv) = c^2\varphi(v)$ for $c \in \mathbb{F}_4$, and $\varphi \circ \varphi$ is the identity; in particular $\varphi$ is a bijection.

Let $W$ be a subspace with basis $w_1, \dots, w_k$. Then $\varphi(W)$ is closed under addition, and under multiplication by any scalar $c$, because $c\,\varphi(v) = (c^2)^2\varphi(v) = \varphi(c^2v)$. So $\varphi(W)$ is a subspace. It is spanned by $\varphi(w_1), \dots, \varphi(w_k)$, since $\varphi(\sum c_iw_i) = \sum c_i^2\varphi(w_i)$. These are independent: if $\sum d_i\varphi(w_i) = 0$ then $\varphi(\sum d_i^2w_i) = 0$, so $\sum d_i^2w_i = 0$, so every $d_i^2 = 0$ and $d_i = 0$. So $\varphi(W)$ has the same dimension as $W$. Hence $\varphi$ carries points to points and lines to lines; $\langle v \rangle \mapsto \langle \varphi(v) \rangle = \varphi(\langle v \rangle)$ does not depend on the choice of $v$; and the map on points is its own inverse, so it is a permutation.

(b) $\varphi$ fixes the vectors $e_1, e_2, e_3$ and $e_1 + e_2 + e_3$, since $0^2 = 0$ and $1^2 = 1$. So the permutation fixes every point of the standard frame. If it were the action of $g \in PGL_3(\mathbb{F}_4)$, then $g$ would be the identity, the only element fixing a frame ([[grp.linear.projective-frames]]). But $\varphi(1, w, 0) = (1, w^2, 0)$, and $\langle (1, w^2, 0) \rangle \ne \langle (1, w, 0) \rangle$: a scalar carrying one vector to the other would be $1$, from the first coordinates, and $w \ne w^2$.

(c) **Answer: $7$.** Every point has exactly one spanning vector whose first non-zero coordinate is $1$; call it $v$. Then $\varphi(v)$ also has first non-zero coordinate $1$, so $\langle \varphi(v) \rangle = \langle v \rangle$ exactly when $\varphi(v) = v$, that is, when every coordinate satisfies $a^2 = a$, that is, $a \in \lbrace 0, 1 \rbrace$. The fixed points are the $7$ points spanned by non-zero vectors with coordinates in $\mathbb{F}_2$: a Fano plane inside $P^2(\mathbb{F}_4)$.

So the group of all permutations of the $21$ points of $P^2(\mathbb{F}_4)$ that carry lines to lines is larger than $PGL_3(\mathbb{F}_4)$, which has order $60480$. The script finds that $PGL_3(\mathbb{F}_4)$ together with this permutation generates a group of order $120960$; that this is the whole group of such permutations is a theorem not proved here.

**Techniques.** None from the registry. Part (b) uses the theorem on frames as a test: an element of $PGL_n(F)$ that fixes a frame is the identity.

**Where else.** The same test shows that $z \mapsto z^2$ is not a Möbius map over $\mathbb{F}_4$ ([[grp.linear.eg-squaring-is-not-mobius]]); over $\mathbb{F}_2$ nothing of the kind can happen ([[grp.linear.fano-plane]]); an additive map that is linear over the prime field only is the theme of [[grp.linear.aut-of-elementary-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.16 form=prove marking=judged level=2 check=attacked -->
**Exercise 16.** Let $n \ge 2$, let $x$ be a point of $P^{n-1}(F)$ and let $S$ be the stabiliser of $x$ in $SL_n(F)$. Prove that if $H$ is a subgroup with $S \le H \le SL_n(F)$, then $H = S$ or $H = SL_n(F)$.

<details>
<summary>Solution</summary>

Write $G = SL_n(F)$. Suppose $H \ne S$ and choose $h \in H$ with $h \notin S$; put $y = h \cdot x$, so $y \ne x$. Let $g \in G$ with $g \notin S$, and put $z = g \cdot x \ne x$. The pairs $(x, y)$ and $(x, z)$ are pairs of distinct points, so by [[grp.linear.sl-two-transitive-on-points]] some $k \in G$ has $k \cdot x = x$ and $k \cdot y = z$. Then $k \in S \le H$ and $kh \cdot x = k \cdot y = z = g \cdot x$, so $s = (kh)^{-1}g$ fixes $x$, that is $s \in S$. Hence $g = khs$ is a product of three elements of $H$. So $H$ contains every element of $G$ outside $S$, and it contains $S$; $H = G$.

**Techniques.** [[tech.fibres-are-cosets]]: the elements carrying $x$ to $z$ form the coset $khS$, which is how $g$ is caught.

**Where else.** The argument uses only $2$-transitivity; it is the proof that $G = S \cup ShS$ in [[grp.permutations.two-transitive-is-primitive]], and the general statement, that a transitive action is primitive exactly when a point stabiliser is maximal, is [[grp.permutations.primitive-iff-stabiliser-maximal]]. Maximality of the point stabiliser is how primitivity enters Iwasawa's criterion ([[grp.linear.iwasawa]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.17 form=true-false marking=rule level=3 check=attacked -->
**Exercise 17.** Let $n \ge 3$ and let $H$ be a subgroup of $GL_n(\mathbb{F}_q)$. True or false, for every such $H$?

(a) $H$ has as many orbits on the hyperplanes of $P^{n-1}(\mathbb{F}_q)$ as on the points.
(b) The orbits of $H$ on hyperplanes have the same sizes as its orbits on points.
(c) If $H$ fixes a point, then $H$ fixes a hyperplane.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) The number of orbits of the finite group $H$ on a finite set is the average over $h \in H$ of the number of elements fixed by $h$ ([[grp.actions.orbit-counting]]). Each $h$ fixes as many hyperplanes as points (statement 2 of [[grp.linear.points-and-hyperplanes]]), so the two averages are equal.

(b), (c) Let $H$ be the stabiliser of the point $100$ in $GL_3(\mathbb{F}_2)$. On points its orbits have sizes $1$ and $6$; on lines they have sizes $3$ and $4$ ([[grp.linear.eg-fano-plane-and-a-point-stabiliser]]). It fixes a point and no line. For every $n \ge 3$ and every $q$ a point stabiliser is a witness for (c), by the proof of statement 3 of [[grp.linear.points-and-hyperplanes]].

In the witness the number of orbits is $2$ on both sides, as (a) requires.

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** Two actions with equal fixed-point counts and different orbit sizes for a subgroup is [[grp.linear.false-same-fixed-points-means-equivalent]] and [[grp.actions.false-equal-fixed-point-counts-isomorphic]]; counting orbits of a subgroup from the fixed points of its elements is also how necklaces are counted ([[grp.actions.necklace-count]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.18 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 18.** In $G = GL_3(\mathbb{F}_2)$, let $D$ be the subgroup of elements fixing both the point $100$ and the line $\lbrace 100, 010, 110 \rbrace$.

(a) Find $|D|$, and name a familiar group to which $D$ is isomorphic.
(b) How many points and how many lines of the Fano plane are fixed by every element of $D$?
(c) How many Sylow $2$-subgroups has $G$?

<details>
<summary>Solution</summary>

**Answer.** (a) $|D| = 8$ and $D \cong D_4$, the dihedral group of order $8$. (b) One point and one line. (c) $21$.

(a) A matrix fixes $\langle e_1 \rangle$ and $\langle e_1, e_2 \rangle$ exactly when it is upper triangular; over $\mathbb{F}_2$ the diagonal entries of an invertible triangular matrix are $1$. So $D = U_3(\mathbb{F}_2)$, with $2^3 = 8$ elements, the Heisenberg group over $\mathbb{F}_2$, which is isomorphic to $D_4$ ([[grp.linear.eg-heisenberg-over-f2-is-d4]]).

(b) A point fixed by $D$ is a vector $v$ with $gv = v$ for all $g \in D$. From $E_{12}(1)v = v$ we get $v_2 = 0$, and from $E_{23}(1)v = v$ we get $v_3 = 0$; so $v = 100$, and $100$ is fixed by $D$. For lines use statement 1 of [[grp.linear.points-and-hyperplanes]]: $g$ fixes $\ker f$ exactly when $g^{-T}$ fixes $f^T$. The matrices $g^{-T}$, $g \in D$, are the lower triangular ones; a vector fixed by $E_{21}(1)$ and $E_{32}(1)$ has $v_1 = 0$ and $v_2 = 0$, so it is $001$. So the only line fixed by $D$ is the kernel of the form $x_3$, which is $\lbrace 100, 010, 110 \rbrace$.

(c) $|G| = 168 = 8 \cdot 21$, so $D$ is a Sylow $2$-subgroup. Call a pair (point, line through it) a *flag*; there are $7 \cdot 3 = 21$ flags. $G$ is transitive on flags: for a flag $(y, m)$ choose a basis $v_1, v_2, v_3$ with $y = \langle v_1 \rangle$ and $m = \langle v_1, v_2 \rangle$; the matrix with these columns carries the flag of $D$ to $(y, m)$. So the stabilisers of the flags are the conjugates of $D$ ([[grp.actions.stabilisers-conjugate]]), and by [[grp.sylow.conjugacy]] they are all the Sylow $2$-subgroups. By (b), applied to each conjugate, a flag stabiliser fixes only the point and the line of its own flag, so different flags have different stabilisers. Hence there are exactly $21$ Sylow $2$-subgroups. (This agrees with [[grp.sylow.counting]]: $21$ is odd and divides $21$.)

**Techniques.** [[tech.stabilise-a-flag]]; [[tech.interpret-the-fixed-points]] (a fixed flag of a subgroup means the subgroup lies in that flag's stabiliser); [[tech.duality-by-transpose]] in (b).

**Where else.** For every $q$ the unitriangular group is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_q)$ and the Sylow $p$-subgroups correspond to the complete flags ([[grp.sylow.sylow-of-gl]], [[grp.linear.flag-action]]); that a $p$-subgroup fixes a point at all is [[grp.linear.p-subgroups-fix-a-vector]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.projective-space.19 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 19.** Let $X$ be a set with seven elements. A *plane structure* on $X$ is a set $\mathcal{L}$ of seven $3$-element subsets of $X$, called its lines, such that any two different elements of $X$ lie together in exactly one line.

(a) Prove that for every plane structure $\mathcal{L}$ on $X$ there is a bijection from $X$ to the set of points of the Fano plane that carries the lines of $\mathcal{L}$ to the lines of the Fano plane.
(b) How many plane structures are there on $X = \lbrace 1, 2, \dots, 7 \rbrace$?
(c) Let $\mathcal{L}_0$ be one plane structure on $X = \lbrace 1, \dots, 7 \rbrace$ and $K \le S_7$ the group of permutations carrying $\mathcal{L}_0$ to itself. Prove that the normaliser of $K$ in $S_7$ is $K$, and find the number of subgroups of $S_7$ conjugate to $K$.

<details>
<summary>Solution</summary>

(a) *Three lines through each point.* Let $p \in X$. Each of the six other elements lies on exactly one line with $p$, and each line through $p$ contains two of them. So exactly three lines pass through $p$.

*Naming the elements.* Choose a line and call it $\lbrace a, b, d \rbrace$, and choose $c$ not on it. Let $e$ be the third element of the line through $a$ and $c$, and $f$ the third element of the line through $b$ and $c$. Then $e \ne b, d$: the only line through $a$ and $b$, or through $a$ and $d$, is $\lbrace a, b, d \rbrace$, which does not contain $c$. In the same way $f \ne a, d$. And $e \ne f$, since otherwise the different lines $\lbrace a, c, e \rbrace$ and $\lbrace b, c, e \rbrace$ would both contain $c$ and $e$. So $a, b, c, d, e, f$ are six different elements; call the seventh $g$.

*The lines are forced.* The three lines through $a$ are $\lbrace a, b, d \rbrace$, $\lbrace a, c, e \rbrace$ and one more, which contains none of $b, d, c, e$ (each already lies on a line with $a$); so it is $\lbrace a, f, g \rbrace$. The same argument at $b$, with the lines $\lbrace a, b, d \rbrace$ and $\lbrace b, c, f \rbrace$, gives $\lbrace b, e, g \rbrace$; at $c$, with $\lbrace a, c, e \rbrace$ and $\lbrace b, c, f \rbrace$, it gives $\lbrace c, d, g \rbrace$. That is six lines. The seventh contains none of $a, b, c, g$, each of which already lies on three of the six; so it is $\lbrace d, e, f \rbrace$.

*The bijection.* Send $a, b, c, d, e, f, g$ to $100, 010, 001, 110, 101, 011, 111$. The seven lines $\lbrace a, b, d \rbrace$, $\lbrace a, c, e \rbrace$, $\lbrace b, c, f \rbrace$, $\lbrace a, f, g \rbrace$, $\lbrace b, e, g \rbrace$, $\lbrace c, d, g \rbrace$, $\lbrace d, e, f \rbrace$ go to

$$\lbrace 100, 010, 110 \rbrace,\ \lbrace 100, 001, 101 \rbrace,\ \lbrace 010, 001, 011 \rbrace,\ \lbrace 100, 011, 111 \rbrace,\ \lbrace 010, 101, 111 \rbrace,\ \lbrace 001, 110, 111 \rbrace,\ \lbrace 110, 101, 011 \rbrace,$$

each of the form $\lbrace x, y, x + y \rbrace$, and these are the seven lines of the Fano plane.

(b) **Answer: $30$.** The group $S_7$ acts on the set of plane structures on $X$, by applying a permutation to every line. There is at least one plane structure (carry the Fano plane over by any bijection), and by (a) any two are carried to each other by a permutation: if $\beta$ and $\beta'$ are the bijections of (a) for $\mathcal{L}$ and $\mathcal{L}'$, then $\beta'^{-1}\beta$ carries $\mathcal{L}$ to $\mathcal{L}'$. So the action is transitive. The stabiliser of $\mathcal{L}$ corresponds under $\beta$ to the group of collineations of the Fano plane, which has order $168$ ([[grp.linear.fano-plane]]). By [[grp.actions.orbit-stabiliser]] there are $7!/168 = 5040/168 = 30$ plane structures.

(c) **Answer: $30$ conjugates.** $K$ is the stabiliser of $\mathcal{L}_0$, of order $168$, and through a bijection $\beta$ as in (a) it acts on $X$ as $GL_3(\mathbb{F}_2)$ acts on the points of the Fano plane. Consider the action of $K$ on the $35$ three-element subsets of $X$. The seven lines form one orbit, since $GL_3(\mathbb{F}_2)$ is transitive on lines. The other $28$ subsets are the non-collinear ones, and they form one orbit, because $GL_3(\mathbb{F}_2)$ is transitive on non-collinear ordered triples ([[grp.linear.collinear-triples]]). So the only set of seven $3$-element subsets that $K$ carries to itself is $\mathcal{L}_0$: such a set is a union of orbits, and the orbits have sizes $7$ and $28$.

Let $\sigma \in S_7$ normalise $K$. For $k \in K$, $k\sigma(\mathcal{L}_0) = \sigma(\sigma^{-1}k\sigma)(\mathcal{L}_0) = \sigma(\mathcal{L}_0)$, because $\sigma^{-1}k\sigma \in K$. So $K$ carries the set $\sigma(\mathcal{L}_0)$ of seven $3$-element subsets to itself, hence $\sigma(\mathcal{L}_0) = \mathcal{L}_0$ and $\sigma \in K$. So $N_{S_7}(K) = K$, and the number of conjugates of $K$ is $[S_7 : K] = 30$ ([[grp.cosets.normaliser]]): one for each plane structure.

Since every collineation is an even permutation (Exercise 10), $K \le A_7$, and the same count inside $A_7$ gives orbits of $2520/168 = 15$ plane structures: the $30$ plane structures fall into two orbits of $15$ under $A_7$, and $A_7$ has two conjugacy classes of subgroups of this kind, of $15$ subgroups each.

**Techniques.** [[tech.compute-order-by-orbit-and-stabiliser]], used to count the orbit from the stabiliser; [[tech.act-by-conjugation-on-subgroups]] in (c); [[tech.interpret-the-fixed-points]] (a permutation normalising $K$ must fix what $K$ alone fixes).

**Where else.** Counting the labellings of a structure as $n!$ divided by the order of its symmetry group is also how the $5!/20 = 6$ labellings behind the outer automorphism of $S_6$ are counted ([[grp.linear.s6-outer-automorphism-from-pgl2-f5]], [[grp.permutations.outer-automorphism-of-s6]]); the two classes of $15$ subgroups of $A_7$ of index $15$ bear on [[grp.permutations.small-index-in-an]]; part (a) is Proof B of [[grp.linear.fano-plane]] run without coordinates.

</details>

## Techniques in this lesson

**[[tech.act-on-lines]]: let a linear group act on the lines through $0$.** The whole lesson studies this action. Used in the definition (kernel, fixed points as eigenlines), in every theorem, and in Exercises 2 and 9 (sorting elements by their fixed points). Where else: [[grp.linear.kernel-on-lines]], [[grp.linear.projective-line-action]], [[grp.linear.psl-simple]].

**[[tech.extend-to-a-basis]] (proposed): turn points in general position into part of a basis.** Independent spanning vectors are completed to a basis, and one matrix carries one basis to another; a spare or rescaled basis vector corrects the determinant. Used in Proof A of [[grp.linear.sl-two-transitive-on-points]], in the proofs of [[grp.linear.collinear-triples]] and [[grp.linear.projective-frames]] (Proof A), and in Exercise 14; the same step, untagged, appears in Exercises 5(c), 6(c) and 18(c). Where else: [[grp.linear.regular-action-on-bases]], [[grp.linear.transvections-conjugate.proof-adapt-a-basis-to-the-transvection]], [[grp.linear.pgl2-sharply-three-transitive.proof-rescale-a-basis-to-hit-the-third-line]].

**[[tech.duality-by-transpose]] (proposed): move hyperplanes as rows, by the inverse transpose.** A hyperplane is the kernel of a row $f$, and $g$ sends it to the kernel of $fg^{-1}$. Used in the proof of [[grp.linear.points-and-hyperplanes]], in [[grp.linear.eg-two-classes-of-s4-in-gl3-f2]], and in Exercises 7 and 18(b). Where else: the automorphism itself in [[x.grp.linear.gl-and-sl.14]]; the lower triangular group as the transpose-inverse image of the upper one ([[grp.linear.triangular-and-diagonal-groups]]); near to [[tech.dualise-the-statement]], which exchanges statements where this exchanges objects.

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let a count finish.** Used in Proof B of [[grp.linear.projective-frames]] (an orbit of $|PGL_n(\mathbb{F}_q)|$ frames among $|PGL_n(\mathbb{F}_q)|$ frames) and in Proof B of [[grp.linear.fano-plane]] (at most $168$ collineations, at least $168$ matrices). Where else: [[grp.linear.stabilisers-on-the-line.proof-count-and-compare]], [[grp.sylow.order-pq]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed by a faithful action and compare orders.** Used in [[grp.linear.eg-fano-plane-and-a-point-stabiliser]] (a group of order $24$ acting faithfully on four lines is $S_4$) and for the line stabilisers in the next example. Where else: [[grp.linear.eg-gl2-f2-is-s3]], [[grp.actions.cube-is-s4]], [[grp.linear.exceptional-isomorphisms]].

**[[tech.show-normal-as-a-kernel]]: a subgroup is normal because it is a kernel.** Used in the proof of [[grp.linear.point-stabiliser-structure]] for $Q$. Where else: [[grp.linear.sl-normal-in-gl.proof-kernel-of-determinant]], [[grp.linear.unitriangular-normal-in-triangular.proof-kernel-of-the-diagonal]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act.** Used in Exercise 5 (orbits of $P_x$ and of $Q_x$) and Exercise 14 (orbits of a line stabiliser, which are the orbits of the group on pairs). Where else: [[grp.linear.psl2-two-transitive]], [[grp.linear.bruhat]].

**[[tech.count-orbits-by-averaging]]: the number of orbits is the average number of fixed points.** Used in Exercise 8, in Exercise 9 (for the number $98$) and in Exercise 17. Where else: [[grp.actions.orbit-counting]], [[x.grp.linear.projective-line.09]].

**[[tech.compute-order-by-orbit-and-stabiliser]]: an order, or a count, is an orbit times a stabiliser.** Used in Exercise 6 and in Exercise 19 ($30 = 5040/168$). Where else: [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]], [[grp.actions.orbit-stabiliser]].

**[[tech.count-by-successive-choices]]** (Exercises 1, 4 and 14) and **[[tech.count-two-ways]]** (Exercise 1(c)). Where else: [[grp.linear.order-of-gl.proof-count-ordered-bases]], [[grp.linear.counting-subspaces.proof-count-independent-tuples-two-ways]].

**[[tech.stabilise-a-flag]]: triangular matrices are the stabiliser of a chain of subspaces.** Used in Exercises 6(c) and 18. Where else: [[grp.linear.triangular-and-diagonal-groups]], [[grp.linear.borel-subgroup]].

**[[tech.classify-matrices-by-canonical-form]]**, **[[tech.act-by-conjugation-on-elements]]** and **[[tech.expand-one-plus-nilpotent-binomially]]**, all in Exercise 9 (sorting by $\ker(g - I)$ and by the characteristic polynomial; a class as $168$ over a centraliser; $g^4 = I + (g - I)^4$). Where else: [[grp.linear.conjugacy-classes-of-gl2]], [[grp.actions.class-size]], [[grp.linear.orders-of-unipotent-matrices]].

**[[tech.check-on-generators]]** and **[[tech.abelianise]]**, in Exercise 10 (parity on a generating set; a perfect group has no homomorphism onto $\lbrace \pm 1 \rbrace$). Where else: [[x.grp.linear.projective-line.15]], [[grp.linear.sl-perfect]].

**[[tech.transport-structure-along-an-isomorphism]]** and **[[tech.reach-a-known-generating-set]]**, in Exercise 13. Where else: [[grp.linear.conjugacy-of-transvections]], [[grp.linear.transvections-generate]].

**[[tech.fibres-are-cosets]]** in Exercise 16; **[[tech.interpret-the-fixed-points]]** in Exercises 18 and 19; **[[tech.act-by-conjugation-on-subgroups]]** in Exercise 19(c). Where else: [[grp.actions.orbit-stabiliser.proof-coset-bijection]], [[grp.sylow.conjugacy]].

Exercises 2, 3, 11, 12 and 15 use no registered technique, and each says in its **Techniques** line what it uses instead. The blueprint's entry for this lesson also names `tech.orbit-stabiliser-count`, `tech.count-fixed-points` and `tech.normalise-by-transitivity`, which are not in the registry; the nearest registered ids ([[tech.compute-order-by-orbit-and-stabiliser]], [[tech.count-orbits-by-averaging]]) are used, and moving a configuration to a standard one by transitivity is covered here by [[tech.extend-to-a-basis]].

## Connections

- **What the results use.** The action on lines and its kernel ([[grp.linear.kernel-on-lines]]); the regular action of $GL_n(F)$ on ordered bases ([[grp.linear.regular-action-on-bases]]), on which $2$-transitivity, the orbits on triples and the theorem on frames all rest; transvections and how conjugation moves them ([[grp.linear.transvection]], [[grp.linear.conjugacy-of-transvections]]) for the subgroup $Q$ of a point stabiliser; the count of subspaces ([[grp.linear.counting-subspaces]]) and the order of $GL_n(\mathbb{F}_q)$ ([[grp.linear.order-of-gl]]); from the actions cluster, orbit–stabiliser, conjugate stabilisers and equivariant maps.
- **What they generalise.** The theorem on frames generalises sharp $3$-transitivity of $PGL_2(F)$ on the projective line ([[grp.linear.pgl2-sharply-three-transitive]]), and its Proof A is Proof B there in dimension $n$. $2$-transitivity of $SL_n(F)$ generalises statement 1 of [[grp.linear.psl2-two-transitive]].
- **What uses them.** Iwasawa's criterion applied to $PSL_n(F)$ needs exactly what is proved here: the action of $PSL_n(F)$ on points is faithful and $2$-transitive, hence primitive, and the point stabiliser contains the image of $Q_x$ as an abelian normal subgroup whose conjugates generate $PSL_n(F)$ ([[grp.linear.iwasawa]], [[grp.linear.psl-simple]]; Exercise 13). The point stabiliser and the flag stabiliser are the first parabolic subgroups ([[grp.linear.parabolic-subgroups]], [[grp.linear.borel-subgroup]]). The Fano plane and its $168$ collineations are used to identify $PSL_2(\mathbb{F}_7)$ with $GL_3(\mathbb{F}_2)$ ([[grp.linear.psl2-f7-is-gl3-f2]]).
- **What they illuminate elsewhere.** Points and lines of the Fano plane are two $2$-transitive actions of one group with equal fixed-point counts that are not isomorphic ([[grp.actions.false-equal-fixed-point-counts-isomorphic]], whose own witness is intransitive). $PGL_n(F)$ for $n \ge 3$ is $2$-transitive and not $3$-transitive ([[grp.permutations.false-2-transitive-is-3-transitive]]). The action of $GL_4(\mathbb{F}_q)$ on lines (Exercise 14) is primitive and not $2$-transitive ([[grp.permutations.false-primitive-is-2-transitive]]). The Fano plane is also the lattice of subgroups of $C_2^3$ ([[grp.linear.aut-of-elementary-abelian]]).
- **Same idea.** "An element is determined by the image of a rigid configuration, found by moving the configuration to a standard position" is shared with isometries of the plane and three non-collinear points ([[grp.linear.isometry-determined-by-three-points]]).
- **Easily confused.** $2$-transitive with $3$-transitive; distinct points with points in general position; $SL_n$ with $PSL_n$ (faithfulness) and $PSL_n$ with $PGL_n$ (transitivity on frames); a point stabiliser with $GL_{n-1}$; isomorphic stabilisers with isomorphic actions. Each is a false statement or a remark above, with a witness.
- No connection outside group theory and linear algebra was looked for.

## Check record

Written on 9 December 2026. Mathematically verified on 10 December 2026. Four objections were resolved concerning the fixed-point argument, the configurations counted in Exercise 4, the possible eigenvalues in Exercise 9, and the action used for Iwasawa’s criterion. SageMath independently checks the incidence matrix, the element-order and cycle table, and the order-24 subgroup classes in `../../audit/cas/sage/projective_space.py`.

**What the script asserts.** `checks/projective_space.py` builds $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$ and $\mathbb{F}_4 = \mathbb{F}_2[w]/(w^2 + w + 1)$ with exact arithmetic, and asserts:

- the pair: orders $6$ and $168$, the incidence numbers of the Fano plane, the $42 + 168$ ordered triples and their two orbits, and the stabiliser of order $4$ of a collinear triple;
- the definition: the counts of points, lines and hyperplanes for several $(q, n)$, the kernels for $GL_2(\mathbb{F}_2)$, $GL_3(\mathbb{F}_2)$, $GL_3(\mathbb{F}_3)$, and the fixed-point formula for every element of $GL_3(\mathbb{F}_2)$ and $GL_3(\mathbb{F}_3)$;
- $2$-transitivity of the group generated by the elementary transvections for eleven pairs $(q, n)$ with $n \le 4$, $q \le 7$; the two orbits on triples and their sizes for $(q, n) = (2,3), (3,3), (4,3), (2,4)$;
- frames: the number of frames, counted by brute force, equals $|PGL_n(\mathbb{F}_q)|$ and equals the orbit of the standard frame for seven pairs $(q, n)$; the stabiliser of the standard frame is the scalars in six groups;
- the point stabiliser: block shape, order, $Q$ as the transvections with direction $\langle e_1 \rangle$, the conjugation formula, and the orbits of $P$ and $Q$, in $GL_3(\mathbb{F}_2)$, $GL_3(\mathbb{F}_3)$, $GL_4(\mathbb{F}_2)$, $GL_2(\mathbb{F}_5)$, $GL_2(\mathbb{F}_2)$;
- points and hyperplanes: $\delta(g \cdot H) = g^{-T} \cdot \delta(H)$ and equal numbers of fixed points and hyperplanes, for all of $GL_3(\mathbb{F}_2)$ and $GL_2(\mathbb{F}_5)$ and for samples of $GL_3(\mathbb{F}_3)$ and $GL_4(\mathbb{F}_2)$; that the point stabiliser in $SL_n$ fixes no hyperplane for $n = 3, 4$;
- the Fano theorem: a search through all $5040$ permutations finds $168$ collineations, the images of the matrices, each additive;
- every example and false statement marked `script`, including the search showing that $GL_3(\mathbb{F}_2)$ has exactly fourteen subgroups of order $24$;
- the answers of Exercises 1, 2, 4, 5, 6, 7, 8, 9, 10, 13 (three groups), 14 ($q = 2, 3$, and the divisibility test for nine values of $q$), 15, 16 (for $GL_3(\mathbb{F}_2)$), 17 (for a family of subgroups of $GL_3(\mathbb{F}_2)$), 18 and 19 (a direct search finds $30$ plane structures).

**Scope of the original script.** The script exhaustively checks concrete claims in the pair, the theorem on the Fano plane and its two proofs, the examples, the false statements, and Exercises 1, 2, 4, 7, 8, 9, 10, 15, 18 and 19. A unit that states something for every $n$, every $q$ or every field is checked by proof, with some instances also tested by the script (its line in the script's output says which): the definition, the other five theorems, all proofs other than the two of the Fano theorem, and Exercises 5, 6, 13, 14, 16 and 17. Exercises 3, 11 and 12 have nothing for a script to assert. The proofs themselves are not checked by the script.

**Departures from the plan.**

- The lesson follows the blueprint entry `projective-space` in `lessons/blueprint/grp.linear.yaml`; all seven statement ids, six proof ids and five false-statement ids are kept.
- Proofs added: `projective-space-action.proof-count-vectors-and-read-off-eigenvectors`, `sl-two-transitive-on-points.proof-a-point-stabiliser-moves-the-other-points`, `point-stabiliser-structure.proof-read-off-the-first-column`, `projective-frames.proof-count-the-frames-over-a-finite-field`.
- [[grp.linear.collinear-triples]] is stated and proved for $SL_n(F)$, which is stronger than the plan's statement for $PGL_n(F)$. [[grp.linear.points-and-hyperplanes]] states "as many hyperplanes as points" as a bijection over any field and as a number only over $\mathbb{F}_q$, and proves non-isomorphism for $SL_n(F)$.
- The headline of [[grp.linear.false-pgl3-three-transitive]] carries "for $n \ge 3$", since the plan's wording is true for $n = 2$. The headline of [[grp.linear.false-same-fixed-points-means-equivalent]] says "finite".
- The pair is named `pair-three-points-and-seven-points`. Examples added: `eg-a-map-between-two-frames`. The plan's example on $P^2(\mathbb{F}_3)$ and $P^3(\mathbb{F}_2)$ is `eg-small-projective-spaces`.
- That $2$-transitive actions are primitive is proved inline (four lines) under [[grp.linear.sl-two-transitive-on-points]], because the lesson of `grp.permutations` that owns it is not yet written.
- Of the plan's five technique ids none is in the registry. Two are proposed in `proposals.yaml` (`tech.extend-to-a-basis`, `tech.duality-by-transpose`); for the other three the nearest registered ids are used.
- Nineteen exercises; all seventeen exercise themes of the plan are covered. The theme "the stabiliser of a point in $GL_3(\mathbb{F}_2)$ is $S_4$" is an example and Exercise 7.
