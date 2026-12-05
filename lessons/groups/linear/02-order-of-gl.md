---
id: lesson.grp.linear.order-of-gl
title: "How many invertible matrices: the orders of GL_n and SL_n over a finite field, bases and subspaces"
cluster: grp.linear
state: draft
assumes:
  - id: grp.linear.general-linear-group
    reason: Every count is a count of elements of GL_n(F_q); the proofs use its description as the matrices of non-zero determinant, equivalently the matrices whose columns form a basis.
  - id: grp.linear.sl-normal-in-gl
    reason: Proof A of the order of SL_n(F_q) uses that the determinant is a homomorphism from GL_n(F_q) onto F_q^* with kernel SL_n(F_q); the false statement about scalars uses that SL_n(F) is normal.
  - id: grp.linear.triangular-and-diagonal-groups
    reason: The solutions of Exercises 7 and 16 use the groups B_n and U_n and the description of B_n as the stabiliser of the standard flag.
  - id: grp.actions.action
    reason: The groups here act on vectors, bases, subspaces and flags; the example identifying GL_2(F_2) with S_3 uses that an action of G on a set X is a homomorphism G -> Sym(X).
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the order of GL_n and Proof B of the count of subspaces each compute the order of a stabiliser and multiply or divide by the size of an orbit; so do the solutions of Exercises 2, 7 and 15.
  - id: grp.cosets.lagrange
    reason: Proof A of the order of SL_n turns an index into a quotient of orders; the solution of Exercise 14 rules out elements of order 5 and 7 by it.
  - id: grp.homs.automorphism-group
    reason: The theorem on C_p^n is a statement about its automorphism group under composition.
  - id: grp.pgroups.elementary-abelian
    reason: The comparison of the two proofs of the theorem on C_p^n cites it (in an elementary abelian group, subgroups are subspaces and homomorphisms are linear maps); Exercise 9 re-proves the part it needs, that the subgroups of C_p^n are its F_p-subspaces, and the theorem on automorphisms is proved here without it.
  - id: grp.zoo.s3
    reason: The example identifying GL_2(F_2) names the group S_3 of permutations of three objects.
  - id: grp.products.internal-direct-product
    reason: The false statement that GL_n(F) is SL_n(F) times the scalars is settled with the criterion for an internal direct product.
  - id: grp.cosets.product-formula
    reason: The same false statement computes the order of the product of SL_n(F_q) and the scalars by |HK| = |H||K|/|H cap K|.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: The same false statement uses that F_q^* is cyclic to count the scalars of determinant 1.
  - id: grp.products.crt
    reason: The solution of Exercise 13 uses the isomorphism from Z/6 to Z/2 x Z/3 given by reduction.
  - id: grp.actions.cauchy
    reason: The solution of Exercise 14 remarks that an element of order 5 in GL_4(F_2) exists by Cauchy's theorem before exhibiting one.
  - id: grp.sylow.conjugacy
    reason: The solution of Exercise 16 counts the Sylow p-subgroups of GL_2(F_q) as the conjugates of one of them.
  - id: grp.actions.orbit-counting
    reason: The solution of Exercise 15 counts commuting pairs as the number of classes times the order of the group, which is the orbit-counting formula for conjugation.
techniques: [tech.count-by-successive-choices, tech.compute-order-by-orbit-and-stabiliser, tech.count-two-ways, tech.fibres-are-cosets, tech.stabilise-a-flag, tech.do-linear-algebra-over-fp, tech.pin-down-a-map-by-generator-images, tech.identify-by-a-faithful-action-and-order, tech.distinguish-by-an-invariant, tech.drop-a-hypothesis, tech.recognise-a-product-from-inside, tech.compare-sizes-to-force-equality, tech.map-into-a-product-by-components, tech.realise-inside-a-concrete-group, tech.count-orbits-by-averaging, tech.act-by-conjugation-on-subgroups, tech.classify-matrices-by-canonical-form, tech.tabulate-and-guess]
connections:
  - from: grp.linear.order-of-gl
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: Proof B counts the non-zero vectors as one orbit and finds the stabiliser of e_1, of order q^(n-1) |GL_(n-1)(F_q)|.
  - from: grp.linear.order-of-gl
    rel: uses
    to: grp.linear.regular-action-on-bases
    reason: Proof A counts ordered bases, which are in bijection with GL_n(F_q) because the action on ordered bases is simply transitive.
  - from: grp.linear.order-of-sl
    rel: uses
    to: grp.linear.sl-normal-in-gl
    reason: Proof A divides by the index q - 1 of the kernel of the determinant.
  - from: grp.linear.aut-of-elementary-abelian
    rel: equivalent-to
    to: grp.pgroups.elementary-abelian-automorphisms
    reason: Both say that Aut(C_p^n) is GL_n(F_p); here it is reached from matrices, there from p-groups.
  - from: grp.pgroups.elementary-abelian-subgroup-count
    rel: specialises
    to: grp.linear.counting-subspaces
    reason: The subgroups of order p^k of C_p^n are the k-dimensional subspaces of F_p^n, so their number is the count of subspaces with q = p.
  - from: grp.sylow.sylow-of-gl
    rel: uses
    to: grp.linear.order-of-gl
    reason: The exact power of p dividing |GL_n(F_p)| is p^(n(n-1)/2), read off the second form of the order, and that is |U_n(F_p)|.
  - from: grp.linear.projective-space-action
    rel: uses
    to: grp.linear.counting-subspaces
    reason: The points of projective space are the lines of F_q^n, and the case k = 1 of the count gives (q^n - 1)/(q - 1) of them.
  - from: grp.linear.eg-gl2-f2-is-s3
    rel: illuminates
    to: grp.zoo.s3
    reason: S_3 appears as the group of invertible 2 x 2 matrices over F_2, through its faithful action on the three non-zero vectors.
  - from: grp.linear.false-gl-is-sl-times-scalars
    rel: contrasts-with
    to: grp.linear.sl-normal-in-gl
    reason: GL_n(F) always splits over SL_n(F) by the matrices diag(d, 1, ..., 1), which form a normal subgroup only when n = 1 or F = F_2; the scalars are normal, but for F = F_q they give a direct product only when gcd(n, q - 1) = 1.
checks:
  scripts: [checks/order_of_gl.py]
  attack: {date: 2026-12-05, objections: 24, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 17 changed units and the front matter"}
---

# How many invertible matrices: the orders of $GL_n$ and $SL_n$ over a finite field, bases and subspaces

Throughout, $F$ is a field and $F^\ast$ its group of non-zero elements under multiplication. $\mathbb{F}_q$ is the field with $q$ elements, where $q = p^k$ is a power of a prime $p$; the field $\mathbb{F}_4$ is $\mathbb{F}_2[w]/(w^2 + w + 1)$, with elements $0, 1, w, w^2 = w + 1$. Vectors are columns, and a matrix $g$ acts on them on the left, $v \mapsto gv$. $e_1, \dots, e_n$ is the standard basis of $F^n$, and $\langle v_1, \dots, v_k \rangle$ is the span of $v_1, \dots, v_k$. The groups $GL_n(F)$, $SL_n(F)$, $B_n(F)$, $U_n(F)$ and $T_n(F)$ are those of [[grp.linear.general-linear-group]], [[grp.linear.special-linear-group]] and [[grp.linear.triangular-and-diagonal-groups]]. Linear algebra over a field is taken as known (bases, dimension, rank, the determinant and its multiplicativity, and that a square matrix is invertible exactly when its columns form a basis); where a step uses one of its facts, the step says which.

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-gl2-f2-and-gl2-f3 check=attacked,script -->
**Two small groups of matrices, counted.**

*Case 1: $GL_2(\mathbb{F}_2)$ moving the non-zero vectors.* The plane $\mathbb{F}_2^2$ has four vectors, and three of them are non-zero:

$$v_1 = \begin{pmatrix} 1 \\ 0 \end{pmatrix}, \qquad v_2 = \begin{pmatrix} 0 \\ 1 \end{pmatrix}, \qquad v_3 = \begin{pmatrix} 1 \\ 1 \end{pmatrix}.$$

An invertible matrix sends non-zero vectors to non-zero vectors, and different vectors to different vectors, so each of the six matrices of $GL_2(\mathbb{F}_2)$ permutes $v_1, v_2, v_3$. Writing $i$ for $v_i$, and naming the matrices as in [[grp.linear.eg-gl2-f2]]:

| Matrix | Rows | Sends $v_1, v_2, v_3$ to | Permutation |
|---|---|---|---|
| $I$ | $(1, 0), (0, 1)$ | $v_1, v_2, v_3$ | $e$ |
| $u$ | $(1, 1), (0, 1)$ | $v_1, v_3, v_2$ | $(2\,3)$ |
| $l$ | $(1, 0), (1, 1)$ | $v_3, v_2, v_1$ | $(1\,3)$ |
| $s$ | $(0, 1), (1, 0)$ | $v_2, v_1, v_3$ | $(1\,2)$ |
| $r$ | $(0, 1), (1, 1)$ | $v_2, v_3, v_1$ | $(1\,2\,3)$ |
| $r'$ | $(1, 1), (1, 0)$ | $v_3, v_1, v_2$ | $(1\,3\,2)$ |

For instance $u v_2 = \begin{pmatrix} 1 \\ 1 \end{pmatrix} = v_3$ and $u v_3 = \begin{pmatrix} 1 + 1 \\ 1 \end{pmatrix} = v_2$. The six matrices give the six permutations of three objects, each exactly once.

*Case 2: $GL_2(\mathbb{F}_3)$ built column by column.* Over $\mathbb{F}_3 = \lbrace 0, 1, 2 \rbrace$ a $2 \times 2$ matrix is a pair of columns. For the matrix to be invertible its first column must be non-zero: $9 - 1 = 8$ choices. Fix the first column, say $e_1$. The matrix with columns $e_1$ and $(b, d)$ has determinant $d$, so it is invertible exactly when $d \ne 0$: the second column may be any of the $9$ vectors except the $3$ vectors $0, e_1, 2e_1$ of the line through $e_1$, leaving $6$. The same happens for every first column $c$: the determinant vanishes exactly when the two columns are linearly dependent, that is, when the second is one of the three multiples $0, c, 2c$ of the first. So

$$|GL_2(\mathbb{F}_3)| = 8 \times 6 = 48 .$$

**Prompt.** In Case 1, what does a matrix have to do to $v_1$ and $v_2$, and why does that already decide what it does to $v_3$? In Case 2, what is forbidden for the second column, and why? Write the count of Case 1 in the same form as the count of Case 2. What is being counted in both?

<details>
<summary>What the two cases share</summary>

In both cases a matrix is the same thing as its list of columns, the images $g e_1, g e_2$ of the standard basis, and the matrix is invertible exactly when those columns form a basis. So both counts are counts of **ordered bases** of the plane: the first vector is any non-zero vector, and the second is any vector off the line spanned by the first.

Over $\mathbb{F}_q$ a line has $q$ vectors, so this gives $(q^2 - 1)(q^2 - q)$: for $q = 3$ it is $8 \times 6 = 48$, and for $q = 2$ it is $3 \times 2 = 6$. In Case 1 the line through a non-zero vector $v$ is just $\lbrace 0, v \rbrace$, so an ordered basis is any ordered pair of distinct non-zero vectors. The matrix sends $v_3 = v_1 + v_2$ to $g v_1 + g v_2$, the third non-zero vector, so the pair of images of $v_1, v_2$ decides the whole permutation, and every ordered pair of distinct non-zero vectors occurs. That is why the six matrices give the six permutations. The lesson proves the count for all $n$ and $q$, in two ways, and then counts subspaces in the same manner.

</details>

## Statements

<!-- unit: kind=theorem id=grp.linear.regular-action-on-bases check=attacked -->
**Theorem ($GL_n$ acts simply transitively on ordered bases).** Let $F$ be any field and $n \ge 1$. An *ordered basis* of $F^n$ is a list $(v_1, \dots, v_n)$ of vectors forming a basis. The rule

$$g \cdot (v_1, \dots, v_n) = (g v_1, \dots, g v_n)$$

is an action of $GL_n(F)$ on the set of ordered bases, and:

1. For any two ordered bases there is exactly one $g \in GL_n(F)$ carrying the first to the second. (An action with this property is called *simply transitive*, or *regular*.) In particular, sending $g$ to its list of columns $(g e_1, \dots, g e_n)$ is a bijection from $GL_n(F)$ to the set of ordered bases of $F^n$.
2. For $1 \le k \le n$, $GL_n(F)$ acts transitively on the set of linearly independent $k$-tuples of vectors of $F^n$, by the same rule.
3. For $0 \le k \le n$, $GL_n(F)$ acts transitively on the set of $k$-dimensional subspaces of $F^n$, by $g \cdot W = gW = \lbrace gw : w \in W \rbrace$.

<!-- unit: kind=theorem id=grp.linear.count-independent-tuples check=attacked -->
**Lemma (independent tuples over a finite field).** For $0 \le k \le n$, the number of linearly independent $k$-tuples $(v_1, \dots, v_k)$ of vectors of $\mathbb{F}_q^n$ is

$$N_q(n, k) = \prod_{i=0}^{k-1} (q^n - q^i) = (q^n - 1)(q^n - q) \cdots (q^n - q^{k-1}),$$

the empty product $1$ when $k = 0$.

<!-- unit: kind=theorem id=grp.linear.order-of-gl check=attacked -->
**Theorem (the order of $GL_n(\mathbb{F}_q)$).** For $n \ge 1$ and every prime power $q$,

$$|GL_n(\mathbb{F}_q)| = \prod_{i=0}^{n-1} (q^n - q^i) = q^{n(n-1)/2} \prod_{i=1}^{n} (q^i - 1).$$

In particular, if $q$ is a power of the prime $p$, the largest power of $p$ dividing $|GL_n(\mathbb{F}_q)|$ is $q^{n(n-1)/2}$, because no factor $q^i - 1$ is divisible by $p$.

<!-- unit: kind=theorem id=grp.linear.order-of-sl check=attacked -->
**Theorem (the order of $SL_n(\mathbb{F}_q)$).** For $n \ge 1$ and every prime power $q$,

$$|SL_n(\mathbb{F}_q)| = \frac{|GL_n(\mathbb{F}_q)|}{q - 1} = q^{n(n-1)/2} \prod_{i=2}^{n} (q^i - 1).$$

For $n = 1$ the product is empty and $SL_1(\mathbb{F}_q) = \lbrace 1 \rbrace$.

<!-- unit: kind=theorem id=grp.linear.counting-subspaces check=attacked -->
**Theorem (counting subspaces).** For $0 \le k \le n$, the number of $k$-dimensional subspaces of $\mathbb{F}_q^n$ is

$$\binom{n}{k}_q = \prod_{i=0}^{k-1} \frac{q^{n-i} - 1}{q^{i+1} - 1} = \frac{N_q(n, k)}{N_q(k, k)} = \frac{|GL_n(\mathbb{F}_q)|}{|GL_k(\mathbb{F}_q)|\,|GL_{n-k}(\mathbb{F}_q)|\, q^{k(n-k)}},$$

with $|GL_0(\mathbb{F}_q)|$ read as $1$. The number $\binom{n}{k}_q$ is called a *Gaussian binomial coefficient*. For $k = 1$ it is $(q^n - 1)/(q - 1)$, the number of lines.

<!-- unit: kind=theorem id=grp.linear.aut-of-elementary-abelian check=attacked -->
**Theorem (the automorphisms of $C_p^n$).** Let $p$ be a prime and $n \ge 1$. Write the direct product $C_p^n$ of $n$ cyclic groups of order $p$ additively, as the group $\mathbb{F}_p^n$ of column vectors under addition (a generator of the $j$-th factor becomes $e_j$). Then every automorphism of this group has the form $x \mapsto Ax$ for exactly one $A \in GL_n(\mathbb{F}_p)$, every $A \in GL_n(\mathbb{F}_p)$ gives an automorphism in this way, and the map sending the automorphism to $A$ is an isomorphism

$$\mathrm{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p) .$$

So $|\mathrm{Aut}(C_p^n)| = (p^n - 1)(p^n - p) \cdots (p^n - p^{n-1})$.

## Proofs

<!-- unit: kind=proof id=grp.linear.regular-action-on-bases.proof-matrix-with-given-columns of=grp.linear.regular-action-on-bases check=attacked -->
**Proof that $GL_n(F)$ acts simply transitively on ordered bases.**

*Idea.* The matrix sending $e_1, \dots, e_n$ to $v_1, \dots, v_n$ is the matrix with columns $v_1, \dots, v_n$, and nothing else does it. Every other statement is reduced to this one by extending to a basis.

*It is an action.* Let $g \in GL_n(F)$ and let $(v_1, \dots, v_n)$ be an ordered basis. The map $v \mapsto gv$ is linear and injective, so it sends linearly independent vectors to linearly independent vectors; $n$ independent vectors in the $n$-dimensional space $F^n$ form a basis (linear algebra). So $(gv_1, \dots, gv_n)$ is an ordered basis. The identity matrix fixes every list, and $(gh)v_j = g(hv_j)$ for each $j$, so the two axioms of an action hold ([[grp.actions.action]]).

*Statement 1.* For an ordered basis $\mathcal{B} = (v_1, \dots, v_n)$ let $M_{\mathcal{B}}$ be the matrix whose $j$-th column is $v_j$. Column $j$ of any matrix $g$ is $g e_j$, so $M_{\mathcal{B}}$ is the only matrix with $M_{\mathcal{B}} e_j = v_j$ for all $j$, and it is invertible because its columns form a basis (linear algebra). So $M_{\mathcal{B}}$ is the unique element of $GL_n(F)$ carrying the standard basis $(e_1, \dots, e_n)$ to $\mathcal{B}$. Now let $\mathcal{B}'$ be a second ordered basis, and let $h \in GL_n(F)$. For each $j$, $h v_j = h M_{\mathcal{B}} e_j$, so $h$ carries $\mathcal{B}$ to $\mathcal{B}'$ exactly when $h M_{\mathcal{B}} e_j = M_{\mathcal{B}'} e_j$ for every $j$. Two matrices that agree on a basis are equal, so this says $h M_{\mathcal{B}} = M_{\mathcal{B}'}$, that is, $h = M_{\mathcal{B}'} M_{\mathcal{B}}^{-1}$. So exactly one element carries $\mathcal{B}$ to $\mathcal{B}'$. Taking $\mathcal{B}$ to be the standard basis shows that $g \mapsto (ge_1, \dots, ge_n)$ is a bijection onto the set of ordered bases.

*Statement 2.* A linearly independent $k$-tuple extends to an ordered basis by adding $n - k$ further vectors (linear algebra). Given two independent $k$-tuples, extend each to an ordered basis; by statement 1 some $g$ carries the first basis to the second, and in particular carries the first $k$-tuple to the second.

*Statement 3.* If $\dim W = k$ then $gW$ is a subspace, and $\dim gW = k$ because $g$ is injective; $IW = W$ and $(gh)W = g(hW)$, so this is an action. For $k = 0$ there is only the zero subspace. For $k \ge 1$, given $k$-dimensional subspaces $W$ and $W'$, choose bases $(w_1, \dots, w_k)$ of $W$ and $(w'_1, \dots, w'_k)$ of $W'$. These are independent $k$-tuples, so by statement 2 some $g$ has $g w_i = w'_i$ for each $i$. Then $gW$ is spanned by the vectors $g w_i = w'_i$, so $gW = W'$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.linear.general-linear-group]], and from linear algebra: injective linear maps preserve independence; independent sets extend to bases; a square matrix is invertible exactly when its columns form a basis.
*Packaging.* Direct; statements 2 and 3 are reduced to statement 1.

<!-- unit: kind=proof id=grp.linear.count-independent-tuples.proof-avoid-the-span of=grp.linear.count-independent-tuples check=attacked -->
**Proof of the count of independent tuples.**

*Idea.* Choose the vectors one at a time. Each new vector must avoid the span of the earlier ones, and that span has the same size whatever the earlier choices were.

Let $0 \le i < k$ and suppose $(v_1, \dots, v_i)$ is linearly independent. Then $(v_1, \dots, v_i, v)$ is linearly independent exactly when $v$ does not lie in $S = \langle v_1, \dots, v_i \rangle$: if $v \in S$ there is a non-trivial relation, and if $v \notin S$ a relation $a_1 v_1 + \dots + a_i v_i + a v = 0$ must have $a = 0$ (otherwise $v$ would lie in $S$), and then all $a_j = 0$ by the independence of $v_1, \dots, v_i$. The subspace $S$ has basis $v_1, \dots, v_i$, so the map $(a_1, \dots, a_i) \mapsto a_1 v_1 + \dots + a_i v_i$ is a bijection from $\mathbb{F}_q^i$ to $S$, and $|S| = q^i$ (for $i = 0$, $S = \lbrace 0 \rbrace$ has $q^0 = 1$ element). So there are exactly $q^n - q^i$ ways to extend $(v_1, \dots, v_i)$, the same number for every independent $i$-tuple.

Every independent $k$-tuple is reached in exactly one way by choosing $v_1$, then $v_2$, and so on, since every initial segment of an independent tuple is independent. Multiplying the numbers of choices at the steps $i = 0, 1, \dots, k - 1$ gives $\prod_{i=0}^{k-1} (q^n - q^i)$. $\blacksquare$

*Uses.* Linear algebra only.
*Packaging.* Direct; a count by successive choices, which is an induction on $k$.

<!-- unit: kind=proof id=grp.linear.order-of-gl.proof-count-ordered-bases of=grp.linear.order-of-gl check=attacked -->
**Proof A of the order of $GL_n(\mathbb{F}_q)$: count ordered bases.**

*Idea.* A matrix is its list of columns, and it is invertible exactly when the columns form a basis; the $i$-th column must avoid the $q^{i-1}$ vectors in the span of the earlier ones.

By statement 1 of [[grp.linear.regular-action-on-bases]], $g \mapsto (ge_1, \dots, ge_n)$ is a bijection from $GL_n(\mathbb{F}_q)$ to the set of ordered bases of $\mathbb{F}_q^n$. An ordered basis is the same as a linearly independent $n$-tuple, since $n$ independent vectors in an $n$-dimensional space form a basis. By [[grp.linear.count-independent-tuples]] with $k = n$ there are $\prod_{i=0}^{n-1} (q^n - q^i)$ of these.

For the second form, write $q^n - q^i = q^i (q^{n-i} - 1)$. The product of the factors $q^i$ for $i = 0, \dots, n-1$ is $q^{0 + 1 + \dots + (n-1)} = q^{n(n-1)/2}$, and as $i$ runs over $0, \dots, n-1$ the exponent $n - i$ runs over $n, \dots, 1$. So the product is $q^{n(n-1)/2} \prod_{j=1}^n (q^j - 1)$.

For the power of $p$: $q^j$ is divisible by $p$ for $j \ge 1$, so $q^j - 1$ leaves remainder $p - 1$ on division by $p$ and is not divisible by $p$. Since $p$ is prime, the product of the factors $q^j - 1$ is not divisible by $p$ either, and the exact power of $p$ dividing the order is that of $q^{n(n-1)/2}$. $\blacksquare$

*Uses.* [[grp.linear.regular-action-on-bases]], [[grp.linear.count-independent-tuples]].
*Packaging.* Direct; a bijection followed by a count.

<!-- unit: kind=proof id=grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors of=grp.linear.order-of-gl check=attacked -->
**Proof B of the order of $GL_n(\mathbb{F}_q)$: the orbit of $e_1$ and its stabiliser.**

*Idea.* $GL_n(\mathbb{F}_q)$ moves $e_1$ to every non-zero vector, and the matrices fixing $e_1$ are built from an arbitrary row and a matrix in $GL_{n-1}(\mathbb{F}_q)$. Induct on $n$.

We prove the second form, $|GL_n(\mathbb{F}_q)| = q^{n(n-1)/2} \prod_{i=1}^n (q^i - 1)$, by induction on $n$; Proof A shows that it equals the first. For $n = 1$, $GL_1(\mathbb{F}_q) = \mathbb{F}_q^\ast$ has $q - 1$ elements, as the formula says.

Let $n \ge 2$ and let $G = GL_n(\mathbb{F}_q)$ act on the set $X$ of non-zero vectors of $\mathbb{F}_q^n$ by $g \cdot v = gv$; an invertible matrix sends non-zero vectors to non-zero vectors, so this is an action. A single non-zero vector is a linearly independent $1$-tuple, so by statement 2 of [[grp.linear.regular-action-on-bases]] the orbit of $e_1$ is all of $X$, which has $q^n - 1$ elements.

The stabiliser of $e_1$ consists of the $g \in G$ with $g e_1 = e_1$, that is, whose first column is $e_1$. Such a matrix has the block form

$$g = \begin{pmatrix} 1 & b \\ 0 & A \end{pmatrix},$$

where $b$ is a row of length $n - 1$, $0$ is a column of $n - 1$ zeros and $A$ is an $(n-1) \times (n-1)$ matrix. Expanding the determinant along the first column gives $\det g = \det A$, so $g$ is invertible exactly when $A \in GL_{n-1}(\mathbb{F}_q)$. The row $b$ is arbitrary: $q^{n-1}$ choices. So $|G_{e_1}| = q^{n-1} \, |GL_{n-1}(\mathbb{F}_q)|$.

By [[grp.actions.orbit-stabiliser]] and the induction hypothesis,

$$|GL_n(\mathbb{F}_q)| = (q^n - 1) \cdot q^{n-1} \cdot q^{(n-1)(n-2)/2} \prod_{i=1}^{n-1} (q^i - 1) = q^{n(n-1)/2} \prod_{i=1}^{n} (q^i - 1),$$

because $(n - 1) + (n-1)(n-2)/2 = (n-1)n/2$. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.linear.regular-action-on-bases]] (statement 2, for $k = 1$ only), and the expansion of a determinant along a column.
*Packaging.* Induction on $n$.

**Comparing the two proofs.** Proof A counts a set that the group is in bijection with; it uses no group theory beyond the definition, and it counts more than the group: the same lemma counts independent $k$-tuples, which is what the count of subspaces needs. Proof B uses the action and gives structure that Proof A hides: the stabiliser of $e_1$ is the set of matrices displayed above, of order $q^{n-1} |GL_{n-1}(\mathbb{F}_q)|$ (the stabiliser of any other non-zero vector $v$ is its conjugate $h G_{e_1} h^{-1}$, for any $h$ with $h e_1 = v$). The map sending a matrix of $G_{e_1}$ to its block $A$ is a homomorphism (block multiplication gives $\begin{pmatrix} 1 & b \\ 0 & A \end{pmatrix} \begin{pmatrix} 1 & b' \\ 0 & A' \end{pmatrix} = \begin{pmatrix} 1 & b' + bA' \\ 0 & AA' \end{pmatrix}$), with kernel the $q^{n-1}$ matrices with $A = I$, which multiply by adding their rows $b$. So the stabiliser has a normal subgroup isomorphic to $(\mathbb{F}_q^{n-1}, +)$, the kernel, with quotient isomorphic to $GL_{n-1}(\mathbb{F}_q)$ (the map is onto, since $b = 0$ is allowed), and the recursion of Proof B is a statement about subgroups, not only about numbers. The two proofs are close relatives, since Proof B's first factor $q^n - 1$ is Proof A's choice of first column; but Proof A builds each matrix and Proof B divides the group into cosets of a stabiliser, so they are counted here as two ideas. Proof B is the one that generalises to groups given as symmetries of something, where no "list of columns" is available: the order of the rotation group of a cube is found the same way in [[grp.actions.eg-cube-rotations]].

<!-- unit: kind=proof id=grp.linear.order-of-sl.proof-index-of-the-kernel of=grp.linear.order-of-sl check=attacked -->
**Proof A of the order of $SL_n(\mathbb{F}_q)$: the index of a kernel.**

*Idea.* $SL_n(\mathbb{F}_q)$ is the kernel of a homomorphism onto a group of order $q - 1$.

By [[grp.linear.sl-normal-in-gl]], the determinant is a homomorphism from $GL_n(\mathbb{F}_q)$ onto $\mathbb{F}_q^\ast$ with kernel $SL_n(\mathbb{F}_q)$, and $GL_n(\mathbb{F}_q)/SL_n(\mathbb{F}_q) \cong \mathbb{F}_q^\ast$; so $[GL_n(\mathbb{F}_q) : SL_n(\mathbb{F}_q)] = q - 1$. By Lagrange's theorem ([[grp.cosets.lagrange]]), $|GL_n(\mathbb{F}_q)| = (q - 1)\,|SL_n(\mathbb{F}_q)|$. Dividing the second form of [[grp.linear.order-of-gl]] by $q - 1$, which is its factor with $i = 1$, gives the formula. $\blacksquare$

*Uses.* [[grp.linear.sl-normal-in-gl]], [[grp.cosets.lagrange]], [[grp.linear.order-of-gl]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.order-of-sl.proof-last-column-on-an-affine-hyperplane of=grp.linear.order-of-sl check=attacked -->
**Proof B of the order of $SL_n(\mathbb{F}_q)$: count column by column, with a condition on the last column.**

*Idea.* Choose the first $n - 1$ columns as for $GL_n$. The determinant is then a non-zero linear function of the last column, and it takes the value $1$ on exactly $q^{n-1}$ vectors.

A matrix in $SL_n(\mathbb{F}_q)$ is invertible, so its first $n - 1$ columns $c_1, \dots, c_{n-1}$ are linearly independent; by [[grp.linear.count-independent-tuples]] there are $N_q(n, n-1) = \prod_{i=0}^{n-2} (q^n - q^i)$ such lists. Fix one. Let $\lambda(v) = \det(c_1, \dots, c_{n-1}, v)$, the determinant of the matrix with these columns. The determinant is linear in each column (linear algebra), so $\lambda : \mathbb{F}_q^n \to \mathbb{F}_q$ is linear. It is not zero: extend $c_1, \dots, c_{n-1}$ to a basis by a vector $v$, and then $\lambda(v) \ne 0$. A non-zero linear map to the one-dimensional space $\mathbb{F}_q$ is onto, so its kernel has dimension $n - 1$ and $q^{n-1}$ elements. Choose $v_0$ with $\lambda(v_0) = 1$; then $\lambda(v) = 1$ exactly when $\lambda(v - v_0) = 0$, that is, when $v$ lies in the translate $v_0 + \ker \lambda$, which has $q^{n-1}$ elements. Each such $v$ completes $c_1, \dots, c_{n-1}$ to a matrix of determinant $1$. So

$$|SL_n(\mathbb{F}_q)| = q^{n-1} \prod_{i=0}^{n-2} (q^n - q^i) = \frac{q^{n-1}}{q^n - q^{n-1}} \prod_{i=0}^{n-1} (q^n - q^i) = \frac{|GL_n(\mathbb{F}_q)|}{q - 1}. \qquad \blacksquare$$

For $n = 1$ the argument reads: there are no earlier columns, $\lambda(v) = v$, and exactly $q^0 = 1$ entry has determinant $1$.

*Uses.* [[grp.linear.count-independent-tuples]], and from linear algebra: the determinant is linear in each column, and the dimension of the kernel of a linear map.
*Packaging.* Direct; a count by successive choices.

**Comparing the two proofs.** Proof A is one line once the determinant is known to be a surjective homomorphism, and it says more than the count: every fibre of the determinant is a coset of $SL_n$, so every non-zero value is taken equally often. Proof B uses no group theory, only linear algebra, and it shows where the factor $q - 1$ goes: the last column has $q^n - q^{n-1} = q^{n-1}(q - 1)$ choices for $GL_n$ and $q^{n-1}$ for $SL_n$. Proof B also adapts to counting matrices with any prescribed non-zero determinant, but so does Proof A, by the cosets. Proof A generalises to any surjective homomorphism; Proof B to any condition that is affine in one column.

<!-- unit: kind=proof id=grp.linear.counting-subspaces.proof-count-independent-tuples-two-ways of=grp.linear.counting-subspaces check=attacked -->
**Proof A of the count of subspaces: count independent tuples in two ways.**

*Idea.* An independent $k$-tuple is the same as a $k$-dimensional subspace together with an ordered basis of it. Every subspace has the same number of ordered bases.

Let $0 \le k \le n$ and let $P$ be the set of pairs $(W, (w_1, \dots, w_k))$ with $W$ a $k$-dimensional subspace of $\mathbb{F}_q^n$ and $(w_1, \dots, w_k)$ an ordered basis of $W$.

*First count.* Sending a pair to its tuple is a bijection from $P$ to the set of linearly independent $k$-tuples in $\mathbb{F}_q^n$: the tuple is independent, and an independent $k$-tuple is a basis of exactly one $k$-dimensional subspace, its span. So $|P| = N_q(n, k)$ by [[grp.linear.count-independent-tuples]].

*Second count.* Fix $W$ of dimension $k$, and choose a basis $u_1, \dots, u_k$ of it. The map $(a_1, \dots, a_k) \mapsto a_1 u_1 + \dots + a_k u_k$ is a linear bijection from $\mathbb{F}_q^k$ to $W$, so it carries the ordered bases of $\mathbb{F}_q^k$ onto the ordered bases of $W$, and $W$ has $N_q(k, k)$ ordered bases. So $|P| = (\text{number of } k\text{-dimensional subspaces}) \times N_q(k, k)$.

Equating the two counts,

$$\binom{n}{k}_q = \frac{N_q(n, k)}{N_q(k, k)} = \prod_{i=0}^{k-1} \frac{q^n - q^i}{q^k - q^i} = \prod_{i=0}^{k-1} \frac{q^{n-i} - 1}{q^{k-i} - 1} ,$$

after cancelling $q^i$ from the $i$-th factor. As $i$ runs over $0, \dots, k-1$, so does $k - 1 - i$, so the denominators $q^{k-i} - 1$ are the numbers $q^{i+1} - 1$ in another order, and the product is the one in the statement. $\blacksquare$

*Uses.* [[grp.linear.count-independent-tuples]].
*Packaging.* Direct; a double count.

<!-- unit: kind=proof id=grp.linear.counting-subspaces.proof-orbit-stabiliser-with-a-block-triangular-stabiliser of=grp.linear.counting-subspaces check=attacked -->
**Proof B of the count of subspaces: one orbit, and a block triangular stabiliser.**

*Idea.* $GL_n$ moves any $k$-dimensional subspace to any other, and the matrices fixing $\langle e_1, \dots, e_k \rangle$ are the block upper triangular ones, whose order can be read off their blocks.

The cases $k = 0$ and $k = n$ are single subspaces, and the formula gives $1$; let $0 < k < n$. By statement 3 of [[grp.linear.regular-action-on-bases]], $G = GL_n(\mathbb{F}_q)$ acts transitively on the $k$-dimensional subspaces, so their number is the size of the orbit of $V_k = \langle e_1, \dots, e_k \rangle$.

*The stabiliser.* Since $g$ is injective, $gV_k$ has dimension $k$, so $gV_k = V_k$ exactly when $gV_k \subseteq V_k$, that is, when $g e_j \in V_k$ for $j = 1, \dots, k$. Column $j$ of $g$ is $g e_j$, and it lies in $V_k$ exactly when its entries in rows $k + 1, \dots, n$ are zero. So the stabiliser consists of the invertible matrices of the block form

$$g = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}$$

with $A$ of size $k \times k$, $B$ of size $k \times (n-k)$ and $D$ of size $(n-k) \times (n-k)$. The determinant of a block triangular matrix is $\det A \det D$ (linear algebra), so $g$ is invertible exactly when $A \in GL_k(\mathbb{F}_q)$ and $D \in GL_{n-k}(\mathbb{F}_q)$, while $B$ is arbitrary. Hence

$$|G_{V_k}| = |GL_k(\mathbb{F}_q)| \, |GL_{n-k}(\mathbb{F}_q)| \, q^{k(n-k)} .$$

By [[grp.actions.orbit-stabiliser]] the number of $k$-dimensional subspaces is $|G| / |G_{V_k}|$, which is the last expression in the statement. To see that it equals the product, write each order in the second form of [[grp.linear.order-of-gl]]. The powers of $q$ cancel, because $\tfrac{k(k-1)}{2} + \tfrac{(n-k)(n-k-1)}{2} + k(n-k) = \tfrac{n(n-1)}{2}$, and what is left is

$$\frac{\prod_{i=1}^{n} (q^i - 1)}{\prod_{i=1}^{k} (q^i - 1) \prod_{i=1}^{n-k} (q^i - 1)} = \frac{\prod_{i=n-k+1}^{n} (q^i - 1)}{\prod_{i=1}^{k} (q^i - 1)} = \prod_{i=0}^{k-1} \frac{q^{n-i} - 1}{q^{i+1} - 1} . \qquad \blacksquare$$

*Uses.* [[grp.linear.regular-action-on-bases]], [[grp.actions.orbit-stabiliser]], [[grp.linear.order-of-gl]], and the determinant of a block triangular matrix.
*Packaging.* Direct.

**Comparing the two proofs.** Proof A needs only the count of independent tuples and no group. Proof B needs the order of $GL$ and the action, and in exchange it finds the stabiliser of a subspace, a *parabolic subgroup* ([[grp.linear.parabolic-subgroups]]): for $k = 1$ and $n = 2$ it is $B_2(\mathbb{F}_q)$, and the stabiliser of a complete flag, which is the intersection of such stabilisers, is $B_n(\mathbb{F}_q)$ (Exercise 7). Proof B's last expression is visibly unchanged when $k$ is replaced by $n - k$, a symmetry that the product form hides (Exercise 8). Neither proof shows that $\binom{n}{k}_q$ is a polynomial in $q$; a third idea, sorting the subspaces by the pivots of a normal form, does (Exercise 19).

<!-- unit: kind=proof id=grp.linear.aut-of-elementary-abelian.proof-additive-maps-are-linear-over-the-prime-field of=grp.linear.aut-of-elementary-abelian check=attacked -->
**Proof A of $\mathrm{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$: additive maps are linear over the prime field.**

*Idea.* Multiplying a vector by an element of $\mathbb{F}_p$ is adding it to itself a whole number of times, and an additive map commutes with that.

Write $V = \mathbb{F}_p^n$ for the group. An automorphism of $V$ is a bijection $\varphi : V \to V$ with $\varphi(x + y) = \varphi(x) + \varphi(y)$ for all $x, y$.

*$\varphi$ is linear.* For a whole number $m \ge 0$, $\varphi(mx) = m\varphi(x)$, where $mx$ means $x$ added to itself $m$ times: for $m = 0$ both sides are $0$, since $\varphi(0) = \varphi(0 + 0) = \varphi(0) + \varphi(0)$ forces $\varphi(0) = 0$; and $\varphi((m+1)x) = \varphi(mx) + \varphi(x) = m\varphi(x) + \varphi(x)$. Every $c \in \mathbb{F}_p$ is the class of some $m \in \lbrace 0, 1, \dots, p - 1 \rbrace$, and $cx = mx$ in $V$, because scalar multiplication on $\mathbb{F}_p^n$ is entrywise multiplication modulo $p$. So $\varphi(cx) = c\varphi(x)$, and $\varphi$ is an $\mathbb{F}_p$-linear bijection.

*The matrix.* A linear map $\varphi$ of $\mathbb{F}_p^n$ is $x \mapsto A_\varphi x$ for exactly one matrix $A_\varphi$, the matrix with columns $\varphi(e_1), \dots, \varphi(e_n)$; it is invertible because $\varphi$ is bijective. Conversely, for $A \in GL_n(\mathbb{F}_p)$ the map $x \mapsto Ax$ is additive (matrix multiplication distributes over addition) and bijective (with inverse $x \mapsto A^{-1}x$), so it is an automorphism.

*The isomorphism.* So $\varphi \mapsto A_\varphi$ is a bijection from $\mathrm{Aut}(V)$ to $GL_n(\mathbb{F}_p)$. The composite $\varphi \circ \psi$ sends $x$ to $A_\varphi (A_\psi x) = (A_\varphi A_\psi) x$, so $A_{\varphi \circ \psi} = A_\varphi A_\psi$: the bijection is an isomorphism ([[grp.homs.automorphism-group]]). The order follows from [[grp.linear.order-of-gl]] with $q = p$. $\blacksquare$

*Uses.* [[grp.homs.automorphism-group]], [[grp.linear.order-of-gl]], and that linear maps of $\mathbb{F}_p^n$ are given by matrices.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple of=grp.linear.aut-of-elementary-abelian check=attacked -->
**Proof B of $\mathrm{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$: an endomorphism is decided by where it sends $e_1, \dots, e_n$.**

*Idea.* List all homomorphisms $V \to V$ by the images of the generators $e_1, \dots, e_n$; every list of images is allowed, because every element of $V$ has order dividing $p$. Then ask which lists give bijections.

Write $V = \mathbb{F}_p^n$. Every $x \in V$ is $m_1 e_1 + \dots + m_n e_n$ with whole numbers $0 \le m_j < p$, the entries of $x$ read as integers. A homomorphism $\varphi : V \to V$ satisfies $\varphi(x) = m_1 \varphi(e_1) + \dots + m_n \varphi(e_n)$, so it is determined by the list $(a_1, \dots, a_n) = (\varphi(e_1), \dots, \varphi(e_n))$. Conversely, given any list $(a_1, \dots, a_n)$ of elements of $V$, let $A$ be the matrix with columns $a_1, \dots, a_n$; the map $x \mapsto Ax$ is a homomorphism sending $e_j$ to $a_j$. So the homomorphisms $V \to V$ correspond exactly to the $n \times n$ matrices over $\mathbb{F}_p$, by $\varphi \mapsto$ (the matrix with columns $\varphi(e_j)$), and $\varphi(x) = Ax$.

A homomorphism from the finite set $V$ to itself is bijective exactly when it is onto, which happens exactly when its image, the set of combinations $m_1 a_1 + \dots + m_n a_n$, is all of $V$. Those combinations are the $\mathbb{F}_p$-span of $a_1, \dots, a_n$. So $\varphi$ is an automorphism exactly when $a_1, \dots, a_n$ span $\mathbb{F}_p^n$, that is, form a basis, that is, when $A$ is invertible. Composition corresponds to multiplication as in Proof A. $\blacksquare$

*Uses.* [[grp.homs.automorphism-group]], and that $n$ spanning vectors of an $n$-dimensional space form a basis.
*Packaging.* Direct: a parametrisation by images of generators, then a test.

**Comparing the two proofs.** Proof A starts from an arbitrary automorphism and shows that it respects scalars; Proof B starts from the generators and builds every homomorphism. Proof A is the reason behind [[grp.pgroups.elementary-abelian]]: in an elementary abelian group, "subgroup" and "subspace", "homomorphism" and "linear map" mean the same. It also shows where it matters that the scalars are $\mathbb{F}_p$, the integers modulo $p$, and not a larger field: every scalar is the class of a whole number, and that is what fails for $\mathbb{F}_q$ with $q = p^k$ and $k > 1$. In that case the additive group of $\mathbb{F}_q$ is $C_p^k$, whose automorphism group is $GL_k(\mathbb{F}_p)$, much larger than the group $GL_1(\mathbb{F}_q) = \mathbb{F}_q^\ast$ of $\mathbb{F}_q$-linear bijections. For instance $x \mapsto x^2$ on $\mathbb{F}_4$ is additive, since $(x + y)^2 = x^2 + 2xy + y^2 = x^2 + y^2$ there; it is injective, because only $0$ squares to $0$ and the map is additive, so it is bijective on the finite set $\mathbb{F}_4$. It is not multiplication by a constant: it fixes $1$ but sends $w$ to $w^2 = w + 1 \ne w$. Proof B generalises in another direction, though not all of it carries over unchanged. With $m$ in place of $p$, its first paragraph shows that the homomorphisms $(\mathbb{Z}/m)^n \to (\mathbb{Z}/m)^n$ are the maps $x \mapsto Ax$ for the $n \times n$ matrices $A$ over $\mathbb{Z}/m$, and the last sentence of its second paragraph, that composition matches multiplication, also carries over. The rest of the second paragraph used that $n$ spanning vectors form a basis, which is linear algebra over a field, and is replaced by this step: if $x \mapsto Ax$ is bijective, its inverse map is again a homomorphism, so it is $x \mapsto Bx$ for some matrix $B$, and $AB = BA = I$ because both composites are the identity map; conversely, if $AB = BA = I$ then $x \mapsto Bx$ is an inverse map. So $\mathrm{Aut}((\mathbb{Z}/m)^n)$ is the group $GL_n(\mathbb{Z}/m)$ of matrices over $\mathbb{Z}/m$ with an inverse over $\mathbb{Z}/m$ (Exercise 13 finds some of their orders), and for $n = 1$ it is [[grp.homs.aut-of-cyclic]].

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-gl2-f2-is-s3 check=attacked,script -->
**Example ($GL_2(\mathbb{F}_2)$ is $S_3$).** Let $X = \lbrace v_1, v_2, v_3 \rbrace$ be the set of non-zero vectors of $\mathbb{F}_2^2$, numbered as in the pair. $GL_2(\mathbb{F}_2)$ acts on $X$ by $g \cdot v = gv$, so the rule $\rho(g) = (v_i \mapsto g v_i)$ is a homomorphism $\rho : GL_2(\mathbb{F}_2) \to S_3$ ([[grp.actions.action]]), reading a permutation of $v_1, v_2, v_3$ as a permutation of $1, 2, 3$.

*$\rho$ is injective.* If $\rho(g)$ is the identity then $g e_1 = e_1$ and $g e_2 = e_2$, so $g = I$, since the columns of $g$ are $g e_1$ and $g e_2$.

*$\rho$ is onto.* $|GL_2(\mathbb{F}_2)| = (4 - 1)(4 - 2) = 6 = |S_3|$ by [[grp.linear.order-of-gl]], and an injective map between finite sets of the same size is onto.

So $\rho$ is an isomorphism $GL_2(\mathbb{F}_2) \cong S_3$ ([[grp.zoo.s3]]), and the table of the pair lists it: $u \mapsto (2\,3)$, $l \mapsto (1\,3)$, $s \mapsto (1\,2)$, $r \mapsto (1\,2\,3)$, $r' \mapsto (1\,3\,2)$. As a check on the homomorphism property, [[grp.linear.eg-gl2-f2]] found $ul = r$, and indeed $(2\,3)(1\,3) = (1\,2\,3)$: right to left, $1 \mapsto 3 \mapsto 2$, $2 \mapsto 2 \mapsto 3$, $3 \mapsto 1 \mapsto 1$. The three matrices of order $2$ go to the three transpositions and the two of order $3$ to the two $3$-cycles. Since every element of $GL_2(\mathbb{F}_2)$ has determinant $1$, the same map identifies $SL_2(\mathbb{F}_2)$ with $S_3$.

<!-- unit: kind=example id=grp.linear.eg-small-orders check=attacked,script -->
**Example (the orders of some small linear groups).** From [[grp.linear.order-of-gl]] and [[grp.linear.order-of-sl]]:

| Group | Order of $GL_n(\mathbb{F}_q)$ | Factorised | Power of $p$ | Order of $SL_n(\mathbb{F}_q)$ |
|---|---|---|---|---|
| $n = 2$, $q = 2$ | $3 \cdot 2 = 6$ | $2 \cdot 3$ | $2$ | $6$ |
| $n = 2$, $q = 3$ | $8 \cdot 6 = 48$ | $2^4 \cdot 3$ | $3$ | $24$ |
| $n = 2$, $q = 4$ | $15 \cdot 12 = 180$ | $2^2 \cdot 3^2 \cdot 5$ | $4 = 2^2$ | $60$ |
| $n = 2$, $q = 5$ | $24 \cdot 20 = 480$ | $2^5 \cdot 3 \cdot 5$ | $5$ | $120$ |
| $n = 3$, $q = 2$ | $7 \cdot 6 \cdot 4 = 168$ | $2^3 \cdot 3 \cdot 7$ | $8 = 2^3$ | $168$ |
| $n = 3$, $q = 3$ | $26 \cdot 24 \cdot 18 = 11232$ | $2^5 \cdot 3^3 \cdot 13$ | $27 = 3^3$ | $5616$ |
| $n = 4$, $q = 2$ | $15 \cdot 14 \cdot 12 \cdot 8 = 20160$ | $2^6 \cdot 3^2 \cdot 5 \cdot 7$ | $64 = 2^6$ | $20160$ |

In each row the power of $p$ is $q^{n(n-1)/2}$. Over $\mathbb{F}_2$ the groups $GL_n$ and $SL_n$ coincide, because $\mathbb{F}_2^\ast$ has one element. The order $168$ of $GL_3(\mathbb{F}_2)$ is also the order of $PSL_2(\mathbb{F}_7)$, a coincidence that [[grp.linear.psl2-f7-is-gl3-f2]] explains; $20160$ is also the order of the alternating group $A_8$. Equal orders alone prove nothing about isomorphism: $GL_2(\mathbb{F}_3)$ and $S_4 \times C_2$ both have order $48$, but the first has $13$ elements of order $2$ (Exercise 17) and the second $19$ (pairs $(a, b)$ with $a^2 = e$, $b^2 = e$, not both the identity: $10 \cdot 2 - 1$), so they are not isomorphic ([[grp.linear.false-gl2-f3-is-s4-times-c2]]).

<!-- unit: kind=example id=grp.linear.eg-subspace-counts check=attacked,script -->
**Example (counting lines and planes).** From [[grp.linear.counting-subspaces]]:

- $\mathbb{F}_2^3$ has $\binom{3}{1}_2 = \frac{8 - 1}{2 - 1} = 7$ lines and $\binom{3}{2}_2 = \frac{(8 - 1)(4 - 1)}{(2 - 1)(4 - 1)} = 7$ planes. These are the seven points and seven lines of the Fano plane ([[grp.linear.fano-plane]]).
- $\mathbb{F}_3^3$ has $\frac{27 - 1}{3 - 1} = 13$ lines and $\frac{(27 - 1)(9 - 1)}{(3 - 1)(9 - 1)} = 13$ planes.
- $\mathbb{F}_2^4$ has $15$ lines, $\frac{(16 - 1)(8 - 1)}{(2 - 1)(4 - 1)} = 35$ planes and $15$ three-dimensional subspaces.

The equal numbers of lines and planes in a three-dimensional space are the case $n = 3$, $k = 1$ of the symmetry $\binom{n}{k}_q = \binom{n}{n-k}_q$ (Exercise 8). Over $\mathbb{F}_2$ a line $\langle v \rangle$ is just $\lbrace 0, v \rbrace$, so the lines of $\mathbb{F}_2^n$ correspond to its $2^n - 1$ non-zero vectors; over $\mathbb{F}_3$ each line holds two non-zero vectors, $v$ and $2v$, and $26 / 2 = 13$.

<!-- unit: kind=example id=grp.linear.eg-aut-of-small-elementary-abelian check=attacked,script -->
**Example (automorphisms of $C_2 \times C_2$ and of $C_3 \times C_3$).** By [[grp.linear.aut-of-elementary-abelian]], $\mathrm{Aut}(C_2 \times C_2) \cong GL_2(\mathbb{F}_2) \cong S_3$, using [[grp.linear.eg-gl2-f2-is-s3]]. This can be seen without matrices. Write the group as $\lbrace 0, a, b, c \rbrace$ with $a + b = c$, $a + c = b$, $b + c = a$ and $x + x = 0$ for each $x$. An automorphism fixes $0$ and permutes $a, b, c$. Conversely every permutation $\sigma$ of $a, b, c$, extended by $\sigma(0) = 0$, is an automorphism: the sum of two distinct non-zero elements is the third, a description that every permutation of the three respects, and $x + x = 0$ and $x + 0 = x$ are respected as well. So the automorphisms are exactly the six permutations of $a, b, c$.

For $C_3 \times C_3$ there are $|GL_2(\mathbb{F}_3)| = 48$ automorphisms, though the group has only $8$ non-identity elements and $8! = 40320$ permutations of them. An automorphism is decided by the images of two generators: any ordered pair of elements that generate the group, and there are $8 \times 6 = 48$ such pairs, as in Case 2 of the pair. Likewise $|\mathrm{Aut}(C_2^3)| = 168$ and $|\mathrm{Aut}(C_5^2)| = 480$.

<!-- unit: kind=false-statement id=grp.linear.false-gl-is-sl-times-scalars check=attacked,script -->
**False: "$GL_n(F)$ is the direct product of $SL_n(F)$ and the group $Z = \lbrace cI : c \in F^\ast \rbrace$ of non-zero scalar matrices."**

*Why it is tempting.* Both subgroups are normal, $GL_n(F)/SL_n(F) \cong F^\ast \cong Z$, and every invertible matrix looks like "a matrix of determinant $1$ times a scale factor".

*Witness.* $F = \mathbb{F}_3$, $n = 2$. The scalar matrix $2I = -I$ has determinant $4 = 1$, so it lies in $SL_2(\mathbb{F}_3) \cap Z$, and the intersection is not trivial. This is Exercise 7 of the previous lesson ([[x.grp.linear.gl-and-sl.07]]), which also shows that the product $SL_2(\mathbb{F}_3)\,Z$ misses $\mathrm{diag}(2, 1)$; counting gives the same: $|SL_2(\mathbb{F}_3)\,Z| = 24 \cdot 2 / 2 = 24$ by the product formula ([[grp.cosets.product-formula]]), so the product is $SL_2(\mathbb{F}_3)$ itself.

*When it holds, over a finite field.* The statement holds for $GL_n(\mathbb{F}_q)$ exactly when $\gcd(n, q - 1) = 1$. The scalar $cI$ has determinant $c^n$, so $SL_n(\mathbb{F}_q) \cap Z$ consists of the $cI$ with $c^n = 1$. The group $\mathbb{F}_q^\ast$ is cyclic of order $q - 1$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]); if $\zeta$ generates it, $(\zeta^j)^n = 1$ exactly when $q - 1$ divides $jn$, that is, when $(q-1)/r$ divides $j$, where $r = \gcd(n, q - 1)$; so exactly $r$ of the elements $\zeta^0, \dots, \zeta^{q-2}$ qualify, and $|SL_n \cap Z| = r$. By the product formula $|SL_n(\mathbb{F}_q)\,Z| = |SL_n(\mathbb{F}_q)| (q - 1)/r = |GL_n(\mathbb{F}_q)|/r$. Both subgroups are normal, so by the criterion for an internal direct product ([[grp.products.internal-direct-product]]) the statement holds exactly when $r = 1$. For example $GL_2(\mathbb{F}_4) = SL_2(\mathbb{F}_4) \times Z$, while $GL_2(\mathbb{F}_q)$ for odd $q$ and $GL_3(\mathbb{F}_4)$, $GL_3(\mathbb{F}_7)$ are not.

*Where the argument fails.* "A matrix of determinant $1$ times a scale factor" needs an $n$-th root: to write $A = S \cdot cI$ with $\det S = 1$ one needs $c^n = \det A$, and $c \mapsto c^n$ need not be onto $F^\ast$ (nor one-to-one). The complement that always works is $\lbrace \mathrm{diag}(d, 1, \dots, 1) \rbrace$ ([[grp.linear.sl-normal-in-gl]]), which uses the first coordinate in place of an $n$-th root; it is not normal when $n \ge 2$ and $|F| > 2$. (For $n = 1$ it is all of $GL_1(F)$, and over $\mathbb{F}_2$ it is trivial, so in those two cases it is normal, and $GL_n(F)$ is then the direct product of $SL_n(F)$ and it.) To see that it is not normal otherwise, take $d \ne 0, 1$ and conjugate $\mathrm{diag}(d, 1, \dots, 1)$ by the matrix $s$ that swaps $e_1$ and $e_2$: the result $\mathrm{diag}(1, d, 1, \dots, 1)$ is not of the form $\mathrm{diag}(d', 1, \dots, 1)$.

<!-- unit: kind=false-statement id=grp.linear.false-gl-isomorphic-to-sl-times-units check=attacked,script -->
**False: "$GL_n(\mathbb{F}_q)$ is isomorphic to $SL_n(\mathbb{F}_q) \times C_{q-1}$."**

*Why it is tempting.* It is weaker than the previous statement: it asks only for an abstract isomorphism, with no particular subgroups. The orders agree, and $GL_n(\mathbb{F}_q)$ has a normal subgroup $SL_n(\mathbb{F}_q)$ with quotient $C_{q-1}$ and a complement $\lbrace \mathrm{diag}(d, 1, \dots, 1) \rbrace \cong C_{q-1}$.

*Witness.* $GL_2(\mathbb{F}_3)$, of order $48$, and $SL_2(\mathbb{F}_3) \times C_2$. Their centres differ. A matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ in the centre of $GL_2(\mathbb{F}_3)$ commutes with $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, which gives

$$\begin{pmatrix} a & a + b \\ c & c + d \end{pmatrix} = \begin{pmatrix} a + c & b + d \\ c & d \end{pmatrix},$$

so $c = 0$ and $a = d$; commuting with $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ gives $b = 0$ in the same way. So the centre consists of the scalar matrices $I$ and $2I$ and has order $2$ (the general fact is [[grp.linear.centre-of-gl]]). The centre of a direct product $H \times K$ is $Z(H) \times Z(K)$, since $(h, k)$ commutes with every $(h', k')$ exactly when $h$ commutes with every $h'$ and $k$ with every $k'$. Here $-I = 2I$ lies in $SL_2(\mathbb{F}_3)$ and is central there, and $C_2$ is abelian, so the centre of $SL_2(\mathbb{F}_3) \times C_2$ has at least $2 \times 2 = 4$ elements. An isomorphism carries the centre onto the centre, so the groups are not isomorphic.

*Where the argument fails.* A normal subgroup with a complement gives a semidirect product ([[grp.products.internal-semidirect-product]]), and it is a direct product only if the complement is also normal, or some other complement is. Here conjugation by $\mathrm{diag}(2, 1)$ moves some elements of $SL_2(\mathbb{F}_3)$, and the invariant shows that no choice of complement can repair it.

<!-- unit: kind=false-statement id=grp.linear.false-transitive-on-pairs-of-vectors check=attacked,script -->
**False: "$GL_n(F)$ acts transitively on ordered pairs of distinct non-zero vectors."**

*Why it is tempting.* It acts transitively on non-zero vectors, and its action on ordered bases is as transitive as an action can be.

*Witness.* $F = \mathbb{F}_3$, $n = 2$: no $g$ carries $(e_1, 2e_1)$ to $(e_1, e_2)$, because $g(2e_1) = 2\,g e_1$, so the image of the pair $(e_1, 2e_1)$ is always a pair $(w, 2w)$, and $e_2 \ne 2e_1$. The pairs fall into two orbits: the dependent pairs $(v, 2v)$ and the independent pairs.

*Over $\mathbb{F}_2$ the statement is true.* Two distinct non-zero vectors $v, w$ of $\mathbb{F}_2^n$ are independent: a relation $av + bw = 0$ with $a, b$ not both $0$ is $v = 0$, $w = 0$ or $v + w = 0$, that is $v = w$. So by statement 2 of [[grp.linear.regular-action-on-bases]], $GL_n(\mathbb{F}_2)$ is transitive on such pairs (when $n \ge 2$). It fails for triples when $n \ge 3$: $(e_1, e_2, e_1 + e_2)$ is dependent and $(e_1, e_2, e_3)$ is not. For $n = 2$ it holds even for triples: the only triples of distinct non-zero vectors are the six orderings of $v_1, v_2, v_3$, and $GL_2(\mathbb{F}_2)$ realises all six permutations of them ([[grp.linear.eg-gl2-f2-is-s3]]).

*Where the argument fails.* A linear map preserves every linear relation, so an orbit on $k$-tuples never mixes tuples satisfying different relations. Transitivity holds on independent tuples, and "distinct and non-zero" means independent only for pairs over $\mathbb{F}_2$.

<!-- unit: kind=false-statement id=grp.linear.false-subspaces-counted-by-binomials check=attacked,script -->
**False: "the number of $k$-dimensional subspaces of $\mathbb{F}_q^n$ is the binomial coefficient $\binom{n}{k}$."**

*Why it is tempting.* Choosing $k$ of the $n$ standard basis vectors gives $\binom{n}{k}$ subspaces, and the Gaussian binomial coefficient $\binom{n}{k}_q$ becomes $\binom{n}{k}$ when $q$ is replaced by $1$ (Exercise 8).

*Witness.* $\mathbb{F}_2^2$ has three lines, spanned by $e_1$, $e_2$ and $e_1 + e_2$, while $\binom{2}{1} = 2$.

*Where the argument fails.* Only the coordinate subspaces come from subsets of the basis; a subspace in general position, such as $\langle e_1 + e_2 \rangle$, is spanned by no subset of $e_1, \dots, e_n$. The count of subsets is the count of subspaces spanned by standard basis vectors, which is the "$q = 1$" shadow of the true count.

<!-- unit: kind=false-statement id=grp.linear.false-order-of-gl-without-the-power-of-q check=attacked,script -->
**False: "$|GL_n(\mathbb{F}_q)| = (q^n - 1)(q^{n-1} - 1) \cdots (q - 1)$."**

*Why it is tempting.* It looks like the first choice of column, $q^n - 1$, followed by smaller and smaller choices; and it is the second form of the true order with a factor left out.

*Witness.* $n = 2$, $q = 2$: the formula gives $3 \times 1 = 3$, while $GL_2(\mathbb{F}_2)$ has $6$ elements.

*Where the argument fails.* The false formula gives the second column $q^{n-1} - 1$ choices, as if it were a non-zero vector of an $(n-1)$-dimensional space. In fact the second column may be any vector off the line through the first column, which leaves $q^n - q = q(q^{n-1} - 1)$ choices; the factor $q$ that is lost counts the ways to add a multiple of the first column. For $n = 2$ that is $q^2 - q = q(q - 1)$ choices, not $q - 1$. In general the $(i+1)$-th column has $q^n - q^i = q^i(q^{n-i} - 1)$ choices, and the formula drops every factor $q^i$, which together make $q^{n(n-1)/2}$, the order of $U_n(\mathbb{F}_q)$. So the false formula counts the cosets of $U_n(\mathbb{F}_q)$ in $GL_n(\mathbb{F}_q)$, not the elements.

<!-- unit: kind=false-statement id=grp.linear.false-order-formula-over-z-mod-m check=attacked,script -->
**False: "for every whole number $m \ge 2$, the number of invertible $n \times n$ matrices over $\mathbb{Z}/m$ is $\prod_{i=0}^{n-1} (m^n - m^i)$"** (the hypothesis that the coefficients form a field, dropped).

*Why it is tempting.* The formula mentions only the number of elements of the coefficient ring, and $\mathbb{Z}/m$ has $m$ elements.

*Witness.* $m = 4$, $n = 1$. A $1 \times 1$ matrix $(a)$ over $\mathbb{Z}/4$ is invertible when $ab = 1$ for some $b$, which happens for $a = 1$ and $a = 3$ only; so there are $2$ invertible matrices, while the formula gives $4 - 1 = 3$. For $n = 2$ there are $96$ invertible matrices over $\mathbb{Z}/4$ (Exercise 13), against $(16 - 1)(16 - 4) = 180$.

*Where the argument fails.* In [[grp.linear.count-independent-tuples.proof-avoid-the-span]], at the first step: over a field every non-zero vector can start a basis, but over $\mathbb{Z}/4$ the non-zero element $2$ is not invertible, and the vector $2e_1$ of $(\mathbb{Z}/4)^2$ is not a column of any invertible matrix: a matrix with first column $2e_1$ and second column $(b, d)$ has determinant $2d$, which is even, while a matrix $A$ with an inverse $B$ has $\det A \det B = 1$, so its determinant is $1$ or $3$. "Non-zero" and "can be extended to a basis" part company as soon as the ring has a non-zero element that is not a unit.

## Exercises

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find the orders of $GL_2(\mathbb{F}_7)$, $GL_3(\mathbb{F}_4)$ and $GL_4(\mathbb{F}_3)$, and of the corresponding special linear groups, as products of primes. In each case give the largest power of the characteristic dividing the order of $GL$.

<details>
<summary>Solution</summary>

**Answer.**

- $|GL_2(\mathbb{F}_7)| = 48 \cdot 42 = 2016 = 2^5 \cdot 3^2 \cdot 7$ and $|SL_2(\mathbb{F}_7)| = 336 = 2^4 \cdot 3 \cdot 7$; power of $7$: $7$.
- $|GL_3(\mathbb{F}_4)| = 63 \cdot 60 \cdot 48 = 181440 = 2^6 \cdot 3^4 \cdot 5 \cdot 7$ and $|SL_3(\mathbb{F}_4)| = 60480 = 2^6 \cdot 3^3 \cdot 5 \cdot 7$; power of $2$: $2^6$.
- $|GL_4(\mathbb{F}_3)| = 80 \cdot 78 \cdot 72 \cdot 54 = 24261120 = 2^9 \cdot 3^6 \cdot 5 \cdot 13$ and $|SL_4(\mathbb{F}_3)| = 12130560 = 2^8 \cdot 3^6 \cdot 5 \cdot 13$; power of $3$: $3^6$.

By [[grp.linear.order-of-gl]] the factors are $q^n - q^i$ for $i = 0, \dots, n-1$. For $GL_2(\mathbb{F}_7)$: $49 - 1 = 48 = 2^4 \cdot 3$ and $49 - 7 = 42 = 2 \cdot 3 \cdot 7$. For $GL_3(\mathbb{F}_4)$: $64 - 1 = 63 = 3^2 \cdot 7$, $64 - 4 = 60 = 2^2 \cdot 3 \cdot 5$, $64 - 16 = 48 = 2^4 \cdot 3$. For $GL_4(\mathbb{F}_3)$: $81 - 1 = 80 = 2^4 \cdot 5$, $81 - 3 = 78 = 2 \cdot 3 \cdot 13$, $81 - 9 = 72 = 2^3 \cdot 3^2$, $81 - 27 = 54 = 2 \cdot 3^3$. Multiplying the prime powers gives the factorisations. By [[grp.linear.order-of-sl]], divide by $q - 1$, which is $6 = 2 \cdot 3$, $3$ and $2$ respectively.

The power of the characteristic is $q^{n(n-1)/2}$: $7^1$, $4^3 = 2^6$ and $3^6$, which agrees with the factorisations. For $\mathbb{F}_4$ the characteristic is $2$, not $4$.

**Techniques.** None from the registry. The formulas of the two theorems are evaluated and factorised.

**Where else.** The power of $p$ is the order of a Sylow $p$-subgroup, found in Exercise 16 and in [[grp.sylow.sylow-of-gl]]. The table in [[grp.linear.eg-small-orders]] has the smaller cases.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $G = GL_3(\mathbb{F}_3)$, find the block shape and the order of the stabiliser of (a) the vector $e_1$, (b) the line $\langle e_1 \rangle$, (c) the plane $\langle e_1, e_2 \rangle$. In each case check the answer against the number of vectors, lines or planes.

<details>
<summary>Solution</summary>

**Answer.** (a) $\begin{pmatrix} 1 & \ast \\ 0 & A \end{pmatrix}$ with $A \in GL_2(\mathbb{F}_3)$; order $432$. (b) $\begin{pmatrix} c & \ast \\ 0 & A \end{pmatrix}$ with $c \in \mathbb{F}_3^\ast$, $A \in GL_2(\mathbb{F}_3)$; order $864$. (c) $\begin{pmatrix} A & \ast \\ 0 & c \end{pmatrix}$ with $A \in GL_2(\mathbb{F}_3)$, $c \in \mathbb{F}_3^\ast$; order $864$. Here $\ast$ is an arbitrary row of length $2$ in (a) and (b) and an arbitrary column of length $2$ in (c), and $0$ is a block of zeros.

(a) $g e_1 = e_1$ says the first column of $g$ is $e_1$. The rest of the first row is free ($3^2 = 9$ choices) and the lower right $2 \times 2$ block $A$ must be invertible, since $\det g = \det A$ by expansion along the first column. So the order is $9 \cdot 48 = 432$, using $|GL_2(\mathbb{F}_3)| = 48$. Check: $11232 / 432 = 26 = 27 - 1$, the number of non-zero vectors, which form one orbit.

(b) $g \langle e_1 \rangle = \langle e_1 \rangle$ says $g e_1 = c e_1$ with $c \ne 0$: the first column is $c e_1$. Now $\det g = c \det A$, so the order is $2 \cdot 9 \cdot 48 = 864$. Check: $11232 / 864 = 13$, the number of lines.

(c) $g$ fixes $\langle e_1, e_2 \rangle$ exactly when its first two columns have third entry $0$, as in [[grp.linear.counting-subspaces.proof-orbit-stabiliser-with-a-block-triangular-stabiliser]]. The determinant is $c \det A$, the last column's top two entries are free, so the order is $48 \cdot 9 \cdot 2 = 864$. Check: $11232/864 = 13$ planes.

In each case the action is transitive by [[grp.linear.regular-action-on-bases]], so [[grp.actions.orbit-stabiliser]] predicts the order from the count, and the two agree.

**Techniques.** [[tech.count-by-successive-choices]], [[tech.compute-order-by-orbit-and-stabiliser]] (in the checks, run backwards: the order of the group divided by the order of a stabiliser is the size of the orbit).

**Where else.** The stabiliser of the line $\langle e_1 \rangle$ in $GL_2$ is $B_2$, the case $n = 2$ of (b) (the stabilisers of the other lines are its conjugates), and it reappears as the point stabiliser of the projective line in [[grp.linear.stabilisers-on-the-line]]. Stabilisers of subspaces are the parabolic subgroups of [[grp.linear.parabolic-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** True or false? Give a reason or a witness for each.

(a) $SL_n(\mathbb{F}_2) = GL_n(\mathbb{F}_2)$ for every $n \ge 1$.
(b) If $F$ is a field and $SL_n(F)$ has index $2$ in $GL_n(F)$, then $F$ has exactly three elements.
(c) $GL_2(\mathbb{F}_4)$ is the internal direct product of $SL_2(\mathbb{F}_4)$ and its subgroup of scalar matrices.
(d) $GL_3(\mathbb{F}_4)$ is the internal direct product of $SL_3(\mathbb{F}_4)$ and its subgroup of scalar matrices.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) True. (d) False.

(a) The determinant of an invertible matrix is a non-zero element of $\mathbb{F}_2$, and the only one is $1$.

(b) By [[grp.linear.sl-normal-in-gl]] the index is $|F^\ast|$, so $|F^\ast| = 2$ and $|F| = 3$.

(c) Let $Z$ be the scalar matrices, $Z \cong \mathbb{F}_4^\ast$, of order $3$. A scalar $cI$ lies in $SL_2$ when $c^2 = 1$; then $c$ has order dividing both $2$ and $3$, so $c = 1$, and $SL_2(\mathbb{F}_4) \cap Z$ is trivial. Both subgroups are normal ($Z$ because scalars commute with everything). By the product formula $|SL_2(\mathbb{F}_4)\,Z| = 60 \cdot 3 / 1 = 180 = |GL_2(\mathbb{F}_4)|$, so the product is the whole group, and it is an internal direct product. This is the case $\gcd(2, 3) = 1$ of [[grp.linear.false-gl-is-sl-times-scalars]].

(d) In $\mathbb{F}_4$ the element $w$ has $w^3 = w \cdot w^2 = w(w + 1) = w^2 + w = 1$, using $w^2 = w + 1$ and $1 + 1 = 0$. So $\det(wI) = w^3 = 1$, and $wI \ne I$ lies in $SL_3(\mathbb{F}_4) \cap Z$. The intersection is not trivial.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** The same test, both normal, trivial intersection, product the whole group, settles [[x.grp.linear.gl-and-sl.07]]. The intersection $SL_n \cap Z$ is the centre of $SL_n$, the subject of [[grp.linear.centre-of-gl]], and it is what is divided out to form $PSL_n$ ([[grp.linear.projective-groups]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step in this proof.

*Claim.* $|SL_2(\mathbb{F}_q)| = q(q^2 - 1)$.

*Proof.* A matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ in $SL_2(\mathbb{F}_q)$ has first column $(a, c) \ne (0, 0)$, since its determinant is not zero; there are $q^2 - 1$ such columns. Fix one. The second column $(b, d)$ must satisfy $ad - bc = 1$. [**Missing step.**] So each of the $q^2 - 1$ first columns has exactly $q$ second columns, and $|SL_2(\mathbb{F}_q)| = q(q^2 - 1)$. $\blacksquare$

<details>
<summary>Solution</summary>

**Missing step.** *The equation $ad - bc = 1$, with $a$ and $c$ fixed and not both zero, has exactly $q$ solutions $(b, d)$.* If $a \ne 0$, then for each of the $q$ values of $b$ there is exactly one $d$, namely $d = (1 + bc)/a$. If $a = 0$, then $c \ne 0$ and the equation reads $-bc = 1$, so $b = -1/c$ is forced and $d$ is any of the $q$ elements. Either way there are $q$ solutions.

The same fact in the language of linear algebra: $(b, d) \mapsto ad - bc$ is a non-zero linear map from $\mathbb{F}_q^2$ to $\mathbb{F}_q$, and the set where it equals $1$ is a translate of its kernel, a line with $q$ points. That is the case $n = 2$ of [[grp.linear.order-of-sl.proof-last-column-on-an-affine-hyperplane]].

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** Proof A of [[grp.linear.order-of-gl]] makes the same column-by-column count; [[grp.linear.count-independent-tuples]] counts each column in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims that $|GL_2(\mathbb{F}_q)| = (q^2 - 1)^2$. Exactly one step is wrong. Which, and why?

(1) A $2 \times 2$ matrix over $\mathbb{F}_q$ is invertible exactly when its determinant is not zero.
(2) A $2 \times 2$ matrix has determinant zero exactly when one of its rows is zero.
(3) There are $q^2$ matrices whose first row is zero and $q^2$ whose second row is zero, and only the zero matrix has both; so $2q^2 - 1$ matrices have a zero row.
(4) Hence $|GL_2(\mathbb{F}_q)| = q^4 - (2q^2 - 1) = (q^2 - 1)^2$.

<details>
<summary>Solution</summary>

**Answer.** Step (2). A matrix has determinant zero exactly when its rows are linearly dependent, and two rows can be dependent without either being zero.

*Witness.* $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ has determinant $0$ and no zero row. For $q = 2$ the argument gives $(4 - 1)^2 = 9$, but $GL_2(\mathbb{F}_2)$ has $6$ elements.

*The correct count of singular matrices.* The rows $(x, y)$ are dependent when one is zero or each is a multiple of the other. By [[grp.linear.order-of-gl]] there are $q^4 - (q^2 - 1)(q^2 - q) = q^3 + q^2 - q$ singular matrices; for $q = 2$ that is $10$, while step (3) counted only $7$. The argument missed $(q^2 - 1)(q - 1)$ singular matrices, those whose two rows are non-zero multiples of one non-zero row: $q^2 - 1$ choices for the first row and $q - 1$ for the non-zero factor. Steps (1) and (3) are correct, and (4) is a correct deduction from (1), (2) and (3); its conclusion is false only because (2) is.

**Techniques.** None from the registry. A single witness refutes step (2).

**Where else.** The rank of a matrix, and so the count of singular matrices, is treated in Exercise 6. "Non-zero" against "invertible" is also the trap in [[grp.linear.false-all-matrices-form-a-group]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** (a) For each $r = 0, 1, 2$, how many $2 \times 2$ matrices over $\mathbb{F}_q$ have rank $r$?
(b) For each $r = 0, 1, 2, 3$, how many $3 \times 3$ matrices over $\mathbb{F}_2$ have rank $r$?

<details>
<summary>Solution</summary>

**Answer.** (a) $1$, $(q + 1)(q^2 - 1)$ and $(q^2 - 1)(q^2 - q)$. (b) $1$, $49$, $294$ and $168$.

*A general count.* Let $0 \le r \le n$. Sort the $n \times n$ matrices of rank $r$ by their column space $W$, a subspace of dimension $r$; there are $\binom{n}{r}_q$ choices of $W$ ([[grp.linear.counting-subspaces]]). Fix $W$ and an ordered basis $w_1, \dots, w_r$ of it. A matrix $M$ with column space inside $W$ has each column a combination of $w_1, \dots, w_r$, so $M = [w_1 \cdots w_r]\, C$ for exactly one $r \times n$ matrix $C$ (the coefficients), and the column space of $M$ is all of $W$ exactly when the linear map $C : \mathbb{F}_q^n \to \mathbb{F}_q^r$ is onto, that is, when $C$ has rank $r$. An $r \times n$ matrix has rank $r$ exactly when its $r$ rows are linearly independent (row rank equals column rank), and by [[grp.linear.count-independent-tuples]] there are $N_q(n, r) = \prod_{i=0}^{r-1} (q^n - q^i)$ such lists of rows. So

$$\#\lbrace M : \mathrm{rank}\, M = r \rbrace = \binom{n}{r}_q \prod_{i=0}^{r-1} (q^n - q^i) .$$

(a) $n = 2$: rank $0$ is only the zero matrix; rank $1$ gives $(q + 1)(q^2 - 1)$, since there are $q + 1$ lines; rank $2$ gives $(q^2 - 1)(q^2 - q) = |GL_2(\mathbb{F}_q)|$. Check: $1 + (q^2 - 1)(q + 1) + (q^2 - 1)(q^2 - q) = 1 + (q^2 - 1)(q^2 + 1) = q^4$. So $q^3 + q^2 - q$ matrices are singular.

(b) $n = 3$, $q = 2$: rank $1$: $7 \cdot 7 = 49$; rank $2$: $7 \cdot (8 - 1)(8 - 2) = 294$; rank $3$: $168$. Check: $1 + 49 + 294 + 168 = 512 = 2^9$. So $344$ of the $512$ matrices are singular.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** The case $r = n$ is [[grp.linear.order-of-gl]]. Exercise 5 is the wrong way to count the singular $2 \times 2$ matrices. The matrices of rank $r$ form a single orbit of $GL_n \times GL_n$ acting by $(g, h) \cdot M = g M h^{-1}$, which is the method of [[grp.actions.orbit-stabiliser]] applied to rank.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.07 form=compute marking=rule level=2 check=attacked -->
**Exercise 7.** (a) How many two-dimensional subspaces does $\mathbb{F}_q^4$ have? Give the answer as a product of two quadratic polynomials in $q$.
(b) A *complete flag* in $\mathbb{F}_q^3$ is a pair $(L, P)$ of a line $L$ and a plane $P$ with $L \subset P$. How many are there?
(c) A complete flag in $\mathbb{F}_q^n$ is a chain $W_1 \subset W_2 \subset \cdots \subset W_{n-1}$ of subspaces with $\dim W_k = k$. How many are there?

<details>
<summary>Solution</summary>

**Answer.** (a) $(q^2 + 1)(q^2 + q + 1)$. (b) $(q^2 + q + 1)(q + 1)$. (c) $\prod_{i=1}^n \dfrac{q^i - 1}{q - 1} = (1)(1 + q)(1 + q + q^2) \cdots (1 + q + \dots + q^{n-1})$.

(a) By [[grp.linear.counting-subspaces]], $\binom{4}{2}_q = \dfrac{(q^4 - 1)(q^3 - 1)}{(q - 1)(q^2 - 1)} = (q^2 + 1)(q^2 + q + 1)$, since $q^4 - 1 = (q^2 - 1)(q^2 + 1)$ and $q^3 - 1 = (q - 1)(q^2 + q + 1)$. For $q = 2$ this is $35$, as in [[grp.linear.eg-subspace-counts]].

(b) Choose $L$ first: $q^2 + q + 1$ lines. The planes containing $L$ correspond to the lines of the two-dimensional quotient $\mathbb{F}_q^3 / L$, by sending $P$ to $P/L$ (a subspace containing $L$ is determined by its image in the quotient, and has dimension one more); there are $q + 1$ of them. So there are $(q^2 + q + 1)(q + 1)$ flags; $21$ for $q = 2$.

(c) $GL_n(\mathbb{F}_q)$ acts on complete flags by $g \cdot (W_k) = (gW_k)$. It is transitive: given a flag, choose a basis $w_1, \dots, w_n$ with $W_k = \langle w_1, \dots, w_k \rangle$ for each $k$ (extend a basis of $W_1$ to one of $W_2$, and so on); the matrix with columns $w_1, \dots, w_n$ carries the standard flag $V_k = \langle e_1, \dots, e_k \rangle$ to the given one. The stabiliser of the standard flag is $B_n(\mathbb{F}_q)$ ([[x.grp.linear.gl-and-sl.08]]), whose elements have $n$ non-zero diagonal entries and $n(n-1)/2$ free entries above the diagonal, so $|B_n(\mathbb{F}_q)| = (q - 1)^n q^{n(n-1)/2}$. By [[grp.actions.orbit-stabiliser]] and the second form of [[grp.linear.order-of-gl]], the number of flags is

$$\frac{q^{n(n-1)/2} \prod_{i=1}^n (q^i - 1)}{(q - 1)^n q^{n(n-1)/2}} = \prod_{i=1}^n \frac{q^i - 1}{q - 1} .$$

For $n = 3$ this is $(q + 1)(q^2 + q + 1)$, agreeing with (b).

**Techniques.** [[tech.stabilise-a-flag]], [[tech.compute-order-by-orbit-and-stabiliser]] (here run backwards, to find the size of an orbit from the orders of the group and of a stabiliser).

**Where else.** The number of complete flags is the index of the Borel subgroup ([[grp.linear.borel-subgroup]], [[grp.linear.flag-action]]), and at $q = 1$ the product becomes $n!$, the order of the group $W$ of permutation matrices in [[grp.linear.bruhat]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.08 form=prove marking=judged level=2 check=attacked -->
**Exercise 8.** (a) Prove that $\binom{n}{k}_q = \binom{n}{n-k}_q$ for $0 \le k \le n$, once from the formulas and once by a bijection between the $k$-dimensional and the $(n-k)$-dimensional subspaces of $\mathbb{F}_q^n$.
(b) Write each factor of $\prod_{i=0}^{k-1} \frac{q^{n-i} - 1}{q^{i+1} - 1}$ in terms of the polynomials $[m]_q = 1 + q + \dots + q^{m-1}$, and find the value of the resulting expression at $q = 1$.

<details>
<summary>Solution</summary>

(a) *From the formulas.* By [[grp.linear.counting-subspaces]],

$$\binom{n}{k}_q = \frac{|GL_n(\mathbb{F}_q)|}{|GL_k(\mathbb{F}_q)|\, |GL_{n-k}(\mathbb{F}_q)|\, q^{k(n-k)}} ,$$

and the right side is unchanged when $k$ and $n - k$ are exchanged, since $k(n-k) = (n-k)k$.

*By a bijection.* For a subspace $W$ of $\mathbb{F}_q^n$ let $W^\perp = \lbrace v : v^T w = 0 \text{ for all } w \in W \rbrace$, where $v^T w = v_1 w_1 + \dots + v_n w_n$. If $w_1, \dots, w_k$ is a basis of $W$, then $W^\perp$ is the kernel of the $k \times n$ matrix $M$ with rows $w_1^T, \dots, w_k^T$. That matrix has rank $k$ (its rows are independent), so its kernel has dimension $n - k$ (rank and nullity add up to $n$). So $W \mapsto W^\perp$ sends $k$-dimensional subspaces to $(n-k)$-dimensional ones. Every $w \in W$ satisfies $v^T w = w^T v = 0$ for all $v \in W^\perp$, so $W \subseteq (W^\perp)^\perp$; both have dimension $k$, by the dimension count applied twice, so $W = (W^\perp)^\perp$. Hence $W \mapsto W^\perp$ and $U \mapsto U^\perp$ are inverse bijections, and the two numbers are equal.

Over a finite field $W \cap W^\perp$ need not be zero: in $\mathbb{F}_2^2$ the line $\langle e_1 + e_2 \rangle$ is its own $\perp$. The argument above never used $W \cap W^\perp = 0$, only dimensions.

(b) $q^m - 1 = (q - 1)[m]_q$, so each factor is $\frac{q^{n-i} - 1}{q^{i+1} - 1} = \frac{[n-i]_q}{[i+1]_q}$, and

$$\binom{n}{k}_q = \prod_{i=0}^{k-1} \frac{[n-i]_q}{[i+1]_q} .$$

At $q = 1$, $[m]_1 = m$, so the expression becomes $\prod_{i=0}^{k-1} \frac{n - i}{i + 1} = \frac{n(n-1)\cdots(n-k+1)}{k!} = \binom{n}{k}$. The number of subspaces is a "$q$-analogue" of the number of subsets: the formula for subspaces becomes the formula for subsets when $q$ is set to $1$, although there is no field with one element.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same "inclusion plus equal dimension" step proves $(W^\perp)^\perp = W$ here and $gV_k = V_k$ from $gV_k \subseteq V_k$ in [[grp.linear.counting-subspaces.proof-orbit-stabiliser-with-a-block-triangular-stabiliser]]; the bijection between points and hyperplanes of projective space is [[grp.linear.points-and-hyperplanes]]. The value at $q = 1$ explains the false statement [[grp.linear.false-subspaces-counted-by-binomials]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) How many subgroups of order $4$ does $C_2 \times C_2 \times C_2$ have?
(b) How many subgroups of order $9$ does $C_3^4$ have?
(c) How many subgroups, of all orders, does $C_2^4$ have?

<details>
<summary>Solution</summary>

**Answer.** (a) $7$. (b) $130$. (c) $67$.

Write $C_p^n$ additively as $\mathbb{F}_p^n$. A subgroup $H$ is closed under addition, hence under adding an element to itself $m$ times, which is multiplication by the scalar $m \bmod p$; so $H$ is a subspace. Conversely a subspace is a subgroup. A subspace of dimension $k$ has $p^k$ elements. So the subgroups of order $p^k$ are the $k$-dimensional subspaces, counted by [[grp.linear.counting-subspaces]].

(a) $\binom{3}{2}_2 = \frac{(8 - 1)(4 - 1)}{(2 - 1)(4 - 1)} = 7$.

(b) $\binom{4}{2}_3 = \frac{(81 - 1)(27 - 1)}{(3 - 1)(9 - 1)} = \frac{80 \cdot 26}{16} = 130$; equally $(q^2 + 1)(q^2 + q + 1) = 10 \cdot 13$ from Exercise 7.

(c) $\binom{4}{0}_2 + \binom{4}{1}_2 + \binom{4}{2}_2 + \binom{4}{3}_2 + \binom{4}{4}_2 = 1 + 15 + 35 + 15 + 1 = 67$.

**Techniques.** [[tech.do-linear-algebra-over-fp]].

**Where else.** The same identification gives the automorphisms in [[grp.linear.aut-of-elementary-abelian]] and the subgroup count [[grp.pgroups.elementary-abelian-subgroup-count]]; the Burnside basis theorem [[grp.pgroups.burnside-basis]] uses it on the quotient of a $p$-group by its Frattini subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $G = C_3 \times C_3$. For each part, find an automorphism with the stated property or prove that none exists.

(a) An automorphism of order $2$ that fixes exactly three elements of $G$.
(b) An automorphism of order $3$ that fixes only the identity element.
(c) An automorphism of order $4$ that fixes only the identity element.

<details>
<summary>Solution</summary>

**Answer.** (a) $x \mapsto Ax$ with $A = \mathrm{diag}(1, 2)$. (b) None exists. (c) $x \mapsto Ax$ with $A = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$.

Write $G$ as $\mathbb{F}_3^2$; its automorphisms are the maps $x \mapsto Ax$ with $A \in GL_2(\mathbb{F}_3)$ ([[grp.linear.aut-of-elementary-abelian]]), and $A$ fixes $x$ exactly when $(A - I)x = 0$.

(a) $A = \mathrm{diag}(1, 2)$ has $A^2 = I \ne A$, so order $2$. $(A - I)x = (0, x_2)$, which is zero exactly when $x_2 = 0$: the three elements $(0, 0), (1, 0), (2, 0)$.

(b) Suppose $A^3 = I$. In characteristic $3$, $(A - I)^3 = A^3 - 3A^2 + 3A - I = A^3 - I = 0$, by the binomial theorem, since $A$ and $I$ commute. If $A - I$ were invertible, its cube would be invertible, not $0$. So $A - I$ is singular, and some $x \ne 0$ has $Ax = x$. Then $A$ fixes $0, x, 2x$: every automorphism of order $3$ fixes at least three elements, and none fixes only the identity.

(c) $A^2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} = -I$, so $A^4 = I$ and $A^2 \ne I$: order $4$. $\det(A - I) = \det \begin{pmatrix} -1 & 2 \\ 1 & -1 \end{pmatrix} = 1 - 2 = -1 \ne 0$, so $A - I$ is invertible and only $x = 0$ is fixed.

*Marking.* The answers to (a) and (c) are not unique, and the marking checks the stated property, not the matrix. In (a) any automorphism of order $2$ with exactly three fixed elements is correct: there are $12$, the involutions of $GL_2(\mathbb{F}_3)$ other than $-I$ (Exercise 17), each of which fixes the three vectors of its line $E_+$. In (c) any $A$ of order $4$ with $A - I$ invertible is correct.

**Techniques.** [[tech.do-linear-algebra-over-fp]].

**Where else.** The argument of (b) shows that every element of order $p$ in $GL_n(\mathbb{F}_p)$ fixes a non-zero vector, the first case of [[grp.linear.p-subgroups-fix-a-vector]]. The automorphism in (c) generates a group $C_4$ acting on $C_3^2$ with no non-trivial fixed points, from which a semidirect product $C_3^2 \rtimes C_4$ of order $36$ is built ([[grp.products.semidirect-product]]). The number of automorphisms of order $2$ is found in Exercise 17.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.11 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 11.** The lines below, put in the right order, prove that $|GL_n(\mathbb{F}_q)| = \prod_{i=0}^{n-1} (q^n - q^i)$. Two lines do not belong. Give the order and name the two lines that do not belong.

A. That span has dimension $i$, so it contains exactly $q^i$ vectors.
B. Any non-zero vector other than $v_1, \dots, v_i$ may be taken as $v_{i+1}$, so there are $q^n - 1 - i$ choices.
C. A matrix is invertible exactly when its columns form a basis of $\mathbb{F}_q^n$, so $|GL_n(\mathbb{F}_q)|$ is the number of ordered bases $(v_1, \dots, v_n)$, where $v_j$ is column $j$.
D. Removing those $q^i$ vectors from the $q^n$ vectors of $\mathbb{F}_q^n$ leaves $q^n - q^i$ choices for $v_{i+1}$, whatever $v_1, \dots, v_i$ were.
E. Count these ordered bases by choosing $v_1, \dots, v_n$ one at a time: let $0 \le i < n$, and suppose $v_1, \dots, v_i$ have been chosen, linearly independent.
F. The determinant is a homomorphism onto $\mathbb{F}_q^\ast$, so each non-zero value of the determinant is taken by the same number of matrices.
G. An $n$-tuple of linearly independent vectors in $\mathbb{F}_q^n$ is a basis, so multiplying these numbers of choices for $i = 0, \dots, n-1$ counts the ordered bases: $\prod_{i=0}^{n-1} (q^n - q^i)$.
H. The vectors $v_1, \dots, v_i, v$ are linearly independent exactly when $v$ is not in the span of $v_1, \dots, v_i$.

<details>
<summary>Solution</summary>

**Answer.** C, E, H, A, D, G. Lines B and F do not belong.

Each line after the first refers back to the line just before it in this order, so the order is forced. C turns the order into a number of ordered bases $(v_1, \dots, v_n)$; it needs nothing earlier. E counts "these ordered bases", which only C has introduced, and it introduces $i$ and the independent $v_1, \dots, v_i$. H needs $i$ and $v_1, \dots, v_i$, so it comes after E; it says that the next vector must avoid the span of $v_1, \dots, v_i$. A speaks of "that span", which only H has named, and says how many vectors it has. D removes "those $q^i$ vectors", which only A has counted, and states the number of choices for $v_{i+1}$. G multiplies "these numbers of choices", which among the six lines only D supplies. So C, E, H, A, D, G is the only order of the six lines in which every line refers only to what earlier lines have introduced, and it is a proof. B and F cannot replace any of the six: B is false, and F says nothing about the choices. This is [[grp.linear.order-of-gl.proof-count-ordered-bases]] with [[grp.linear.count-independent-tuples.proof-avoid-the-span]] written into it.

B is false: it forbids only the earlier vectors themselves, when every vector of their span is forbidden. For $n = 2$ it would give $(q^2 - 1)(q^2 - 2)$, which is $3 \cdot 2 = 6$ for $q = 2$, the right answer by coincidence (the span of one non-zero vector over $\mathbb{F}_2$ is that vector and $0$), and $8 \cdot 7 = 56 \ne 48$ for $q = 3$. F is true but belongs to the order of $SL_n$, not of $GL_n$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** The same order of choices counts the elements of $S_n$, a permutation being an ordered list of distinct images; the subspace count of [[grp.linear.counting-subspaces.proof-count-independent-tuples-two-ways]] stops the same choices after $k$ steps.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $W$ be a $k$-dimensional subspace of $\mathbb{F}_q^n$. A *complement* of $W$ is a subspace $U$ with $W \cap U = 0$ and $W + U = \mathbb{F}_q^n$.

(a) Prove that $W$ has exactly $q^{k(n-k)}$ complements.
(b) How many complements does a plane in $\mathbb{F}_3^4$ have?

<details>
<summary>Solution</summary>

(a) Complements exist: extend a basis $w_1, \dots, w_k$ of $W$ to a basis of $\mathbb{F}_q^n$ by $u_1, \dots, u_{n-k}$, and let $U_0 = \langle u_1, \dots, u_{n-k} \rangle$. Every vector is uniquely $u + w$ with $u \in U_0$ and $w \in W$.

*From a linear map to a complement.* For a linear map $f : U_0 \to W$ let $U_f = \lbrace u + f(u) : u \in U_0 \rbrace$, the image of the linear map $u \mapsto u + f(u)$. That map is injective, since $u + f(u) = 0$ puts $u = -f(u)$ in $U_0 \cap W = 0$, so $\dim U_f = n - k$. If $u + f(u) \in W$ then $u \in W$, because $f(u) \in W$, so $u = 0$: thus $U_f \cap W = 0$. Then $\dim(W + U_f) = k + (n - k) - 0 = n$, so $U_f$ is a complement.

*Different maps give different complements.* If $U_f = U_g$, then for $u \in U_0$ there is $u' \in U_0$ with $u + f(u) = u' + g(u')$, so $u - u' = g(u') - f(u)$ lies in $U_0 \cap W = 0$; hence $u = u'$ and $f(u) = g(u)$.

*Every complement arises.* Let $U$ be a complement; it has dimension $n - k$. Write each $x \in U$ as $x = \pi(x) + \omega(x)$ with $\pi(x) \in U_0$ and $\omega(x) \in W$; both maps are linear. If $\pi(x) = 0$ then $x \in U \cap W = 0$, so $\pi : U \to U_0$ is injective, hence bijective, as both spaces have dimension $n - k$. Put $f = \omega \circ \pi^{-1} : U_0 \to W$. For $u \in U_0$ the vector $x = \pi^{-1}(u) \in U$ equals $u + f(u)$, so $U_f \subseteq U$, and the two have the same dimension, so $U = U_f$.

So complements correspond to linear maps $U_0 \to W$, that is, after choosing bases, to $k \times (n-k)$ matrices over $\mathbb{F}_q$, of which there are $q^{k(n-k)}$. $\blacksquare$

(b) $k = 2$, $n = 4$, $q = 3$: $3^{2 \cdot 2} = 81$.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: twice, an injective linear map $\pi : U \to U_0$ between spaces of equal dimension is bijective, and the inclusion $U_f \subseteq U$ between spaces of equal dimension is an equality. Beyond that, the complements are parametrised as graphs of linear maps.

**Where else.** The same count follows from [[grp.actions.orbit-stabiliser]]: the block matrices $\begin{pmatrix} I & B \\ 0 & I \end{pmatrix}$ fix $W = V_k$ and act simply transitively on its complements. The complements of $\langle e_{k+1}, \dots, e_n \rangle$ are the largest family in Exercise 19, and the largest Bruhat cell of [[grp.linear.bruhat-cell-size]] is the analogous family for complete flags.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** For a whole number $m \ge 2$, let $GL_2(\mathbb{Z}/m)$ be the group of $2 \times 2$ matrices with entries in $\mathbb{Z}/m$ that have an inverse with entries in $\mathbb{Z}/m$. Find the orders of $GL_2(\mathbb{Z}/4)$, $GL_2(\mathbb{Z}/6)$ and $GL_2(\mathbb{Z}/9)$.

<details>
<summary>Solution</summary>

**Answer.** $96$, $288$ and $3888$.

*The test for invertibility.* For a matrix $A$ over a commutative ring, the adjugate matrix satisfies $A\,\mathrm{adj}(A) = \mathrm{adj}(A)\,A = (\det A) I$ (linear algebra, valid over any commutative ring). If $\det A$ is a unit $u$, then $u^{-1} \mathrm{adj}(A)$ is an inverse; if $AB = I$, then $\det A \det B = 1$ and $\det A$ is a unit. So $A$ is invertible exactly when $\det A$ is a unit, as for the integers in [[grp.linear.eg-integer-matrices]].

*$\mathbb{Z}/4$.* Reduction modulo $2$, applied to each entry, is a homomorphism $\rho$ from the additive group of $2 \times 2$ matrices over $\mathbb{Z}/4$ onto that over $\mathbb{F}_2$, and it also respects products. Its kernel is the $2^4 = 16$ matrices with even entries, so each of its fibres is a coset of the kernel and has $16$ elements. Since $\rho$ respects sums and products, $\det \rho(A) = \det A \bmod 2$. The units of $\mathbb{Z}/4$ are $1$ and $3$, the odd classes, so $A$ is invertible exactly when $\det A$ is odd, exactly when $\rho(A) \in GL_2(\mathbb{F}_2)$. So $GL_2(\mathbb{Z}/4)$ is the union of the $6$ fibres over $GL_2(\mathbb{F}_2)$, and has $6 \cdot 16 = 96$ elements.

*$\mathbb{Z}/9$.* The same argument with reduction modulo $3$: the units of $\mathbb{Z}/9$ are the classes not divisible by $3$, each fibre has $3^4 = 81$ elements, and $|GL_2(\mathbb{F}_3)| = 48$, so the order is $48 \cdot 81 = 3888$.

*$\mathbb{Z}/6$.* The map $x \mapsto (x \bmod 2, x \bmod 3)$ is a bijection $\mathbb{Z}/6 \to \mathbb{Z}/2 \times \mathbb{Z}/3$ ([[grp.products.crt]]), and it respects addition and multiplication. Applied to each entry it gives a bijection from $2 \times 2$ matrices over $\mathbb{Z}/6$ to pairs of a matrix over $\mathbb{F}_2$ and a matrix over $\mathbb{F}_3$, which respects products, since the entries of a product are sums of products of entries, and sends $I$ to $(I, I)$. So $A$ has an inverse exactly when both of its reductions do, and $GL_2(\mathbb{Z}/6) \cong GL_2(\mathbb{F}_2) \times GL_2(\mathbb{F}_3)$ has order $6 \cdot 48 = 288$.

The formula for fields fails for all three rings: with $q = 4, 6, 9$ it would give $180$, $1050$ and $5760$.

**Techniques.** [[tech.fibres-are-cosets]], [[tech.map-into-a-product-by-components]].

**Where else.** By Proof B of [[grp.linear.aut-of-elementary-abelian]], $GL_2(\mathbb{Z}/m)$ is the automorphism group of $C_m \times C_m$; for $n = 1$ the splitting by primes is [[grp.products.crt-units]]. The kernel of reduction modulo $2$ on integer matrices is the subject of [[grp.linear.false-kernel-modulo-two-torsion-free]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.14 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 14.** (a) Find the smallest $n$ such that $GL_n(\mathbb{F}_2)$ has an element of order $7$, and give one.
(b) Do the same for an element of order $5$.

<details>
<summary>Solution</summary>

**Answer.** (a) $n = 3$, with $C = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}$. (b) $n = 4$, with $D = \begin{pmatrix} 0 & 0 & 0 & 1 \\ 1 & 0 & 0 & 1 \\ 0 & 1 & 0 & 1 \\ 0 & 0 & 1 & 1 \end{pmatrix}$.

*No smaller $n$.* An element of order $m$ generates a subgroup of order $m$, so $m$ divides the order of the group by Lagrange's theorem. The orders of $GL_1(\mathbb{F}_2)$, $GL_2(\mathbb{F}_2)$ and $GL_3(\mathbb{F}_2)$ are $1$, $6$ and $168 = 2^3 \cdot 3 \cdot 7$. So $7$ first divides the order at $n = 3$, and $5$ does not divide any of them; $|GL_4(\mathbb{F}_2)| = 20160 = 2^6 \cdot 3^2 \cdot 5 \cdot 7$ is the first that $5$ divides, and by Cauchy's theorem $GL_4(\mathbb{F}_2)$ has an element of order $5$. Here are explicit elements.

(a) $C e_1 = e_2$, $C e_2 = e_3$ and $C e_3 = e_1 + e_2$. So $C^3 e_1 = e_1 + e_2 = (I + C) e_1$. The matrix $C^3 + C + I$ commutes with $C$ and kills $e_1$, so it also kills $C e_1 = e_2$ and $C^2 e_1 = e_3$; hence $C^3 = C + I$ (over $\mathbb{F}_2$, $-1 = 1$). Then $C^6 = (C + I)^2 = C^2 + I$ and $C^7 = C^3 + C = (C + I) + C = I$. As $C \ne I$ and $7$ is prime, $C$ has order $7$. In fact $C$ is the matrix of multiplication by $t$ on $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3 + t + 1)$ in the basis $1, t, t^2$, and $t^7 = 1$ because $\mathbb{F}_8^\ast$ has order $7$.

(b) $D e_1 = e_2$, $D e_2 = e_3$, $D e_3 = e_4$ and $D e_4 = e_1 + e_2 + e_3 + e_4$. So $(D^4 + D^3 + D^2 + D + I) e_1 = (e_1 + e_2 + e_3 + e_4) + e_4 + e_3 + e_2 + e_1 = 0$, and as before $D^4 + D^3 + D^2 + D + I = 0$, since it commutes with $D$ and kills $e_1, D e_1, D^2 e_1, D^3 e_1$. Multiplying by $D - I$ gives $D^5 - I = 0$. As $D \ne I$ and $5$ is prime, $D$ has order $5$.

*Marking.* The elements $C$ and $D$ are not the only answers: any element of order $7$ of $GL_3(\mathbb{F}_2)$, or of order $5$ of $GL_4(\mathbb{F}_2)$, is correct, together with the smallest $n$, and the marking checks the order.

The permutation matrix of a $5$-cycle has order $5$ in $GL_5(\mathbb{F}_2)$ and that of a $7$-cycle has order $7$ in $GL_7(\mathbb{F}_2)$ ([[x.grp.linear.gl-and-sl.10]]); linear algebra over $\mathbb{F}_2$ does better than permutations.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** The matrix $C$ is a *Singer cycle*, the subject of [[grp.linear.singer-cycle]]; the possible element orders in $GL_2(\mathbb{F}_q)$ are listed in [[grp.linear.element-orders-in-gl2]]. Ruling out an element order by Lagrange's theorem and producing it by Cauchy's theorem is the pattern of [[grp.actions.cauchy]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.15 form=compute marking=rule level=2 check=attacked -->
**Exercise 15.** Take as known that $GL_2(\mathbb{F}_q)$ has exactly $q^2 - 1$ conjugacy classes. How many ordered pairs $(x, y)$ of elements of $GL_2(\mathbb{F}_q)$ satisfy $xy = yx$? What fraction of all ordered pairs is that? Check the first answer for $q = 2$ directly.

<details>
<summary>Solution</summary>

**Answer.** $(q^2 - 1)\,|GL_2(\mathbb{F}_q)| = q(q - 1)^3 (q + 1)^2$ pairs, which is the fraction $\dfrac{1}{q(q - 1)}$ of all pairs.

Let $G$ be a finite group with $k$ conjugacy classes. The pairs $(x, y)$ with $xy = yx$ number $\sum_{x \in G} |C_G(x)|$: for each $x$, the $y$ that commute with it form the centraliser $C_G(x)$. Group the $x$ by conjugacy class. The class of $x$ is its orbit under conjugation and $C_G(x)$ is its stabiliser, so by [[grp.actions.orbit-stabiliser]] the class has $|G| / |C_G(x)|$ elements; every element of the class has a centraliser of the same order, since centralisers of conjugate elements are conjugate. So each class contributes $|G|$ to the sum, and the number of commuting pairs is $k|G|$. (Read the other way, this is the orbit-counting formula for conjugation: the number of classes is the average of $|C_G(x)|$.)

For $G = GL_2(\mathbb{F}_q)$, $k = q^2 - 1$ and $|G| = (q^2 - 1)(q^2 - q) = q(q - 1)^2(q + 1)$, so the number of pairs is $q(q - 1)^3(q + 1)^2$. The fraction is $k|G| / |G|^2 = (q^2 - 1)/(q(q - 1)^2(q + 1)) = 1/(q(q - 1))$.

*Check for $q = 2$.* The formula gives $2 \cdot 1 \cdot 9 = 18$. In $GL_2(\mathbb{F}_2) \cong S_3$ ([[grp.linear.eg-gl2-f2-is-s3]]), the identity commutes with all $6$ elements, each of the $3$ transpositions with $2$ (itself and $e$), and each of the $2$ three-cycles with $3$ (the subgroup of order $3$): $6 + 3 \cdot 2 + 2 \cdot 3 = 18$. For $q = 3$ the formula gives $8 \cdot 48 = 384$ pairs, a sixth of all $48^2$.

**Techniques.** [[tech.count-two-ways]], [[tech.count-orbits-by-averaging]].

**Where else.** The identity "commuting pairs = classes × order" is [[grp.actions.commuting-pairs]]; the bound of $5/8$ on the fraction for non-abelian groups is [[grp.cosets.commuting-probability]]. The $q^2 - 1$ classes of $GL_2(\mathbb{F}_q)$ are found in [[grp.linear.conjugacy-classes-of-gl2]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $q$ be a power of the prime $p$.

(a) Prove that $U_n(\mathbb{F}_q)$ is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_q)$.
(b) Prove that $GL_2(\mathbb{F}_q)$ has exactly $q + 1$ Sylow $p$-subgroups, that for each of them the vectors fixed by all its elements form a line of $\mathbb{F}_q^2$, and that different Sylow $p$-subgroups give different lines.

<details>
<summary>Solution</summary>

(a) An element of $U_n(\mathbb{F}_q)$ has $1$ on the diagonal, $0$ below it, and any of $q$ values in each of the $n(n-1)/2$ places above it; every such matrix has determinant $1$ and so lies in $GL_n(\mathbb{F}_q)$. So $|U_n(\mathbb{F}_q)| = q^{n(n-1)/2}$. By [[grp.linear.order-of-gl]] this is the largest power of $p$ dividing $|GL_n(\mathbb{F}_q)|$. A subgroup whose order is the largest power of $p$ dividing the order of the group is a Sylow $p$-subgroup by definition.

(b) Let $G = GL_2(\mathbb{F}_q)$ and $U = U_2(\mathbb{F}_q)$, the matrices $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$. By (a) and the Sylow conjugacy theorem ([[grp.sylow.conjugacy]]), the Sylow $p$-subgroups are the conjugates of $U$, and their number is $[G : N_G(U)]$.

*The vectors fixed by $U$.* $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \begin{pmatrix} v_1 \\ v_2 \end{pmatrix} = \begin{pmatrix} v_1 + x v_2 \\ v_2 \end{pmatrix}$, so $v$ is fixed by every element of $U$ exactly when $v_2 = 0$ (take $x = 1$). The vectors fixed by all of $U$ form the line $\langle e_1 \rangle$, and the vectors fixed by all of $gUg^{-1}$ form $g\langle e_1 \rangle$, because $gug^{-1}v = v$ exactly when $u(g^{-1}v) = g^{-1}v$.

*The normaliser.* If $gUg^{-1} = U$, the two descriptions of the fixed vectors give $g\langle e_1 \rangle = \langle e_1 \rangle$, so the first column of $g$ is a multiple of $e_1$ and $g \in B_2(\mathbb{F}_q)$. Conversely $U$ is normal in $B_2(\mathbb{F}_q)$ ([[grp.linear.unitriangular-normal-in-triangular]]). So $N_G(U) = B_2(\mathbb{F}_q)$, of order $(q - 1)^2 q$, and the number of Sylow $p$-subgroups is

$$\frac{q(q-1)^2(q+1)}{q(q-1)^2} = q + 1 .$$

*Lines.* Send each Sylow $p$-subgroup to the line of vectors fixed by all its elements: $gUg^{-1} \mapsto g\langle e_1 \rangle$, well defined by the computation above. Different subgroups go to different lines: if $g\langle e_1 \rangle = h\langle e_1 \rangle$ then $h^{-1}g \in B_2(\mathbb{F}_q) = N_G(U)$, so $gUg^{-1} = hUh^{-1}$. There are $q + 1$ lines and $q + 1$ subgroups, so the correspondence is a bijection. $\blacksquare$

The same holds if "fixes a line" is read as "carries the line to itself": $U$ carries no line other than $\langle e_1 \rangle$ to itself. For if $U$ carries $\langle v \rangle$ to itself with $v_2 \ne 0$, then the element with $x = 1$ gives $(v_1 + v_2, v_2) = c\,(v_1, v_2)$ for some $c$; the second entries give $c = 1$, and then the first give $v_2 = 0$, a contradiction. Conjugating by $g$, as above, $gUg^{-1}$ carries only the line $g\langle e_1 \rangle$ to itself.

The count agrees with the Sylow counting theorem: $q + 1 \equiv 1 \pmod p$. For $q = 2$, $GL_2(\mathbb{F}_2) \cong S_3$ has $3$ Sylow $2$-subgroups, one for each transposition.

**Techniques.** [[tech.stabilise-a-flag]], [[tech.act-by-conjugation-on-subgroups]].

**Where else.** The statement (a) for $q = p$ is [[grp.sylow.sylow-of-gl]]. For $n \ge 3$ the normaliser of $U_n$ is still $B_n$ ([[x.grp.linear.gl-and-sl.16]]), so the Sylow $p$-subgroups of $GL_n(\mathbb{F}_q)$ correspond to the complete flags, counted in Exercise 7. The Sylow subgroups of $SL_2(\mathbb{F}_q)$ for every prime are found in [[grp.linear.sylow-subgroups-of-sl2]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** Count the elements of order $2$ in $GL_2(\mathbb{F}_q)$ for $q = 2, 3, 4, 5, 7$. Find a formula, prove it, and say how the cases of odd and even $q$ differ.

<details>
<summary>Solution</summary>

*Data.* Computed by the check script:

| $q$ | $2$ | $3$ | $4$ | $5$ | $7$ | $8$ | $9$ |
|---|---|---|---|---|---|---|---|
| Elements of order $2$ | $3$ | $13$ | $15$ | $31$ | $57$ | $63$ | $91$ |

*Conjecture.* $q^2 + q + 1$ for odd $q$ and $q^2 - 1$ for even $q$.

*Proof for odd $q$.* Let $A^2 = I$, $A \ne I$. Since $2 \ne 0$ in $\mathbb{F}_q$, every vector splits as $v = \tfrac12 (v + Av) + \tfrac12 (v - Av)$, where $A$ fixes the first part and negates the second (using $A^2 = I$). So $\mathbb{F}_q^2 = E_+ \oplus E_-$, where $E_\pm = \lbrace v : Av = \pm v \rbrace$; the sum is direct because $v = Av = -v$ forces $2v = 0$, so $v = 0$. As $A \ne I$, $E_- \ne 0$. Either $E_- = \mathbb{F}_q^2$, and $A = -I$; or $E_+$ and $E_-$ are two different lines. In the second case $A$ is determined by the ordered pair of lines $(E_+, E_-)$, and every ordered pair of distinct lines $(L, L')$ arises, from the matrix that fixes a basis vector of $L$ and negates one of $L'$. There are $(q + 1)q$ such pairs, so the total is $1 + q(q + 1) = q^2 + q + 1$.

*Proof for even $q$.* Now $-1 = 1$, and $A^2 = I$ means $(A - I)^2 = A^2 - 2A + I = A^2 + I = 0$. So $N = A - I$ is a non-zero matrix with $N^2 = 0$. Such an $N$ is not invertible, so its kernel and image are lines, and $N^2 = 0$ gives $\mathrm{im}\, N \subseteq \ker N$, so $\mathrm{im}\, N = \ker N = L$ for a line $L$. Conversely, for a line $L$, the matrices $N$ with $N(\mathbb{F}_q^2) \subseteq L$ and $N(L) = 0$ correspond to the linear maps from the one-dimensional quotient $\mathbb{F}_q^2/L$ to $L$, of which $q - 1$ are non-zero; each such $N$ has $N^2 = 0$, so $A = I + N$ is an involution. That gives $(q + 1)(q - 1) = q^2 - 1$.

*The difference.* For odd $q$ an involution is diagonalisable, with eigenvalues $\pm 1$; for even $q$ the only eigenvalue is $1$ and no involution is diagonalisable: each is a transvection, $I + N$ with $N^2 = 0$. For odd $q$ the involutions form two classes, $\lbrace -I \rbrace$ and the $q(q + 1)$ conjugates of $\mathrm{diag}(1, -1)$; for even $q$ they form one class. For $q = 3$ the count $13$ is also the number of automorphisms of order $2$ of $C_3 \times C_3$, and Exercise 10(a) found one of the $12$ that are not $-I$.

*What else a reader might find.* For $SL_2(\mathbb{F}_q)$ with $q$ odd: by the proof for odd $q$, every involution other than $-I$ has $E_+$ and $E_-$ as two lines, so in a basis of one vector from each it is $\mathrm{diag}(1, -1)$, and its determinant is $-1 \ne 1$. So $-I$ is the only involution of $SL_2(\mathbb{F}_q)$; this is the start of [[grp.linear.false-sylow-2-of-sl2-dihedral]].

**Techniques.** [[tech.tabulate-and-guess]], [[tech.classify-matrices-by-canonical-form]].

**Where else.** The classes of $GL_2(\mathbb{F}_q)$ by eigenvalues are [[grp.linear.conjugacy-classes-of-gl2]]; transvections are [[grp.linear.transvection]]. Counting involutions to tell groups apart is used in [[grp.linear.exceptional-isomorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.18 form=explore marking=judged level=3 check=attacked -->
**Exercise 18.** Let $P_n(q)$ be the fraction of all $n \times n$ matrices over $\mathbb{F}_q$ that are invertible. Compute $P_n(2)$ for $n = 1, \dots, 5$. What happens as $n$ grows? Prove what you find, and find a lower bound for the limit.

<details>
<summary>Solution</summary>

*Data.* $P_1(2) = 1/2$, $P_2(2) = 6/16 = 0.375$, $P_3(2) = 168/512 \approx 0.328$, $P_4(2) = 20160/65536 \approx 0.308$, $P_5(2) \approx 0.298$. The fractions decrease, more and more slowly; for $n = 7$ the value is about $0.291$.

*The product formula.* By [[grp.linear.order-of-gl]], $|GL_n(\mathbb{F}_q)| = \prod_{i=0}^{n-1} (q^n - q^i) = q^{n^2} \prod_{i=0}^{n-1} (1 - q^{i - n})$, and $i - n$ runs over $-n, \dots, -1$. So

$$P_n(q) = \prod_{j=1}^n (1 - q^{-j}) .$$

*The limit exists and is positive.* Each factor lies strictly between $0$ and $1$, so $P_{n+1}(q) = P_n(q)(1 - q^{-n-1}) < P_n(q)$: the sequence decreases and is bounded below by $0$, so it has a limit $P_\infty(q)$. To see the limit is positive, put $x = 1/q \le 1/2$. For numbers $a_1, \dots, a_m$ in $[0, 1]$, $\prod (1 - a_i) \ge 1 - \sum a_i$: by induction, if $\prod_{i<m}(1 - a_i) \ge 1 - s$ with $s = \sum_{i<m} a_i$, then multiplying by $1 - a_m \ge 0$ gives at least $(1 - s)(1 - a_m) = 1 - s - a_m + s a_m \ge 1 - s - a_m$. Apply this to the factors with $j \ge 3$: for $n \ge 3$,

$$P_n(q) \ge (1 - x)(1 - x^2)\Bigl(1 - \sum_{j=3}^{n} x^j\Bigr) \ge (1 - x)(1 - x^2)\Bigl(1 - \frac{x^3}{1 - x}\Bigr) = 1 - x - x^2 + x^5 ,$$

where $\frac{x^3}{1-x} \le \frac{1/8}{1/2} = \frac14$ keeps the last bracket positive, and the last equality is multiplication: $(1 - x)(1 - x^2) - x^3(1 - x^2) = 1 - x - x^2 + x^3 - x^3 + x^5$. So $P_\infty(q) \ge 1 - \frac1q - \frac1{q^2} + \frac1{q^5}$, which for $q = 2$ is $\frac{9}{32} = 0.28125$. From above, $P_\infty(2) \le P_3(2) = \frac{21}{64}$. Numerically $P_\infty(2) \approx 0.2888$.

*Meaning.* A large square matrix over $\mathbb{F}_2$ with entries chosen at random is invertible with probability about $0.289$, and over $\mathbb{F}_q$ with probability between $1 - 1/q - 1/q^2$ and $1 - 1/q$, since $1 - x - x^2 \le P_\infty(q) \le P_1(q) = 1 - x$; so for large $q$ it is a little less than $1 - 1/q$, while for $q = 2$ it is $0.289$, well below $1 - 1/2$. For large $q$ the main way to fail is for the last column to fall into the span of the others, which has about $1/q$ of all vectors when the others are independent.

*What else a reader might find.* The infinite product $\prod_{j \ge 1} (1 - x^j)$ expands as $1 - x - x^2 + x^5 + x^7 - x^{12} - x^{15} + \cdots$ (Euler's pentagonal number theorem, not proved in this library), which explains why the bound $1 - x - x^2 + x^5$ is so close.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The fraction $|SL_n|/|GL_n| = 1/(q - 1)$ is the corresponding fraction for $SL_n$ inside $GL_n$; the probability that two random elements of a group commute is the subject of Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.linear.order-of-gl.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** Since vectors are columns, call the *row space* of a $k \times n$ matrix the span in $\mathbb{F}_q^n$ of the transposes of its rows. Every $k$-dimensional subspace of $\mathbb{F}_q^n$ is the row space of exactly one $k \times n$ matrix in reduced row echelon form (a fact of linear algebra, which you may use). Prove that

$$\binom{n}{k}_q = \sum_{\lambda} q^{\lambda_1 + \lambda_2 + \dots + \lambda_k},$$

where the sum is over all sequences of whole numbers $n - k \ge \lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_k \ge 0$. Deduce that $\binom{n}{k}_q$ is a polynomial in $q$ with non-negative integer coefficients, that its value at $q = 1$ is $\binom{n}{k}$, and that its leading term is $q^{k(n-k)}$.

<details>
<summary>Solution</summary>

*Reduced row echelon form.* A $k \times n$ matrix $R$ of rank $k$ is in reduced row echelon form when there are columns $j_1 < j_2 < \dots < j_k$ (the pivots) such that row $i$ has a $1$ in column $j_i$ and zeros in all columns before $j_i$, and each pivot column has zeros in every row but its own. By the fact quoted, the $k$-dimensional subspaces correspond one to one with such matrices. Sort them by their pivot set $J = \lbrace j_1 < \dots < j_k \rbrace$.

*Counting one pivot set.* In row $i$ the entries are forced in columns $j < j_i$ (zero), in column $j_i$ (one) and in the pivot columns $j_{i+1}, \dots, j_k$ (zero). The remaining entries of row $i$, in the non-pivot columns after $j_i$, are free, and there are

$$\lambda_i = (n - j_i) - (k - i)$$

of them: $n - j_i$ columns after $j_i$, of which $k - i$ are pivot columns. Every choice of the free entries gives a matrix in reduced row echelon form with pivot set $J$, so there are $q^{\lambda_1 + \dots + \lambda_k}$ of them.

*Pivot sets and sequences.* Since $j_{i+1} \ge j_i + 1$, $\lambda_i - \lambda_{i+1} = j_{i+1} - j_i - 1 \ge 0$. Also $\lambda_1 = n - k - (j_1 - 1) \le n - k$, since $j_1 \ge 1$, and $\lambda_k = n - j_k \ge 0$. Conversely, given $n - k \ge \lambda_1 \ge \dots \ge \lambda_k \ge 0$, put $j_i = n - k + i - \lambda_i$; then $j_{i+1} - j_i = 1 + \lambda_i - \lambda_{i+1} \ge 1$, $j_1 \ge 1$ and $j_k \le n$, and this inverts the previous rule. So pivot sets correspond one to one with the sequences $\lambda$, and summing over pivot sets gives the formula.

*Consequences.* The right side is a sum of powers of $q$, so a polynomial with non-negative integer coefficients: the coefficient of $q^m$ is the number of sequences $\lambda$ with $\lambda_1 + \dots + \lambda_k = m$. At $q = 1$ every term is $1$, and the number of terms is the number of pivot sets, the $k$-element subsets of $\lbrace 1, \dots, n \rbrace$, which is $\binom{n}{k}$. The largest exponent is $k(n-k)$, reached only by $\lambda_1 = \dots = \lambda_k = n - k$, so the leading term is $q^{k(n-k)}$. $\blacksquare$

The leading term comes from the pivot set $J = \lbrace 1, \dots, k \rbrace$, the row spaces of the matrices $(I \mid X)$ with $X$ any $k \times (n-k)$ matrix: these are exactly the complements of $\langle e_{k+1}, \dots, e_n \rangle$, and Exercise 12 counted $q^{k(n-k)}$ of them. For $n = 4$, $k = 2$ the sequences give $1 + q + 2q^2 + q^3 + q^4$, which is $(q^2 + 1)(q^2 + q + 1)$ from Exercise 7.

**Techniques.** None from the registry. Each subspace is given one normal form, and the normal forms are counted by their shape.

**Where else.** The pieces of this sum, the sets of subspaces with a given pivot set, are the orbits on $k$-dimensional subspaces of the lower triangular group $B_n^-(\mathbb{F}_q)$, not of $B_n(\mathbb{F}_q)$: the pivot set records the dimensions of $W \cap \langle e_j, \dots, e_n \rangle$, and $B_n^-(\mathbb{F}_q)$ is the stabiliser of the flag of these subspaces. It is the conjugate of $B_n(\mathbb{F}_q)$ by the permutation matrix that reverses $e_1, \dots, e_n$, so its orbits are the $B_n(\mathbb{F}_q)$-orbits after the coordinates are read in reverse order, and they have the same sizes. For $n = 2$, $k = 1$, $q = 2$ the pieces are $\lbrace \langle e_1 \rangle, \langle e_1 + e_2 \rangle \rbrace$ and $\lbrace \langle e_2 \rangle \rbrace$, while the $B_2(\mathbb{F}_2)$-orbits are $\lbrace \langle e_1 \rangle \rbrace$ and $\lbrace \langle e_2 \rangle, \langle e_1 + e_2 \rangle \rbrace$. This is a case of the Bruhat decomposition [[grp.linear.bruhat]] with the cell sizes of [[grp.linear.bruhat-cell-size]]; the symmetry of Exercise 8 is the reflection of a $k \times (n-k)$ box of squares to an $(n-k) \times k$ one.

</details>

## Techniques in this lesson

**[[tech.count-by-successive-choices]]: build the object one piece at a time and multiply.** Used in [[grp.linear.count-independent-tuples.proof-avoid-the-span]], and through it in Proof A of [[grp.linear.order-of-gl]]; in Proof B of [[grp.linear.order-of-sl]] (the last column); in the pair (Case 2); and in Exercises 2, 4, 6 and 11. Where else: $|S_n| = n!$; the count of colourings and words in [[grp.actions.orbit-counting]]; [[grp.permutations.conjugacy-is-cycle-type]] for the sizes of classes.

**[[tech.compute-order-by-orbit-and-stabiliser]]: an order is an orbit times a stabiliser.** Used in Proof B of [[grp.linear.order-of-gl]] (non-zero vectors, then the stabiliser of $e_1$) and, run backwards to find the size of an orbit, in Proof B of [[grp.linear.counting-subspaces]], in Exercise 7 and in the checks of Exercise 2. Where else: [[grp.actions.eg-cube-rotations]]; [[grp.linear.pgl2-sharply-three-transitive]]; [[grp.linear.rotation-groups-of-the-solids]].

**[[tech.count-two-ways]]: count one set in two ways.** Used in Proof A of [[grp.linear.counting-subspaces]] (independent tuples, directly and as a subspace with a basis) and in Exercise 15 (commuting pairs, by $x$ and by classes). Where else: [[grp.actions.orbit-counting]]; [[grp.cosets.product-formula]]; [[grp.linear.pole-counting-equation]].

**[[tech.fibres-are-cosets]]: the fibres of a homomorphism are cosets of its kernel.** Used in Exercise 13 (reduction of matrices modulo $2$ and $3$), and behind Proof A of [[grp.linear.order-of-sl]], where each non-zero determinant is taken equally often. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.homs.first-isomorphism]]; [[grp.linear.eg-sl-n-real-is-normal-of-infinite-index]].

**[[tech.stabilise-a-flag]]: triangular matrices are stabilisers of flags.** Used in Proof B of [[grp.linear.counting-subspaces]] (the block triangular stabiliser of a subspace), in Exercise 7 (flags counted as $|GL_n|/|B_n|$) and in Exercise 16 (the Sylow $p$-subgroup $U_2$ fixes a line, and its normaliser is $B_2$). Where else: [[grp.linear.triangular-and-diagonal-groups.proof-stabilise-the-standard-flag]]; [[grp.linear.bruhat]]; [[grp.sylow.sylow-of-gl]].

**[[tech.do-linear-algebra-over-fp]]: an elementary abelian group is a vector space.** Used in both proofs of [[grp.linear.aut-of-elementary-abelian]] and in Exercises 9 and 10. Where else: [[grp.pgroups.elementary-abelian]]; [[grp.pgroups.burnside-basis]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is decided by the images of generators.** Used in Proof B of [[grp.linear.aut-of-elementary-abelian]] and in [[grp.linear.eg-aut-of-small-elementary-abelian]]. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.permutations.aut-of-sn]].

**[[tech.identify-by-a-faithful-action-and-order]]: a faithful action plus an order names the group.** Used in [[grp.linear.eg-gl2-f2-is-s3]]. Where else: [[grp.linear.psl2-f5-is-a5]]; [[grp.linear.small-projective-groups-by-the-line]]; [[grp.sylow.simple-of-order-60]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves.** Used in [[grp.linear.false-gl-isomorphic-to-sl-times-units]] (the order of the centre). Where else: [[grp.linear.false-gl2-f3-is-s4-times-c2]]; [[grp.linear.same-order-not-isomorphic]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used in [[grp.linear.false-order-formula-over-z-mod-m]] (coefficients in a ring that is not a field). Where else: [[grp.actions.false-monoid-orbit-stabiliser]]; [[grp.linear.false-iwasawa-without-perfect]].

**[[tech.recognise-a-product-from-inside]]: normal, trivial intersection, full product.** Used in [[grp.linear.false-gl-is-sl-times-scalars]] and Exercise 3. Where else: [[x.grp.linear.gl-and-sl.07]]; [[grp.products.internal-direct-product]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion and let a count give equality.** Used in Exercise 8 ($W \subseteq (W^\perp)^\perp$ with equal dimensions), in [[grp.linear.eg-gl2-f2-is-s3]] (an injection between sets of size $6$), in Proof B of [[grp.linear.counting-subspaces]] ($gV_k \subseteq V_k$ with equal dimensions) and in Exercise 12. Where else: [[grp.actions.n-factorial]]; [[grp.sylow.simple-of-order-60]].

**[[tech.map-into-a-product-by-components]]** and **[[tech.realise-inside-a-concrete-group]].** The first is used in Exercise 13 ($GL_2(\mathbb{Z}/6)$ into $GL_2(\mathbb{F}_2) \times GL_2(\mathbb{F}_3)$), the second in Exercise 14 (the cyclic group $\mathbb{F}_8^\ast$ as matrices over $\mathbb{F}_2$). Where else: [[grp.products.crt]] for the first; [[grp.permutations.cayley]] and [[x.grp.linear.gl-and-sl.10]] for the second.

**[[tech.count-orbits-by-averaging]]** and **[[tech.act-by-conjugation-on-subgroups]].** The first is used in Exercise 15 (classes as the average order of a centraliser), the second in Exercise 16 (the number of Sylow subgroups as an index of a normaliser). Where else: [[grp.actions.orbit-counting]] for the first; [[grp.sylow.counting]] for the second.

**[[tech.classify-matrices-by-canonical-form]]** and **[[tech.tabulate-and-guess]].** Both are used in Exercise 17 (the involutions tabulated, then sorted by eigenvalues); the second also in Exercise 18. Where else: [[grp.linear.conjugacy-classes-of-gl2]] for the first; [[x.grp.linear.gl-and-sl.15]] for the second.

Exercises 1, 5 and 19 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson's results use.** Linear algebra over a finite field, the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) for the second proofs, and from the previous lesson the determinant as a surjective homomorphism with kernel $SL_n$ ([[grp.linear.sl-normal-in-gl]]). The orbit–stabiliser lesson already found $|GL_2(\mathbb{F}_p)|$ and guessed the general formula ([[x.grp.actions.orbit-stabiliser.14]]); here it is proved for every prime power and in two ways.
- **One fact underneath.** [[grp.linear.regular-action-on-bases]]: choosing an invertible matrix is the same as choosing an ordered basis. Every count in the lesson is a count of bases or of partial bases, sometimes divided by the number of bases of a subspace.
- **What uses them.** The orders of the projective groups and the simple groups $PSL_n(\mathbb{F}_q)$ ([[grp.linear.projective-groups]], [[grp.linear.orders-of-simple-psl]]); the number $(q^n - 1)/(q - 1)$ of points of projective space ([[grp.linear.projective-space-action]]); the Sylow $p$-subgroups of $GL_n(\mathbb{F}_p)$ ([[grp.sylow.sylow-of-gl]]); the sizes of the Bruhat cells ([[grp.linear.bruhat-cell-size]]).
- **Two clusters, one theorem.** [[grp.linear.aut-of-elementary-abelian]] is [[grp.pgroups.elementary-abelian-automorphisms]] seen from matrices, and [[grp.pgroups.elementary-abelian-subgroup-count]] is [[grp.linear.counting-subspaces]] with $q = p$. In $p$-group theory these give, for instance, the automorphisms of the Klein four-group ($S_3$) and the number of subgroups of each order of $C_p^n$.
- **What it is easily confused with.** The binomial coefficient (the count of subspaces at "$q = 1$"); the formula without the powers of $q$ (the index of $U_n$); the formula over $\mathbb{Z}/m$ (not a field); transitivity on pairs of vectors (only on independent pairs); and $GL_n$ as $SL_n$ times the scalars (only when $\gcd(n, q - 1) = 1$), or as $SL_n \times C_{q-1}$ abstractly. Each is a false statement above with a witness.
- **Outside group theory.** The Gaussian binomial coefficients are $q$-analogues of binomial coefficients, and Exercise 19 connects them with partitions in a box; Exercise 18 is a probability. No further connection was looked for.

## Check record

**Attack.** The lesson was attacked twice, on 5 December 2026, each time by an agent given only this file. Round 1 read the whole lesson: it re-derived every proof and every solution, recomputed every concrete claim with its own scripts (fields built as in the cluster's conventions), and read the front matter, the Techniques and Connections sections and this record. It found every theorem, every proof and every stated answer correct. It raised 19 objections: 4 errors, 1 gap, 6 unclear, 8 nits. All four errors were in commentary ("Where else" lines, a technique list, and a remark in a false statement), and the gap was in a remark after the proofs. Round 2 examined the 16 units whose text changed after round 1, Exercise 3 (whose marker changed), the section "Techniques in this lesson", the front matter and this record's account of round 1; that is, 17 units and the front matter. It recomputed the changed claims with its own scripts and found every proof and stated number correct. It raised 5 objections: 0 errors, 1 gap, 1 unclear, 3 nits; the gap was that the round 1 fix of objection 5 had not made the answer of Exercise 11 unique. Over both rounds: 24 objections, 4 errors, 2 gaps, 7 unclear, 11 nits. All 24 were accepted and fixed (objection 5 of round 1 only in round 2). None is open and no unit is disputed. Every unit is marked `attacked`.

**The objections, and what was done about each.**

1. [[x.grp.linear.order-of-gl.04]], error. "Where else" said Proof B of [[grp.linear.order-of-gl]] makes the same column-by-column count, but Proof B is the orbit of $e_1$ and its stabiliser; the column count is Proof A. Corrected to Proof A.
2. [[x.grp.linear.order-of-gl.19]], error. "Where else" called the pieces of the sum orbits of $B_n(\mathbb{F}_q)$, the upper triangular group. The pivot set records the dimensions of $W \cap \langle e_j, \dots, e_n \rangle$, so the pieces are the orbits of the lower triangular group $B_n^-(\mathbb{F}_q)$, which stabilises the opposite flag; for $n = 2$, $k = 1$, $q = 2$ the two partitions differ. Corrected, with that example, and with the remark that the two groups are conjugate by the permutation matrix reversing the coordinates, so the orbit sizes agree. The script now asserts, for $(n, k, q) = (2, 1, 2), (3, 1, 2), (3, 2, 2), (4, 2, 2), (3, 1, 3)$, that the pieces are the $B_n^-$-orbits, that they are not the $B_n$-orbits, and that the sizes agree.
3. [[x.grp.linear.order-of-gl.12]] and "Techniques in this lesson", error. The Techniques section listed Exercise 12 under [[tech.compare-sizes-to-force-equality]], while the solution said it used no registered technique and the closing line of the section agreed with the solution. The solution does make the move twice (an injective $\pi$ between spaces of equal dimension, and $U_f \subseteq U$ with equal dimensions). Exercise 12 is now tagged with it, and the closing line reads "Exercises 1, 5 and 19".
4. [[grp.linear.false-gl-is-sl-times-scalars]] and the front-matter connection from it, error. Both said the complement $\lbrace \mathrm{diag}(d, 1, \dots, 1) \rbrace$ is not normal; that fails for $n = 1$ (it is all of $GL_1(F)$) and over $\mathbb{F}_2$ (it is trivial). Both now say it is not normal exactly when $n \ge 2$ and $|F| > 2$; the unit proves this by conjugating by the matrix swapping $e_1$ and $e_2$. The connection reason no longer mixes an arbitrary $F$ with $q$: "for $F = \mathbb{F}_q$, … only when $\gcd(n, q - 1) = 1$". The script asserts normality for $(n, q) = (1, 3), (1, 5), (2, 2), (3, 2)$ and its failure for $(2, 3), (2, 4)$, with the swapped conjugate.
5. [[x.grp.linear.order-of-gl.11]], unclear. The rule-marked answer was not unique: C could go last (E, H, A, D, G, C), since no line referred back to C. Line E now speaks of "the first $i$ columns $v_1, \dots, v_i$", which C defines, so C must come first; the solution says so. The answer C, E, H, A, D, G and the two lines that do not belong are unchanged. (This did not make the answer unique: see objection 1 of round 2.)
6. [[grp.linear.false-transitive-on-pairs-of-vectors]], unclear. "It fails for triples" is false for $n = 2$, where $GL_2(\mathbb{F}_2) \cong S_3$ is transitive on the six orderings of $v_1, v_2, v_3$. Now "when $n \ge 3$", with the case $n = 2$ explained. The script asserts both cases.
7. [[grp.linear.false-order-of-gl-without-the-power-of-q]], unclear. The sentence on where the argument fails described the correct count, not the reasoning behind the false factor. It now says that the false formula treats the second column as a non-zero vector of an $(n-1)$-dimensional space, giving $q^{n-1} - 1$ choices, that the true number is $q^n - q = q(q^{n-1} - 1)$, and what the lost factor $q$ counts.
8. [[grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple]] (the remark on $(\mathbb{Z}/m)^n$ in the comparison), gap. "The same argument, with $m$ in place of $p$" does not carry over whole: the second half of Proof B uses that $n$ spanning vectors form a basis, which is linear algebra over a field. The remark now says that only the first half carries over, and supplies the replacement step: the inverse of a bijective homomorphism is a homomorphism, hence $x \mapsto Bx$, and $AB = BA = I$; and conversely.
9. [[x.grp.linear.order-of-gl.03]], unclear (a claim about checking). Parts (a) and (b) are statements about every $n$ and every field, which no script can check, yet the unit was marked `script`. By section 8 of the format that mark needs every claim asserted, so the unit is now marked `attacked` only, and the paragraph on the script lists what it asserts for Exercise 3: parts (c) and (d), and instances of (a).
10. [[x.grp.linear.order-of-gl.16]], unclear. "Each fixes exactly one line" could mean fixed vector by vector or carried to itself, and only the first was proved. The statement now says the first in words ("the vectors fixed by all its elements form a line"), and the solution adds a short proof of the second: $U$ carries no line other than $\langle e_1 \rangle$ to itself. The script asserts the second for $q = 2, 3, 4, 5$.
11. [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]] (the comparison of the two proofs of the order of $GL_n$), unclear. "An extension of $GL_{n-1}(\mathbb{F}_q)$ by $(\mathbb{F}_q^{n-1}, +)$" reads the wrong way round under one common convention. Replaced by the explicit statement: a normal subgroup isomorphic to $(\mathbb{F}_q^{n-1}, +)$, the kernel, with quotient isomorphic to $GL_{n-1}(\mathbb{F}_q)$, with the reason the map is onto.
12. [[x.grp.linear.order-of-gl.05]], nit. "(4) follows from them" named only (1) and (3), but (4) needs the false step (2). Now: (4) is a correct deduction from (1), (2) and (3), and false only because (2) is.
13. [[x.grp.linear.order-of-gl.02]], nit. "The stabiliser of a line in $GL_2$ is $B_2$" holds only for $\langle e_1 \rangle$. Now names that line and says the other stabilisers are its conjugates.
14. [[x.grp.linear.order-of-gl.17]], nit. The remark on $SL_2(\mathbb{F}_q)$ for odd $q$ did not say why every involution other than $-I$ has determinant $-1$. Added: by the proof for odd $q$ it has two eigenlines $E_+$ and $E_-$, so it is $\mathrm{diag}(1, -1)$ in a suitable basis.
15. Front matter, the `assumes` entry for [[grp.pgroups.elementary-abelian]], nit. The reason said Exercises 9 and 10 use it; Exercise 9 re-proves the part it needs and Exercise 10 uses the theorem on automorphisms instead. The reason now names the comparison of the two proofs on $C_p^n$, which cites it, and says that Exercise 9 re-proves the part it needs.
16. Technique tags of [[x.grp.linear.order-of-gl.02]] and [[x.grp.linear.order-of-gl.10]], nit. The checks in Exercise 2 divide the order of the group by a stabiliser, which is [[tech.compute-order-by-orbit-and-stabiliser]] run backwards, but the tag was missing; Exercise 10 was tagged [[tech.classify-matrices-by-canonical-form]], but uses no canonical form. The first tag is added and the second removed, and the lists in "Techniques in this lesson" are changed to match.
17. [[x.grp.linear.order-of-gl.18]], nit. "A little less than $1 - 1/q$" misleads for small $q$ ($0.289$ against $0.5$ for $q = 2$). Now the two bounds $1 - 1/q - 1/q^2$ and $1 - 1/q$ are stated, with "a little less than $1 - 1/q$" kept only for large $q$.
18. [[x.grp.linear.order-of-gl.19]], nit. The statement spoke of a "row space" although vectors are columns. The statement now defines the row space as the span of the transposes of the rows.
19. [[x.grp.linear.order-of-gl.10]] and [[x.grp.linear.order-of-gl.14]], nit. These rule-marked example hunts have many correct answers, so a marker matching the given matrix would be wrong. Each solution now says that any object with the stated property is correct and that the marking checks the property; for Exercise 10(a) it says there are $12$ such automorphisms, which the script asserts.

**Changed after the attack.** The text of sixteen units changed: [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]], [[grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple]], [[grp.linear.false-gl-is-sl-times-scalars]], [[grp.linear.false-transitive-on-pairs-of-vectors]], [[grp.linear.false-order-of-gl-without-the-power-of-q]], and Exercises 2, 4, 5, 10, 11, 12, 14, 16, 17, 18 and 19; so did the front matter (one `assumes` reason and one connection reason), the section "Techniques in this lesson" and this record. In Exercise 3 only the marker changed. Round 2 examined these units, Exercise 3, the front matter, the section "Techniques in this lesson" and this record.

**Round 2: the objections, and what was done about each.** The attacker confirmed that round 1 fixes 1 to 4 and 6 to 19 are in the text, do what this record says, and did not break the units that cite them.

1. [[x.grp.linear.order-of-gl.11]], gap. Round 1 fix 5 did not make the answer unique: line E named the columns $v_1, \dots, v_i$ itself, so E, H, A, D, G, C and E, H, A, D, C, G were still valid proofs, and the solution's reason ("E speaks of those columns") was false. Lines D, E and G now each refer back to exactly one earlier line: E counts "these ordered bases", which only C introduces; D removes "those $q^i$ vectors", which only A counts; G multiplies "these numbers of choices", which only D supplies; and, as before, H needs the $i$ and $v_1, \dots, v_i$ of E, and A speaks of the span that H names. An enumeration of all $720$ orders of the six lines, and of every order of any six of the eight lines, with each line allowed to use only what earlier lines introduce, found that C, E, H, A, D, G is the only such order of the six lines, and that each of the other $52$ such orders of six of the eight lines contains B, which is false, or contains F and lacks a needed step. The solution now gives this reason, line by line. The answer and the two lines that do not belong are unchanged.
2. [[grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple]] (the comparison of the two proofs on $C_p^n$), unclear. "Exactly where primality is used" could be read as the primality of $p$, but the step of Proof A that does the work holds verbatim over $\mathbb{Z}/m$, and the example on $\mathbb{F}_4$ tests the prime field against a larger one. Now: where it matters that the scalars are $\mathbb{F}_p$, the integers modulo $p$, and not a larger field, since every scalar is the class of a whole number.
3. The same comparison, nit. It credited Proof B's first paragraph with "composition matching multiplication", which is the last sentence of the second paragraph. Now the first paragraph and that last sentence are both said to carry over, and only the rest of the second paragraph is replaced.
4. [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]] (the comparison of the two proofs of the order of $GL_n$), nit. "The stabiliser of a non-zero vector is the set of matrices displayed above" holds only for $e_1$. Now it names $e_1$ and says that the stabiliser of any other non-zero vector $v$ is $h G_{e_1} h^{-1}$ for any $h$ with $h e_1 = v$.
5. [[grp.linear.false-gl-is-sl-times-scalars]], nit. The letter $g$ named a generator of $\mathbb{F}_q^\ast$, and $d$ named both $\gcd(n, q - 1)$ and the entry of $\mathrm{diag}(d, 1, \dots, 1)$. The generator is now $\zeta$ and the gcd is $r$; $\mathrm{diag}(d, 1, \dots, 1)$ keeps its letter, as in the next false statement and the front matter.

**Changed in round 2.** The text of four units changed: [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]] and [[grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple]] (their comparison paragraphs), [[grp.linear.false-gl-is-sl-times-scalars]] and Exercise 11; so did the front matter and this record. The script now also asserts the enumeration of Exercise 11 described in objection 1. These changes were not examined a third time.

**Script.** `checks/order_of_gl.py` uses exact arithmetic: integers modulo $p$ for prime fields, and $\mathbb{F}_4$, $\mathbb{F}_8$, $\mathbb{F}_9$ built as in the cluster's conventions, with their tables tested for the field axioms that could fail. It runs in a few seconds and asserts, unit by unit:

- [[grp.linear.pair-gl2-f2-and-gl2-f3]]: the six matrices of $GL_2(\mathbb{F}_2)$, the permutation each induces on $v_1, v_2, v_3$ (as in the table), that the six permutations are distinct; and that each of the $8$ non-zero first columns over $\mathbb{F}_3$ has exactly $6$ invertible completions, the forbidden ones being its three multiples.
- [[grp.linear.eg-gl2-f2-is-s3]]: that the map to $S_3$ is a homomorphism (all $36$ products), injective and onto, with the images listed, the orders of the five non-identity matrices, $ul = r$ and $(2\,3)(1\,3) = (1\,2\,3)$.
- [[grp.linear.eg-small-orders]]: every order in the table by enumerating the matrices of non-zero determinant and of determinant $1$, every factorisation and power of $p$, the products of the factors, $2 \cdot 20160 = 8!$, and the $13$ elements of order $2$ of $GL_2(\mathbb{F}_3)$ against the $10 \cdot 2 - 1 = 19$ of $S_4 \times C_2$.
- [[grp.linear.eg-subspace-counts]]: the counts of lines, planes and solids by enumerating the subspaces of $\mathbb{F}_2^3$, $\mathbb{F}_3^3$ and $\mathbb{F}_2^4$.
- [[grp.linear.eg-aut-of-small-elementary-abelian]]: by testing every permutation fixing $0$ for additivity, $6$ automorphisms of $C_2^2$, $48$ of $C_3^2$ and $168$ of $C_2^3$, each given by an invertible matrix; and $480$ generating pairs of $C_5^2$.
- The six false statements: $-I \in SL_2(\mathbb{F}_3)$, the product $SL_2(\mathbb{F}_3)\,Z$ of order $24$ missing $\mathrm{diag}(2, 1)$; the criterion $\gcd(n, q - 1) = 1$ by enumeration for $(n, q) = (2, 3), (2, 4), (2, 5), (3, 2), (3, 3)$ (the intersection with the scalars has $\gcd(n, q-1)$ elements and the product has index $\gcd(n, q-1)$), and through the scalars of determinant $1$ for $GL_3(\mathbb{F}_4)$ and $GL_3(\mathbb{F}_7)$; the centres of $GL_2(\mathbb{F}_3)$ and $SL_2(\mathbb{F}_3)$ (both $\lbrace I, 2I \rbrace$), the two commutation conditions for all $81$ matrices, and a non-trivial conjugation of $SL_2(\mathbb{F}_3)$ by $\mathrm{diag}(2, 1)$; the two orbits, of sizes $8$ and $48$, of $GL_2(\mathbb{F}_3)$ on ordered pairs of distinct non-zero vectors, the transitivity of $GL_2(\mathbb{F}_2)$ and $GL_3(\mathbb{F}_2)$ on such pairs, and, for triples, the transitivity of $GL_2(\mathbb{F}_2)$ and the failure for $GL_3(\mathbb{F}_2)$ with the dependent triple; the normality of the complement $\lbrace \mathrm{diag}(d, 1, \dots, 1) \rbrace$ for $(n, q) = (1, 3), (1, 5), (2, 2), (3, 2)$ and its failure, by the swapped conjugate, for $(2, 3), (2, 4)$; the three lines of $\mathbb{F}_2^2$; the value $3$ against $6$, and that the false formula is the order divided by $q^{n(n-1)/2}$ for $n \le 5$, $q \le 5$; the two units of $\mathbb{Z}/4$, and that no invertible matrix over $\mathbb{Z}/4$ has $2e_1$ as a column.
- The answers to Exercises 1, 2, 5, 9, 10, 13 and 14; in Exercise 10 also that exactly $12$ automorphisms of order $2$ fix exactly three elements, namely the involutions other than $-I$. In Exercise 1, $GL_2(\mathbb{F}_7)$ is enumerated, $GL_3(\mathbb{F}_4)$ is counted by building its ordered bases, and $GL_4(\mathbb{F}_3)$ is computed from the formula only. In Exercise 5 the general counts of singular matrices and of matrices with a zero row are asserted for $q \le 5$. In Exercise 9 the subgroups are found by closing under addition alone, and they turn out to be the subspaces. In Exercise 13 each inverse is found by search and checked on both sides.

It also asserts instances only, which do not earn the mark `script`, since the statements are general: the orders of $GL_n$ and $SL_n$ by enumeration for $n \le 4$ over $\mathbb{F}_2$, $n \le 3$ over $\mathbb{F}_3$, and $n = 2$ over $\mathbb{F}_4$, $\mathbb{F}_5$, $\mathbb{F}_7$, with the exact power of $p$, and the two forms equal symbolically (sympy) for $n \le 7$; the lemma on independent tuples for the small cases (at most $200000$ tuples); simple transitivity on ordered bases for $GL_2(\mathbb{F}_3)$ and $GL_3(\mathbb{F}_2)$, and transitivity on subspaces of each dimension there; the count of subspaces by enumeration for $n \le 4$ over $\mathbb{F}_2$ and $\mathbb{F}_3$ and $n = 2$ over $\mathbb{F}_4$, $\mathbb{F}_5$, with its three forms equal symbolically for $n \le 7$; the theorem on $C_p^n$ for $C_2^2$, $C_3^2$, $C_2^3$; Exercise 3, parts (c) and (d) in full and part (a) for $n \le 4$ (parts (a) and (b) are statements about every $n$ and every field, so the unit is not marked `script`); Exercise 4 for $q = 2, 3, 4, 5$; Exercise 6 for $q = 2, 3, 4$ and for $3 \times 3$ matrices over $\mathbb{F}_2$; Exercise 7 for $q = 2, 3$ and the flags of $\mathbb{F}_2^3$, $\mathbb{F}_2^4$, $\mathbb{F}_3^3$, $\mathbb{F}_5^2$; Exercise 8 for $n \le 6$ and $q \le 5$, the map $W \mapsto W^\perp$ by enumeration over $\mathbb{F}_2^n$ for $n \le 4$ and $\mathbb{F}_3^n$ for $n \le 3$, the self-perpendicular line, and the value at $q = 1$ for $n \le 7$; Exercise 11's numbers $6$ and $56$, and, on a table of the names each line introduces and uses, that C, E, H, A, D, G is the only admissible order of the six lines and that every other admissible order of six of the eight lines contains B or F; Exercise 12 for every subspace of $\mathbb{F}_2^n$ ($n \le 4$) and of $\mathbb{F}_3^2$, $\mathbb{F}_3^3$, and for one plane of $\mathbb{F}_3^4$; Exercise 15 for $q = 2, 3, 5$, with the class counts $3, 8, 24$; Exercise 16 for $q = 2, 3, 4, 5$, with the fixed lines, the one line each Sylow subgroup carries to itself, and the normaliser $B_2$; the table of Exercise 17 for all seven values of $q$; the values, the decrease and the bounds of Exercise 18 for $n \le 60$ and $q = 2, 3, 4, 5$; and the identity of Exercise 19 as polynomials for $n \le 8$, with the reduced row echelon forms of $\mathbb{F}_2^4$, $\mathbb{F}_3^3$ and $\mathbb{F}_3^4$ enumerated and their row spaces shown distinct and exhaustive, and the pieces of the sum shown to be the orbits of the lower triangular group, not of $B_n$, for five small cases. The general proofs are unchecked.
