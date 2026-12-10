---
id: lesson.grp.linear.borel-and-bruhat
title: Triangular matrices, flags and the Bruhat decomposition
cluster: grp.linear
state: draft
assumes:
  - id: grp.linear.triangular-and-diagonal-groups
    reason: B_n(F), U_n(F) and T_n(F) are defined there and shown to be subgroups; every statement of this lesson is about them.
  - id: grp.linear.unitriangular-normal-in-triangular
    reason: Statement 2 of the theorem on the Borel subgroup quotes from it that U is normal in B and that B is the semidirect product of U by T.
  - id: grp.linear.order-of-gl
    reason: Proof A of the flag count divides the order of GL_n(F_q) by the order of B; the examples and Exercises 3, 4, 13 and 15 use the orders 6, 48, 168, 11232 and 20160.
  - id: grp.linear.regular-action-on-bases
    reason: The proof that GL_n(F) is transitive on complete flags takes the matrix whose columns are a basis adapted to a flag; the proof by relative position does the same for a basis adapted to two flags.
  - id: grp.linear.transvection
    reason: The elementary transvections E_ij(c) and what they do to rows and columns are the moves of the reduction algorithm and of the proof of the multiplication rule.
  - id: grp.linear.stabilisers-on-the-line
    reason: Proof B of the decomposition of GL_2(F) uses that B_2(F) is the stabiliser of the point infinity of the projective line; restated there.
  - id: grp.linear.point-stabiliser-structure
    reason: The example on the four subgroups above B and the false statement on maximality identify one of the groups P_J with the stabiliser of the point <e_1>.
  - id: grp.linear.sl-perfect
    reason: Exercise 18 uses that SL_2(F_4) is perfect.
  - id: grp.linear.triangular-group-solvable
    reason: Exercise 18 uses that B_n(F) is solvable.
  - id: grp.linear.order-of-sl
    reason: Exercise 20 compares the sizes of the two double cosets in SL_2(F_q) with the order of the group.
  - id: grp.linear.psl2-two-transitive
    reason: Exercise 20(c) uses that SL_2(F) is transitive on the points of the projective line.
  - id: grp.zoo.s4
    reason: Exercise 18 uses that S_4 is solvable.
  - id: grp.linear.eg-lines-over-f2-and-f3
    reason: Exercise 18 uses that PGL_2(F_3) acts on the four points of the projective line as S_4.
  - id: grp.cosets.double-coset
    reason: The definition of a double coset and the fact that double cosets partition the group are restated at the top and used in every theorem from the Bruhat decomposition on.
  - id: grp.cosets.double-coset-size
    reason: Proof A of the size of a cell is the formula for the size of a double coset, applied to B and its conjugate by a permutation matrix.
  - id: grp.cosets.product-formula
    reason: Exercise 16 counts the products of a lower triangular and an upper triangular matrix with it.
  - id: grp.cosets.normaliser
    reason: The theorems on the monomial group and on self-normalising subgroups are statements about normalisers.
  - id: grp.products.internal-semidirect-product
    reason: The monomial group is recognised as the semidirect product of T by the permutation matrices.
  - id: grp.products.wreath-product
    reason: Statement 1 of the theorem on the monomial group names it as a wreath product.
  - id: grp.permutations.inversions
    reason: The length of a permutation is its number of inversions; the definition is restated at the top.
  - id: grp.actions.orbit-stabiliser
    reason: Proof A of the flag count, the count of Sylow subgroups and Exercises 15 and 17 compute an orbit from a stabiliser.
  - id: grp.actions.transitive-is-coset-action
    reason: The theorem on the action on flags identifies the set of complete flags with the cosets of B.
  - id: grp.actions.stabilisers-conjugate
    reason: The stabiliser of the flag g.V is g B g^(-1); used for the action on flags and in Exercise 15.
  - id: grp.actions.fixed-point-congruence
    reason: Exercise 17 uses that a group of prime-power order acting on a finite set has a number of fixed points congruent to the size of the set.
  - id: grp.sylow.sylow-subgroup
    reason: Statement 3 of the theorem on self-normalising subgroups is about Sylow p-subgroups; the definition is restated there.
  - id: grp.sylow.conjugacy
    reason: The count of Sylow p-subgroups of GL_n(F_q) uses that they are all conjugate; Exercises 14 and 15 use it too.
  - id: grp.sylow.sylow-of-gl
    reason: Statement 3 of the theorem on self-normalising subgroups uses that U_n(F_q) is a Sylow p-subgroup of GL_n(F_q).
  - id: grp.solvable.closure-properties
    reason: Exercise 18 uses that subgroups, quotients and extensions of solvable groups are solvable.
  - id: grp.foundations.maximal-subgroup
    reason: The false statement on maximality and statement 4 of the theorem on the subgroups above B use the definition of a maximal subgroup.
techniques: [tech.stabilise-a-flag, tech.extend-to-a-basis, tech.separate-orbits-by-an-invariant, tech.reduce-to-the-identity-by-generators, tech.restrict-the-action-to-a-subgroup, tech.compute-order-by-orbit-and-stabiliser, tech.count-by-successive-choices, tech.count-two-ways, tech.interpret-the-fixed-points, tech.rewrite-to-a-normal-form, tech.induct-on-word-length, tech.recognise-a-product-from-inside, tech.act-on-lines, tech.act-by-conjugation-on-subgroups, tech.count-fixed-points-mod-p, tech.pass-through-a-characteristic-subgroup, tech.assemble-from-normal-subgroup-and-quotient, tech.look-at-the-smallest-case, tech.act-on-cosets]
connections:
  - from: grp.linear.bruhat
    rel: uses
    to: grp.cosets.double-coset
    reason: The theorem lists the double cosets of B in GL_n(F); that they partition the group is the general fact, and that there are exactly n! of them, one for each permutation, is the content.
  - from: grp.linear.bruhat
    rel: generalises
    to: grp.linear.bruhat-gl2
    reason: For n = 2 the two permutations give the two double cosets B and B w B, and the normal form u P_w b becomes the unique factorisation u w b.
  - from: grp.linear.bruhat-gl2
    rel: illuminates
    to: grp.linear.psl2-two-transitive
    reason: B is the stabiliser of a point of the projective line, and a point stabiliser has exactly two double cosets exactly when the action is 2-transitive (Exercise 10).
  - from: grp.linear.bruhat-cell-size
    rel: uses
    to: grp.cosets.double-coset-size
    reason: Proof A is the formula |B g B| = |B|^2 / |B meet g B g^(-1)| with g a permutation matrix.
  - from: grp.linear.bruhat-cell-size
    rel: uses
    to: grp.permutations.inversions
    reason: The exponent of q in the size of the double coset of P_w is the number of inversions of w.
  - from: grp.linear.flag-action
    rel: specialises
    to: grp.actions.transitive-is-coset-action
    reason: The complete flags are a transitive GL_n(F)-set with point stabiliser B, so they are the cosets of B.
  - from: grp.linear.borel-self-normalising
    rel: specialises
    to: grp.sylow.normaliser-self-normalising
    reason: Over F_q the group U is a Sylow p-subgroup, B is its normaliser, and N(B) = B is the general theorem N(N(P)) = N(P) in this case (Exercise 14).
  - from: grp.linear.borel-self-normalising
    rel: uses
    to: grp.sylow.sylow-of-gl
    reason: The count of Sylow p-subgroups as flags needs U to be a Sylow p-subgroup.
  - from: grp.linear.parabolic-subgroups
    rel: generalises
    to: grp.linear.point-stabiliser-structure
    reason: The stabiliser of the point <e_1> is the group P_J with J = {2, ..., n-1}, one of the 2^(n-1) subgroups containing B.
  - from: grp.linear.parabolic-subgroups
    rel: illuminates
    to: grp.permutations.generators-of-sn
    reason: The key step, applied to the subgroup GL_n(F) itself, shows again that every permutation is a product of adjacent transpositions, by removing one inversion at a time.
  - from: grp.linear.monomial-group
    rel: uses
    to: grp.products.wreath-product
    reason: The monomial group is (F^*)^n with S_n permuting the coordinates, which is the wreath product of F^* by S_n in its action on n points.
  - from: grp.linear.false-double-cosets-equal-size
    rel: illuminates
    to: grp.actions.false-double-cosets-have-equal-size
    reason: Under GL_2(F_2) = S_3 the witness here, with double cosets of sizes 2 and 4, is the witness planned there, and GL_2(F_3) adds a double coset whose size does not divide the order of the group.
checks:
  scripts: [checks/borel_and_bruhat.py]
  attack: {date: "2026-12-10", objections: 4, open: 0, note: "Mathematical review and independent SageMath checks of Bruhat cells and determinant-one factors."}
---

# Triangular matrices, flags and the Bruhat decomposition

Throughout, $F$ is a field, $F^\ast$ its group of non-zero elements, $n \ge 1$, and $G = GL_n(F)$. Vectors are columns and a matrix acts on the left; $e_1, \dots, e_n$ is the standard basis of $F^n$, and $e_{ab}$ is the matrix with $1$ in row $a$, column $b$ and $0$ elsewhere. For $a \ne b$, $E_{ab}(c) = I + c\,e_{ab}$ is an elementary transvection ([[grp.linear.transvection]]): multiplying a matrix by $E_{ab}(c)$ on the left adds $c$ times row $b$ to row $a$, and multiplying by it on the right adds $c$ times column $a$ to column $b$. Inside $G$, as in [[grp.linear.triangular-and-diagonal-groups]]:

- $B = B_n(F)$ is the group of invertible upper triangular matrices, called here the *Borel subgroup*;
- $U = U_n(F)$ is the group of upper triangular matrices with $1$ on the diagonal, and $U^- $ the group of lower triangular matrices with $1$ on the diagonal;
- $T = T_n(F)$ is the group of invertible diagonal matrices $\mathrm{diag}(t_1, \dots, t_n)$.

Over $\mathbb{F}_q$, the field with $q$ elements, $q$ is a power of the prime $p$. Write $N_0 = n(n-1)/2$ for the number of places above the diagonal, and $[i]_q = 1 + q + \dots + q^{i-1} = (q^i - 1)/(q - 1)$.

**Double cosets.** For a subgroup $H$ of a group $\Gamma$ and $g \in \Gamma$, the *double coset* of $g$ is $HgH = \lbrace h g h' : h, h' \in H \rbrace$. Two double cosets are equal or disjoint, so the double cosets of $H$ partition $\Gamma$ ([[grp.cosets.double-coset]]). If $H$ is finite, $|HgH| = |H|^2 / |H \cap gHg^{-1}|$ ([[grp.cosets.double-coset-size]]). A subset $X$ of $\Gamma$ with $HXH = X$ is a union of double cosets of $H$; in particular every subgroup of $\Gamma$ that contains $H$ is one, and so is the product $(HgH)(Hg'H) = \lbrace xy : x \in HgH,\ y \in Hg'H \rbrace = HgHg'H$ of two double cosets.

**Permutations.** Permutations compose right to left. For $w \in S_n$ the *permutation matrix* $P_w$ is defined by $P_w e_j = e_{w(j)}$; its entry in row $i$, column $j$ is $1$ if $i = w(j)$ and $0$ otherwise. An *inversion* of $w$ is a pair $i < j$ with $w(i) > w(j)$, and the *length* $\ell(w)$ is the number of inversions of $w$ ([[grp.permutations.inversions]]); it is also the least number of adjacent transpositions with product $w$ ([[grp.permutations.adjacent-length-is-inversions]]), a fact that is not used below. For $1 \le i \le n - 1$ write $s_i$ for the adjacent transposition $(i\ \ i{+}1)$. The identity permutation is $e$, and $w_0$ is the permutation $j \mapsto n + 1 - j$, the only one in which every pair is an inversion, so that $\ell(w_0) = N_0$.

Facts of linear algebra taken as known: a linearly independent list extends to a basis; an invertible matrix carries a subspace to a subspace of the same dimension; the rank of a matrix does not change when it is multiplied on either side by an invertible matrix; a linear map from a space of dimension $j$ whose image has dimension $r$ has a kernel of dimension $j - r$; and a square matrix made of blocks, with zero blocks below the diagonal blocks, is invertible exactly when every diagonal block is, its determinant being the product of theirs.

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-double-cosets-in-gl2-f2-and-gl2-f3 check=attacked,script -->
**The upper triangular matrices inside $GL_2(\mathbb{F}_2)$ and inside $GL_2(\mathbb{F}_3)$.**

In both cases $B$ is the group of invertible upper triangular $2 \times 2$ matrices and $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is the matrix that swaps $e_1$ and $e_2$. The question is what $B$ and $w$ together reach: which matrices have the form $b\,w\,b'$ with $b, b' \in B$?

*Case 1: $GL_2(\mathbb{F}_2)$, of order $6$.* Here $B = \lbrace I, u \rbrace$ with $u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. The four products $b\,w\,b'$ are

$$w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad uw = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}, \qquad wu = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}, \qquad uwu = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}.$$

They are four different matrices, and they are exactly the four matrices of the group that are not upper triangular. So the group is cut into two pieces, $B$ with $2$ elements and $BwB$ with $4$.

*Case 2: $GL_2(\mathbb{F}_3)$, of order $48$.* An upper triangular matrix has two non-zero diagonal entries and any entry above them, so $|B| = 2 \cdot 2 \cdot 3 = 12$. There are $12 \cdot 12 = 144$ products $b\,w\,b'$. Writing $b = \begin{pmatrix} x & y \\ 0 & z \end{pmatrix}$ and $b' = \begin{pmatrix} x' & y' \\ 0 & z' \end{pmatrix}$,

$$b\,w\,b' = \begin{pmatrix} y x' & x z' + y y' \\ z x' & z y' \end{pmatrix},$$

whose lower left entry $z x'$ is not $0$. There are $48 - 12 = 36$ invertible matrices with a non-zero lower left entry. Every one of them occurs: for $\begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ with $\gamma \ne 0$, take $x = x' = 1$, $y = \alpha$, $z = \gamma$, $y' = \delta/\gamma$ and $z' = \beta - \alpha\delta/\gamma$, which is not zero because the determinant $\alpha\delta - \beta\gamma$ is not. A count by the script shows that each occurs exactly $4$ times among the $144$ products. So again there are two pieces: $B$ with $12$ elements and $BwB$ with $36$.

**Prompt.** In both cases the group is the union of $B$ and one more double coset. Describe that double coset without mentioning $w$. Its size is $2|B|$ in Case 1 and $3|B|$ in Case 2: where does the factor come from? In Case 2 each matrix is $b\,w\,b'$ in four ways; how could the left factor $b$ be restricted so that the way is unique? Finally, the pieces have different sizes, and $36$ does not divide $48$. Which familiar property of cosets has been lost?

<details>
<summary>What the two cases share</summary>

The second piece is the set of invertible matrices whose lower left entry is not zero. In geometric terms: a matrix lies in $B$ exactly when it carries the line $\langle e_1 \rangle$ to itself (its first column is a multiple of $e_1$), so the second piece is the set of matrices that move $\langle e_1 \rangle$. That there are only two pieces says that $B$ can carry any line other than $\langle e_1 \rangle$ to any other such line: over $\mathbb{F}_q$ there are $q$ of them, they are permuted transitively by $B$, and this is where the factor $q$ comes from, since the matrices carrying $\langle e_1 \rangle$ to a given line form one left coset of $B$.

The four ways in Case 2 come from the diagonal matrices: $t\,w = w\,t'$ when $t = \mathrm{diag}(a, d)$ and $t' = \mathrm{diag}(d, a)$, so a diagonal factor can be moved from the left of $w$ to the right, and there are $(3 - 1)^2 = 4$ diagonal matrices. If the left factor is taken from $U = \lbrace \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \rbrace$ the expression $u\,w\,b$ is unique ([[grp.linear.bruhat-gl2]]).

Left cosets of $B$ all have $|B|$ elements; double cosets need not have equal sizes, and their sizes need not divide the order of the group ([[grp.linear.false-double-cosets-equal-size]]). For $n \times n$ matrices there are $n!$ double cosets of $B$, one for each permutation matrix, and over $\mathbb{F}_q$ their sizes are $|B|$ times the powers $q^{\ell(w)}$ ([[grp.linear.bruhat]], [[grp.linear.bruhat-cell-size]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.linear.permutation-matrices-and-inversions check=attacked -->
**Lemma (permutation matrices and inversions).** Let $n \ge 1$ and $w, v \in S_n$.

1. $P_w P_v = P_{wv}$, $P_e = I$ and $P_w^{-1} = P_{w^{-1}}$. So $w \mapsto P_w$ is an injective homomorphism $S_n \to GL_n(F)$; its image, the group of permutation matrices, is written $W$.
2. For every $n \times n$ matrix $A$ and all $a, b$: the entry of $P_w A P_w^{-1}$ in row $w(a)$, column $w(b)$ is the entry of $A$ in row $a$, column $b$. In particular $P_w E_{ab}(c) P_w^{-1} = E_{w(a)\,w(b)}(c)$, and $P_w\,\mathrm{diag}(t_1, \dots, t_n)\,P_w^{-1} = \mathrm{diag}(t_{w^{-1}(1)}, \dots, t_{w^{-1}(n)})$.
3. $\ell(w^{-1}) = \ell(w)$.
4. For $1 \le i \le n - 1$: if $w^{-1}(i) < w^{-1}(i+1)$ then $\ell(s_i w) = \ell(w) + 1$, and if $w^{-1}(i) > w^{-1}(i+1)$ then $\ell(s_i w) = \ell(w) - 1$.
5. If $w \ne e$, there is an $i$ with $w^{-1}(i) > w^{-1}(i+1)$.

In words, for 4: in the list $w(1), w(2), \dots, w(n)$, the permutation $s_i w$ is obtained by exchanging the values $i$ and $i + 1$, and this adds an inversion if $i$ stood to the left of $i + 1$ and removes one otherwise.

<!-- unit: kind=definition id=grp.linear.complete-flag check=attacked -->
**Definition (complete flags).** A *complete flag* of $F^n$ is a chain of subspaces

$$\mathcal{W} = (W_1 < W_2 < \dots < W_{n-1}), \qquad \dim W_k = k,$$

to which $W_0 = 0$ and $W_n = F^n$ are added when convenient. The *standard flag* $\mathcal{V}$ has $V_k = \langle e_1, \dots, e_k \rangle$. A basis $v_1, \dots, v_n$ of $F^n$ is *adapted* to $\mathcal{W}$ if $W_k = \langle v_1, \dots, v_k \rangle$ for every $k$. A matrix $g \in GL_n(F)$ carries a complete flag to a complete flag, $g \cdot \mathcal{W} = (gW_1, \dots, gW_{n-1})$, and this is a left action of $GL_n(F)$ on the set of complete flags. If $g$ has columns $v_1, \dots, v_n$, then $g \cdot \mathcal{V}$ is the flag to which $v_1, \dots, v_n$ is adapted.

For $n = 2$ a complete flag is a single line $W_1$, that is, a point of the projective line $P^1(F)$. For $n = 3$ it is a point of the projective plane together with a line through it.

<!-- unit: kind=theorem id=grp.linear.borel-subgroup check=attacked -->
**Theorem (the Borel subgroup).** Let $n \ge 1$.

1. $B$ is the stabiliser of the standard flag: for $g \in GL_n(F)$, $g \in B$ if and only if $gV_k = V_k$ for every $k$, and if and only if $gV_k \subseteq V_k$ for every $k$.
2. $U$ is a normal subgroup of $B$, and $B$ is the internal semidirect product of $U$ by $T$: every $b \in B$ is $ut$ for exactly one $u \in U$ and one $t \in T$ ([[grp.linear.unitriangular-normal-in-triangular]]). An element $b \in B$ lies in $U$ exactly when $(b - I)V_k \subseteq V_{k-1}$ for every $k \ge 1$.
3. Over $\mathbb{F}_q$: $|U| = q^{N_0}$, $|T| = (q-1)^n$ and $|B| = (q - 1)^n q^{N_0}$, where $N_0 = n(n-1)/2$.

<!-- unit: kind=theorem id=grp.linear.flag-action check=attacked -->
**Theorem (the action on complete flags).** Let $n \ge 1$.

1. $GL_n(F)$ acts transitively on the complete flags of $F^n$, and so does $SL_n(F)$.
2. The stabiliser of the flag $g \cdot \mathcal{V}$ is $gBg^{-1}$, and $gB \mapsto g \cdot \mathcal{V}$ is a bijection from the left cosets of $B$ to the complete flags that commutes with the action of $GL_n(F)$.
3. Over $\mathbb{F}_q$ the number of complete flags of $\mathbb{F}_q^n$ is

$$[GL_n(\mathbb{F}_q) : B] = \prod_{i=1}^{n} [i]_q = \prod_{i=1}^{n} \frac{q^i - 1}{q - 1} = (1 + q)(1 + q + q^2) \cdots (1 + q + \dots + q^{n-1}).$$

<!-- unit: kind=theorem id=grp.linear.monomial-group check=attacked -->
**Theorem (the monomial group).** A matrix is *monomial* if it has exactly one non-zero entry in each row and exactly one in each column. Let $N$ be the set of monomial matrices in $GL_n(F)$, and $W$ the group of permutation matrices.

1. $N$ is a subgroup of $GL_n(F)$, $T \trianglelefteq N$, and $N$ is the internal semidirect product of $T$ by $W$: every monomial matrix is $t P_w$ for exactly one $t \in T$ and one $w \in S_n$. Conjugation by $P_w$ permutes the diagonal entries as in statement 2 of [[grp.linear.permutation-matrices-and-inversions]], so $N$ is isomorphic to the semidirect product of $(F^\ast)^n$ by $S_n$ in which $S_n$ permutes the coordinates, that is, to the wreath product of $F^\ast$ by $S_n$ acting on $\lbrace 1, \dots, n \rbrace$ ([[grp.products.wreath-product]]). Over $\mathbb{F}_q$, $|N| = (q-1)^n\, n!$.
2. $N \cap B = T$.
3. If $F$ has at least three elements, then $N$ is the normaliser of $T$ in $GL_n(F)$.

The hypothesis in 3 cannot be dropped ([[grp.linear.false-normaliser-of-torus-over-f2]]).

<!-- unit: kind=theorem id=grp.linear.bruhat-gl2 check=attacked -->
**Theorem (the Bruhat decomposition of $GL_2(F)$).** Let $w = P_{s_1} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and let $B$, $U$ be the triangular and unitriangular subgroups of $GL_2(F)$.

1. $GL_2(F)$ is the disjoint union of $B$ and $BwB$.
2. $BwB$ is the set of matrices in $GL_2(F)$ whose lower left entry is not $0$.
3. Every element of $BwB$ is $u\,w\,b$ for exactly one $u \in U$ and exactly one $b \in B$: if $g = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ with $\gamma \ne 0$ and $\Delta = \alpha\delta - \beta\gamma$, then

$$g = \begin{pmatrix} 1 & \alpha/\gamma \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} \gamma & \delta \\ 0 & -\Delta/\gamma \end{pmatrix}.$$

4. Over $\mathbb{F}_q$: $|B| = q(q-1)^2$ and $|BwB| = q\,|B| = q^2(q-1)^2$.

<!-- unit: kind=theorem id=grp.linear.bruhat check=attacked -->
**Theorem (the Bruhat decomposition of $GL_n(F)$).** Let $n \ge 1$.

1. $GL_n(F)$ is the disjoint union of the double cosets $BP_wB$, one for each $w \in S_n$:

$$GL_n(F) = \bigsqcup_{w \in S_n} B P_w B.$$

So every invertible matrix is $b\,P_w\,b'$ with $b, b' \in B$, the permutation $w$ is determined by the matrix, and $B$ has exactly $n!$ double cosets in $GL_n(F)$, whatever the field.

2. *Reading off $w$.* For $g \in GL_n(F)$, $1 \le i \le n$ and $0 \le j \le n$, let $r_g(i, j)$ be the rank of the block of $g$ formed by rows $i, i+1, \dots, n$ and columns $1, \dots, j$ (so $r_g(i, 0) = 0$). If $g \in BP_wB$ then $r_g(i, j)$ is the number of $k \le j$ with $w(k) \ge i$, and for $1 \le j \le n$

$$w(j) = \max \lbrace i : r_g(i, j) > r_g(i, j - 1) \rbrace.$$

Two matrices lie in the same double coset if and only if they have the same numbers $r(i, j)$.

3. *In terms of flags.* If $g \in BP_wB$ then $\dim(V_i \cap gV_j)$ is the number of $k \le j$ with $w(k) \le i$, for all $0 \le i, j \le n$. For any two complete flags $\mathcal{V}', \mathcal{W}'$ there are a basis $v_1, \dots, v_n$ of $F^n$ and exactly one $\sigma \in S_n$ with

$$V'_i = \langle v_1, \dots, v_i \rangle \quad \text{and} \quad W'_j = \langle v_{\sigma(1)}, \dots, v_{\sigma(j)} \rangle \qquad \text{for all } i, j,$$

and the orbits of $GL_n(F)$ on ordered pairs of complete flags are in bijection with $S_n$ by $(\mathcal{V}', \mathcal{W}') \mapsto \sigma$.

The double coset $BP_wB$ is called the *cell* of $w$ and written $C(w)$. So $C(e) = B$; the cell $C(w_0)$ of the longest permutation is called the *big cell*.

<!-- unit: kind=theorem id=grp.linear.bruhat-normal-form check=attacked -->
**Theorem (a normal form inside each cell).** For $w \in S_n$ let

$$U_w = U \cap P_w U^- P_w^{-1} = \lbrace u \in U : u_{kl} = 0 \text{ for all } k < l \text{ with } w^{-1}(k) < w^{-1}(l) \rbrace.$$

1. $U_w$ is a subgroup of $U$. Its elements are the unitriangular matrices whose entry in place $(k, l)$, $k < l$, may be non-zero only if the value $k$ stands to the right of the value $l$ in the list $w(1), \dots, w(n)$. There are $\ell(w)$ such places, so over $\mathbb{F}_q$, $|U_w| = q^{\ell(w)}$.
2. Every element of $C(w) = BP_wB$ is $u\,P_w\,b$ for exactly one $u \in U_w$ and exactly one $b \in B$.

So $U_e = \lbrace I \rbrace$, $U_{w_0} = U$, and for $n = 2$ this is statement 3 of [[grp.linear.bruhat-gl2]].

<!-- unit: kind=theorem id=grp.linear.bruhat-cell-size check=attacked -->
**Theorem (the sizes of the cells).** Let $w \in S_n$.

1. $B \cap P_w B P_w^{-1}$ is the set of $b \in B$ with $b_{kl} = 0$ for all $k < l$ with $w^{-1}(k) > w^{-1}(l)$. It contains $T$.
2. Over $\mathbb{F}_q$: $|B \cap P_w B P_w^{-1}| = (q-1)^n q^{N_0 - \ell(w)}$ and

$$|B P_w B| = q^{\ell(w)}\,|B|.$$

3. Hence, for every prime power $q$,

$$\sum_{w \in S_n} q^{\ell(w)} = \prod_{i=1}^{n} (1 + q + \dots + q^{i-1}),$$

the number of complete flags of $\mathbb{F}_q^n$; and the same holds as an identity of polynomials in a variable $q$.

<!-- unit: kind=theorem id=grp.linear.bn-pair-of-gl check=attacked -->
**Theorem (multiplying a cell by the cell of an adjacent transposition).** Let $n \ge 2$, $1 \le i \le n - 1$, $s = s_i$ and $w \in S_n$.

1. If $w^{-1}(i) < w^{-1}(i+1)$, that is, if $\ell(sw) = \ell(w) + 1$, then $P_s B P_w \subseteq B P_{sw} B$, and so $C(s)\,C(w) = C(sw)$.
2. If $w^{-1}(i) > w^{-1}(i+1)$, that is, if $\ell(sw) = \ell(w) - 1$, then $P_s B P_w \subseteq C(sw) \cup C(w)$ and $P_s B P_w$ meets both cells: $P_s P_w \in C(sw)$ and $P_s E_{i\,i+1}(1) P_w \in C(w)$. So $C(s)\,C(w) = C(sw) \cup C(w)$.
3. $C(s)\,C(s) = B \cup C(s)$, and $B \cup C(s)$ is a subgroup of $GL_n(F)$.
4. $B$ and $N$ generate $GL_n(F)$; $B \cap N = T$ is normal in $N$; $N/T \cong S_n$ is generated by the images of $P_{s_1}, \dots, P_{s_{n-1}}$, which have order $2$; and $P_s B P_s \ne B$.

Statements 1, 2 and 4 together say that $(B, N)$ is a *BN-pair* (or *Tits system*) in $GL_n(F)$ with *Weyl group* $N/T \cong S_n$. The name is recorded for reference; nothing below uses the general theory.

<!-- unit: kind=theorem id=grp.linear.borel-self-normalising check=attacked -->
**Theorem ($U$ and $B$ determine the flag; $B$ is its own normaliser).** Let $n \ge 1$ and $G = GL_n(F)$.

1. A subspace $X$ of $F^n$ satisfies $uX = X$ for every $u \in U$ if and only if $X = V_k$ for some $0 \le k \le n$. So the standard flag is the only complete flag fixed by $U$, and the only one fixed by $B$.
2. $N_G(U) = B$ and $N_G(B) = B$.
3. Over $\mathbb{F}_q$, with $q$ a power of the prime $p$: $U$ is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_q)$, that is, a subgroup whose order is the largest power of $p$ dividing the order of the group ([[grp.sylow.sylow-subgroup]]); each Sylow $p$-subgroup fixes exactly one complete flag, and this is a bijection from the Sylow $p$-subgroups to the complete flags. Their number is $\prod_{i=1}^{n} [i]_q$, which is congruent to $1$ modulo $p$.

<!-- unit: kind=theorem id=grp.linear.parabolic-subgroups check=attacked -->
**Theorem (the subgroups containing $B$).** Let $n \ge 1$ and $G = GL_n(F)$. For a subset $J$ of $\lbrace 1, \dots, n-1 \rbrace$ let

$$P_J = \lbrace g \in G : gV_k = V_k \text{ for every } k \in \lbrace 1, \dots, n - 1 \rbrace \text{ with } k \notin J \rbrace,$$

and let $W_J$ be the subgroup of $S_n$ generated by the $s_i$ with $i \in J$.

1. $P_J$ is a subgroup of $G$ containing $B$; $P_\emptyset = B$ and $P_{\lbrace 1, \dots, n-1 \rbrace} = G$. For $1 \le i \le n-1$: $P_{s_i} \in P_J$ if and only if $i \in J$.
2. $P_J = \bigcup_{w \in W_J} BP_wB$.
3. Every subgroup $H$ of $G$ with $B \le H$ is $P_J$ for exactly one $J$, namely $J = \lbrace i : P_{s_i} \in H \rbrace$. So exactly $2^{n-1}$ subgroups of $G$ contain $B$, and $P_J \le P_K$ if and only if $J \subseteq K$.
4. $B$ is a maximal subgroup of $G$ if and only if $n = 2$. For $n \ge 2$ the maximal subgroups of $G$ containing $B$ are the $n - 1$ groups $P_J$ with $J = \lbrace 1, \dots, n-1 \rbrace \setminus \lbrace k \rbrace$, the stabilisers of the single subspaces $V_k$.
5. *Block form and order.* Let $k_1 < \dots < k_r$ be the elements of $\lbrace 1, \dots, n-1 \rbrace$ not in $J$, and put $k_0=0$, $k_{r+1}=n$ and $m_a=k_a-k_{a-1}$ for $1 \le a \le r+1$. If there are no cuts, this gives a single block of size $n$. Then $P_J$ is the group of invertible matrices that are block upper triangular with diagonal blocks of sizes $m_1, \dots, m_{r+1}$, and over $\mathbb{F}_q$

$$|P_J| = q^{\sum_{a < b} m_a m_b} \prod_{a=1}^{r+1} |GL_{m_a}(\mathbb{F}_q)| = |B| \sum_{w \in W_J} q^{\ell(w)}.$$

The groups $P_J$ are called the *standard parabolic subgroups* of $GL_n(F)$.

## Proofs

<!-- unit: kind=proof id=grp.linear.permutation-matrices-and-inversions.proof-swap-two-adjacent-values of=grp.linear.permutation-matrices-and-inversions check=attacked -->
**Proof of the lemma on permutation matrices and inversions.**

*Idea.* Statements 1 and 2 are read off from $P_w e_j = e_{w(j)}$. For statement 4, exchanging entries in neighbouring positions changes the inversion count by one. The contributions from all other positions balance in pairs.

*1.* For every $j$, $P_w P_v e_j = P_w e_{v(j)} = e_{w(v(j))} = P_{wv} e_j$, so $P_w P_v = P_{wv}$. $P_e$ fixes every $e_j$, so $P_e = I$, and then $P_w P_{w^{-1}} = P_e = I$. If $P_w = I$ then $e_{w(j)} = e_j$ for every $j$, so $w = e$: the homomorphism is injective.

*2.* The entry of $A$ in row $a$, column $b$ is the coefficient $A_{ab}$ in $A e_b = \sum_a A_{ab} e_a$. Now $P_w A P_w^{-1} e_{w(b)} = P_w A e_b = \sum_a A_{ab}\, e_{w(a)}$, so the entry of $P_w A P_w^{-1}$ in row $w(a)$, column $w(b)$ is $A_{ab}$. Applied to $A = I + c\,e_{ab}$ this gives $I + c\,e_{w(a) w(b)}$. Applied to $A = \mathrm{diag}(t_1, \dots, t_n)$ it gives a diagonal matrix whose entry in place $(w(a), w(a))$ is $t_a$, that is, whose entry in place $(k, k)$ is $t_{w^{-1}(k)}$.

*3.* If $i < j$ and $w(i) > w(j)$, put $k = w(j)$ and $l = w(i)$: then $k < l$ and $w^{-1}(k) = j > i = w^{-1}(l)$, so $(k, l)$ is an inversion of $w^{-1}$. This map from the inversions of $w$ to those of $w^{-1}$ has an inverse, given by the same rule applied to $w^{-1}$. So the two sets have the same size.

*4.* Put $v = w^{-1}$, so that $(s_i w)^{-1} = v s_i$ and, by 3, $\ell(s_i w) = \ell(v s_i)$ and $\ell(w) = \ell(v)$. The permutation $v s_i$ takes the values $v(i+1)$ at $i$ and $v(i)$ at $i + 1$, and agrees with $v$ elsewhere. Compare the inversions of $v$ and of $v s_i$ pair by pair. A pair of positions disjoint from $\lbrace i, i+1 \rbrace$ is an inversion of both or of neither. For a position $k < i$, the two pairs $(k, i)$ and $(k, i+1)$ carry the values $v(i), v(i+1)$ in one order for $v$ and in the other for $v s_i$, so the number of inversions among these two pairs is the same for $v$ and $v s_i$; likewise for $k > i + 1$. The pair $(i, i+1)$ is an inversion of $v s_i$ exactly when $v(i+1) > v(i)$, that is, exactly when it is not an inversion of $v$. So $\ell(v s_i) = \ell(v) + 1$ if $v(i) < v(i+1)$ and $\ell(v s_i) = \ell(v) - 1$ if $v(i) > v(i+1)$.

*5.* If $w^{-1}(i) < w^{-1}(i+1)$ for every $i$, then $w^{-1}$ is a strictly increasing map from $\lbrace 1, \dots, n \rbrace$ to itself, hence the identity, and $w = e$. $\blacksquare$

*Uses.* [[grp.permutations.inversions]] (the definition).
*Packaging.* Direct; 5 by contraposition.

<!-- unit: kind=proof id=grp.linear.borel-subgroup.proof-read-the-columns-against-the-flag of=grp.linear.borel-subgroup check=attacked -->
**Proof of the theorem on the Borel subgroup.**

*Idea.* Column $k$ of a matrix is the image of $e_k$. Saying that $e_k$ goes into $V_k$ for every $k$ is saying that the matrix is upper triangular.

*1.* Let $g \in GL_n(F)$. The subspace $V_k$ is spanned by $e_1, \dots, e_k$, so $gV_k \subseteq V_k$ for every $k$ if and only if $ge_k \in V_k$ for every $k$: one direction because $e_k \in V_k$, the other because $ge_c \in V_c \subseteq V_k$ for $c \le k$. Now $ge_k$ is column $k$ of $g$, and it lies in $V_k$ exactly when its entries in rows $k+1, \dots, n$ are $0$. So $gV_k \subseteq V_k$ for every $k$ if and only if $g$ is upper triangular. Since $g$ is invertible, $gV_k$ has dimension $k$, so $gV_k \subseteq V_k$ forces $gV_k = V_k$.

*2.* The first sentence is statements 1 and 2 of [[grp.linear.unitriangular-normal-in-triangular]]. For the second, let $b \in B$. Column $k$ of $b$ is $be_k = b_{kk} e_k + x$ with $x \in V_{k-1}$, so $(b - I)e_k = (b_{kk} - 1)e_k + x$ lies in $V_{k-1}$ exactly when $b_{kk} = 1$. Since $(b - I)V_{k-1} \subseteq V_{k-1}$ in any case, $(b - I)V_k \subseteq V_{k-1}$ for every $k$ exactly when every diagonal entry of $b$ is $1$.

*3.* An element of $U$ is given by its $N_0$ entries above the diagonal, which are arbitrary; an element of $T$ by $n$ non-zero diagonal entries; and by 2, $|B| = |U|\,|T|$. $\blacksquare$

*Uses.* [[grp.linear.triangular-and-diagonal-groups]], [[grp.linear.unitriangular-normal-in-triangular]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.flag-action.proof-adapt-a-basis-to-the-flag of=grp.linear.flag-action check=attacked -->
**Proof A of the theorem on flags: adapt a basis, then divide the order of the group by the order of $B$.**

*Idea.* Every flag has an adapted basis, and the matrix with that basis as its columns carries the standard flag to it. The number of flags is then an index.

*1.* Let $\mathcal{W}$ be a complete flag. For each $k$ from $1$ to $n$ choose $v_k \in W_k$ with $v_k \notin W_{k-1}$; this is possible because $\dim W_k > \dim W_{k-1}$. By induction on $k$, $v_1, \dots, v_k$ is a basis of $W_k$: they are $k$ vectors of the $k$-dimensional space $W_k$, and $v_k$ is not in the span $W_{k-1}$ of the earlier ones, so they are independent. So $v_1, \dots, v_n$ is a basis of $F^n$ adapted to $\mathcal{W}$. Let $g$ be the matrix with columns $v_1, \dots, v_n$; it is invertible ([[grp.linear.regular-action-on-bases]]), and $gV_k = \langle ge_1, \dots, ge_k \rangle = \langle v_1, \dots, v_k \rangle = W_k$. So $g \cdot \mathcal{V} = \mathcal{W}$, and every flag is in the orbit of $\mathcal{V}$. Replacing $v_1$ by $(\det g)^{-1} v_1$ changes no $W_k$ and divides the determinant by $\det g$; so $g$ may be taken in $SL_n(F)$.

*2.* By statement 1 of [[grp.linear.borel-subgroup]] the stabiliser of $\mathcal{V}$ is $B$. An element $h$ fixes $g \cdot \mathcal{V}$ if and only if $g^{-1}hg$ fixes $\mathcal{V}$, that is, if and only if $h \in gBg^{-1}$ ([[grp.actions.stabilisers-conjugate]]). For a transitive action, $gB \mapsto g \cdot \mathcal{V}$ is a well-defined bijection from the cosets of the stabiliser $B$ to the set acted on, and it commutes with the action ([[grp.actions.transitive-is-coset-action]]).

*3.* By 2 and [[grp.actions.orbit-stabiliser]] the number of flags is $|GL_n(\mathbb{F}_q)|/|B|$. By [[grp.linear.order-of-gl]],

$$|GL_n(\mathbb{F}_q)| = \prod_{i=0}^{n-1} (q^n - q^i) = \prod_{i=0}^{n-1} q^i (q^{n-i} - 1) = q^{N_0} \prod_{i=1}^{n} (q^i - 1),$$

since $0 + 1 + \dots + (n-1) = N_0$. Dividing by $|B| = (q-1)^n q^{N_0}$ gives $\prod_{i=1}^n (q^i - 1)/(q - 1)$. $\blacksquare$

*Uses.* [[grp.linear.borel-subgroup]], [[grp.linear.regular-action-on-bases]], [[grp.actions.stabilisers-conjugate]], [[grp.actions.transitive-is-coset-action]], [[grp.actions.orbit-stabiliser]], [[grp.linear.order-of-gl]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.flag-action.proof-choose-the-subspaces-one-at-a-time of=grp.linear.flag-action check=attacked -->
**Proof B of statement 3: choose the subspaces one at a time.**

*Idea.* Build a flag from the bottom. Once $W_{k-1}$ is chosen, count the subspaces $W_k$ of the next dimension that contain it, and multiply.

Fix a subspace $W_{k-1}$ of $\mathbb{F}_q^n$ of dimension $k - 1$, where $1 \le k \le n$. Every subspace $W_k \supset W_{k-1}$ of dimension $k$ is $W_{k-1} + \langle v \rangle$ for a vector $v \notin W_{k-1}$, and conversely each of the $q^n - q^{k-1}$ vectors $v \notin W_{k-1}$ gives such a subspace. A given $W_k$ arises from exactly the vectors of $W_k$ outside $W_{k-1}$, of which there are $q^k - q^{k-1}$. So the number of choices for $W_k$ is

$$\frac{q^n - q^{k-1}}{q^k - q^{k-1}} = \frac{q^{n-k+1} - 1}{q - 1} = [n - k + 1]_q,$$

whatever $W_{k-1}$ was. Choosing $W_1, W_2, \dots, W_{n-1}$ in turn, the number of complete flags is $[n]_q [n-1]_q \cdots [2]_q$, which is $\prod_{i=1}^n [i]_q$ because $[1]_q = 1$. $\blacksquare$

*Uses.* Nothing beyond the number $q^k$ of vectors in a $k$-dimensional space over $\mathbb{F}_q$; compare [[grp.linear.counting-subspaces]].
*Packaging.* Direct count by successive choices.

**Comparing the two proofs.** Proof A counts the flags as an orbit, so it needs the order of $GL_n(\mathbb{F}_q)$ and the order of $B$; Proof B never mentions a group. Read together they give a third proof of the order of $GL_n(\mathbb{F}_q)$: it is the number of flags times $|B|$. Proof B shows where each factor $[i]_q$ comes from (it is the number of points of a projective space of dimension $i - 1$), which Proof A hides in a quotient of two products. Proof A is the one that generalises: the same division gives the number of partial flags, as the index of a group $P_J$ of [[grp.linear.parabolic-subgroups]].

<!-- unit: kind=proof id=grp.linear.monomial-group.proof-permute-the-eigenlines-of-the-diagonal-group of=grp.linear.monomial-group check=attacked -->
**Proof of the theorem on the monomial group.**

*Idea.* A monomial matrix sends each $e_j$ to a multiple of some $e_{w(j)}$, so it is a diagonal matrix times a permutation matrix. For the normaliser: when $F$ has at least three elements, the lines $\langle e_1 \rangle, \dots, \langle e_n \rangle$ are the only lines carried to themselves by every diagonal matrix, so anything that normalises $T$ must permute these $n$ lines.

*1.* Let $g$ be an invertible monomial matrix. For each $j$ let $w(j)$ be the row of the non-zero entry $d_j$ of column $j$. Each row contains exactly one non-zero entry, so $w$ is a bijection of $\lbrace 1, \dots, n \rbrace$. Then $ge_j = d_j e_{w(j)} = P_w\,\mathrm{diag}(d_1, \dots, d_n)\,e_j$ for every $j$, so $g = P_w d$ with $d = \mathrm{diag}(d_1, \dots, d_n) \in T$, and $g = (P_w d P_w^{-1}) P_w = t P_w$ with $t = P_w d P_w^{-1} \in T$ by statement 2 of [[grp.linear.permutation-matrices-and-inversions]]. Conversely every $tP_w$ is monomial and invertible. So $N = TW$ as a set.

$N$ is a subgroup: $I \in N$; $(tP_w)(t'P_v) = t\,(P_w t' P_w^{-1})\,P_{wv}$ lies in $TW$; and $(tP_w)^{-1} = (P_w^{-1} t^{-1} P_w) P_{w^{-1}}$ lies in $TW$. $T$ is normal in $N$, because $T$ is abelian and $P_w T P_w^{-1} = T$. A permutation matrix that is diagonal is $I$, so $T \cap W = \lbrace I \rbrace$. By [[grp.products.internal-semidirect-product]], $N$ is the internal semidirect product of $T$ by $W$, and the expression $tP_w$ is unique. Under $T \cong (F^\ast)^n$ and $W \cong S_n$ the action of $W$ on $T$ by conjugation is $w \cdot (t_1, \dots, t_n) = (t_{w^{-1}(1)}, \dots, t_{w^{-1}(n)})$, which is the action of $S_n$ on the functions from $\lbrace 1, \dots, n \rbrace$ to $F^\ast$ by permuting the coordinates; the semidirect product for this action is the wreath product named. Over $\mathbb{F}_q$, $|N| = |T|\,|W| = (q-1)^n n!$.

*2.* Let $g \in N \cap B$. Being invertible and upper triangular, $g$ has non-zero diagonal entries. Each row of $g$ has only one non-zero entry, which must therefore be the diagonal one. So $g$ is diagonal. Conversely $T \subseteq N \cap B$.

*3.* Let $F$ have at least three elements. First, a non-zero vector $v$ with $tv \in \langle v \rangle$ for every $t \in T$ is a multiple of some $e_i$. Suppose not: then $v$ has two non-zero coordinates, $v_i$ and $v_k$ with $i \ne k$. Choose $a \in F^\ast$ with $a \ne 1$, which exists because $F^\ast$ has at least two elements, and let $t \in T$ have $a$ in place $i$ and $1$ elsewhere on the diagonal. If $tv = \lambda v$, coordinate $k$ gives $\lambda = 1$ and coordinate $i$ gives $a = \lambda$; this contradicts $a \ne 1$. So the lines fixed by every element of $T$ are exactly $\langle e_1 \rangle, \dots, \langle e_n \rangle$.

Now let $g \in GL_n(F)$ with $gTg^{-1} = T$. For each $j$ and each $t \in T$, $t\,(g e_j) = g\,(g^{-1} t g)\,e_j$, and $g^{-1}tg \in T$ multiplies $e_j$ by a scalar; so $t$ carries the line $\langle ge_j \rangle$ to itself. By the first step $ge_j$ is a multiple of some $e_{w(j)}$. So every column of $g$ has exactly one non-zero entry; as $g$ is invertible, no row is zero and no two columns are proportional, so the $n$ non-zero entries lie in $n$ different rows, and $g$ is monomial. Conversely $N$ normalises $T$ by 1. $\blacksquare$

*Uses.* [[grp.linear.permutation-matrices-and-inversions]], [[grp.products.internal-semidirect-product]], [[grp.products.wreath-product]], [[grp.cosets.normaliser]].
*Packaging.* Direct; the first step of 3 by contradiction.

<!-- unit: kind=proof id=grp.linear.bruhat-gl2.proof-solve-for-the-factors of=grp.linear.bruhat-gl2 check=attacked -->
**Proof A of the decomposition of $GL_2(F)$: solve for the factors.**

*Idea.* Multiply out $u\,w\,b$ with unknown entries and compare with a given matrix. The equations have exactly one solution when the lower left entry is not zero, and none otherwise.

Let $u = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$ and $b = \begin{pmatrix} p & r \\ 0 & s \end{pmatrix}$ with $p, s \ne 0$. Then

$$w\,b = \begin{pmatrix} 0 & s \\ p & r \end{pmatrix}, \qquad u\,w\,b = \begin{pmatrix} xp & s + xr \\ p & r \end{pmatrix}.$$

Let $g = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix} \in GL_2(F)$. The equation $u\,w\,b = g$ says $p = \gamma$, $r = \delta$, $xp = \alpha$ and $s + xr = \beta$. Since $p \ne 0$ is required, there is no solution if $\gamma = 0$. If $\gamma \ne 0$ the equations force $p = \gamma$, $r = \delta$, $x = \alpha/\gamma$ and $s = \beta - \alpha\delta/\gamma = -\Delta/\gamma$, which is not zero because $\Delta = \det g \ne 0$; so there is exactly one solution, the one displayed in statement 3.

So $UwB$ is the set of invertible matrices with $\gamma \ne 0$, each written uniquely. Since $B = TU = UT$ and $t\,w = w\,(w^{-1} t w)$ with $w^{-1}tw \in T$ for $t \in T$, $BwB = U\,T\,w\,B = U\,w\,(w^{-1}Tw)\,B = UwB$. This proves 2 and 3. The matrices with $\gamma = 0$ are the upper triangular ones, so $GL_2(F)$ is the disjoint union of $B$ and $BwB$, which is 1. Over $\mathbb{F}_q$, $|B| = (q-1)^2 q$ by [[grp.linear.borel-subgroup]], and $|BwB| = |U|\,|B| = q\,|B|$ by the uniqueness in 3. $\blacksquare$

*Uses.* [[grp.linear.borel-subgroup]], [[grp.linear.unitriangular-normal-in-triangular]] (for $B = UT$).
*Packaging.* Direct computation.

<!-- unit: kind=proof id=grp.linear.bruhat-gl2.proof-two-orbits-on-pairs-of-points of=grp.linear.bruhat-gl2 check=attacked -->
**Proof B: $B$ fixes one point of the projective line and moves the others transitively.**

*Idea.* $B$ is the stabiliser of the line $\langle e_1 \rangle$. A matrix either fixes that line or moves it to another one, and $U$ alone carries $\langle e_2 \rangle$ to every other line, each in exactly one way.

$GL_2(F)$ acts on the lines through $0$ in $F^2$, and $g \cdot \langle e_1 \rangle$ is the line spanned by the first column of $g$. So $g$ fixes $\langle e_1 \rangle$ if and only if its lower left entry is $0$: the stabiliser of $\langle e_1 \rangle$ is $B$ (in the notation of [[grp.linear.stabilisers-on-the-line]], $\langle e_1 \rangle$ is the point $\infty$).

A line other than $\langle e_1 \rangle$ is spanned by a vector with non-zero second coordinate, so it is $\langle (z, 1) \rangle$ for exactly one $z \in F$. The matrix $u_z = \begin{pmatrix} 1 & z \\ 0 & 1 \end{pmatrix}$ sends $e_2$ to $(z, 1)$, and $w e_1 = e_2$; so $u_z w \cdot \langle e_1 \rangle = \langle (z, 1) \rangle$.

Let $g \in GL_2(F)$ with first column $(\alpha, \gamma)$, $\gamma \ne 0$. Then $g \cdot \langle e_1 \rangle \ne \langle e_1 \rangle$, so $g \cdot \langle e_1 \rangle = \langle (z, 1) \rangle = u_z w \cdot \langle e_1 \rangle$ for exactly one $z$, namely $z = \alpha/\gamma$. Hence $(u_z w)^{-1} g$ fixes $\langle e_1 \rangle$, that is, $g = u_z\,w\,b$ with $b \in B$. If also $g = u_{z'}\,w\,b'$, then $g \cdot \langle e_1 \rangle = u_{z'} w \cdot \langle e_1 \rangle = \langle (z', 1) \rangle$, so $z' = z$, and then $b' = (u_z w)^{-1} g = b$. So every matrix with non-zero lower left entry is $u\,w\,b$ in exactly one way; conversely every element $b_1 w b_2$ of $BwB$ moves $\langle e_1 \rangle$, because $w b_2 \cdot \langle e_1 \rangle = \langle e_2 \rangle$ and $b_1$ fixes $\langle e_1 \rangle$, hence does not carry $\langle e_2 \rangle$ to it. This gives 1, 2 and the uniqueness in 3. Over $\mathbb{F}_q$ there are $q$ values of $z$, so $|BwB| = q|B|$. $\blacksquare$

*Uses.* [[grp.linear.stabilisers-on-the-line]] (only as the name of the stabiliser; the fact is proved above).
*Packaging.* Direct.

**Comparing the two proofs.** Proof A is a computation with four unknowns and gives the factors by formula. Proof B explains each feature of the answer: the condition $\gamma \ne 0$ says that the point $\langle e_1 \rangle$ is moved; there are two double cosets because the stabiliser of a point has two orbits on points, the point itself and all the others; the parameter $x = \alpha/\gamma$ of the factor $u$ is the point to which $\langle e_1 \rangle$ is sent; and the factor $q$ in $|BwB|$ is the number of other points. Proof B is the one that grows into the proof of the general theorem by pairs of flags; Proof A grows into the reduction algorithm.

<!-- unit: kind=proof id=grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots of=grp.linear.bruhat check=attacked -->
**Proof A of the Bruhat decomposition, first half (every matrix lies in some $BP_wB$): reduce by the operations that $B$ allows.**

*Idea.* Multiplying on the left by elements of $B$ adds multiples of lower rows to higher rows; multiplying on the right adds multiples of earlier columns to later columns. Row swaps are not allowed. So in each column take as pivot the lowest non-zero entry, clear everything above it and everything to its right, and go on to the next column. The pivots end up in the pattern of a permutation matrix.

Let $g \in GL_n(F)$. The following procedure treats the columns $j = 1, \dots, n$ in order, changing a matrix $m$ that starts as $g$. Before step $j$ the matrix $m$ has this property, called $(\ast_j)$: there are distinct rows $w(1), \dots, w(j-1)$ such that, for each $k < j$, the entry of $m$ in place $(w(k), k)$ is non-zero and is the only non-zero entry both of column $k$ and of row $w(k)$. Property $(\ast_1)$ says nothing, so it holds at the start.

*Step $j$.* Column $j$ of $m$ is not zero, since $m$ is invertible. By $(\ast_j)$ its entries in rows $w(1), \dots, w(j-1)$ are zero. Let $w(j)$ be the largest row index $i$ with $m_{ij} \ne 0$; so $w(j) \notin \lbrace w(1), \dots, w(j-1) \rbrace$.

(a) For each $i < w(j)$ with $m_{ij} \ne 0$, multiply $m$ on the left by $E_{i\,w(j)}(-m_{ij}/m_{w(j)j})$: this adds a multiple of row $w(j)$ to row $i$ and makes the entry in place $(i, j)$ zero. Row $w(j)$ has zeros in columns $1, \dots, j-1$, because the only non-zero entry of column $k < j$ is in row $w(k) \ne w(j)$. So the operation changes nothing in columns $1, \dots, j - 1$. The rows $i$ that are changed are not among $w(1), \dots, w(j-1)$, because those rows have a zero in column $j$. After (a), the entry in place $(w(j), j)$ is the only non-zero entry of column $j$.

(b) For each $l > j$ with $m_{w(j)l} \ne 0$, multiply $m$ on the right by $E_{jl}(-m_{w(j)l}/m_{w(j)j})$: this adds a multiple of column $j$ to column $l$. Column $j$ is zero outside row $w(j)$, so only the entry in place $(w(j), l)$ changes, and it becomes zero. After (b), row $w(j)$ has its only non-zero entry in column $j$, and nothing else has changed. So $(\ast_{j+1})$ holds.

After step $n$ the matrix $m$ has exactly one non-zero entry $d_j$ in each column $j$, in row $w(j)$, and $w$ is a permutation of $\lbrace 1, \dots, n \rbrace$. As in the proof of [[grp.linear.monomial-group]], $m = P_w d$ with $d = \mathrm{diag}(d_1, \dots, d_n)$.

Every matrix used in (a) is $E_{ik}(c)$ with $i < k$, and so is every matrix used in (b); all lie in $U$. So $m = u_1 g u_2$ with $u_1, u_2 \in U$, and

$$g = u_1^{-1}\,P_w\,(d\,u_2^{-1}) \in B P_w B. \qquad \blacksquare$$

*Uses.* [[grp.linear.transvection]] (the effect of $E_{ab}(c)$ on rows and columns), [[grp.linear.monomial-group]] (a monomial matrix is $P_w d$).
*Packaging.* An algorithm with an invariant; induction on the column index.

<!-- unit: kind=proof id=grp.linear.bruhat.proof-ranks-of-corner-submatrices of=grp.linear.bruhat check=attacked -->
**Proof A, second half (the permutation is determined; statement 2): the ranks of the lower left corner blocks do not change.**

*Idea.* The operations that $B$ allows mix the rows $i, \dots, n$ among themselves and the columns $1, \dots, j$ among themselves, as far as a lower left corner block can see. So the rank of each such block is the same for every matrix of a double coset, and on a permutation matrix these ranks count ones.

*The ranks are constant on a double coset.* Let $g \in GL_n(F)$, $b \in B$, $1 \le i \le n$ and $0 \le j \le n$. Split the rows into the first $i - 1$ and the last $n - i + 1$. Since $b$ is upper triangular, $b = \begin{pmatrix} b_1 & \ast \\ 0 & b_2 \end{pmatrix}$ with $b_2$ invertible of size $n - i + 1$, and rows $i, \dots, n$ of $bg$ are $b_2$ times rows $i, \dots, n$ of $g$. Keeping only columns $1, \dots, j$: the corner block of $bg$ is $b_2$ times the corner block of $g$, so they have the same rank. In the same way, splitting the columns into the first $j$ and the rest, $b = \begin{pmatrix} b_3 & \ast \\ 0 & b_4 \end{pmatrix}$ with $b_3$ invertible of size $j$, and columns $1, \dots, j$ of $gb$ are columns $1, \dots, j$ of $g$ times $b_3$; so the corner block of $gb$ is the corner block of $g$ times $b_3$. Hence $r_{bgb'}(i, j) = r_g(i, j)$ for all $b, b' \in B$.

*The ranks of a permutation matrix.* The block of $P_w$ in rows $i, \dots, n$ and columns $1, \dots, j$ contains a $1$ in place $(w(k), k)$ for each $k \le j$ with $w(k) \ge i$, and zeros elsewhere. These ones lie in different rows and different columns, so the rank of the block is their number: $r_{P_w}(i, j) = |\lbrace k \le j : w(k) \ge i \rbrace|$.

*Reading off $w$.* Let $g \in BP_wB$. By the two steps, $r_g(i, j) - r_g(i, j-1)$ is $1$ if $w(j) \ge i$ and $0$ otherwise. So the largest $i$ for which the difference is positive is $w(j)$. This expresses $w$ through numbers that depend only on $g$; so $g$ lies in $BP_wB$ for only one $w$, and the double cosets $BP_wB$, $w \in S_n$, are pairwise different, hence pairwise disjoint. With the first half this proves statement 1.

If $g$ and $h$ lie in the same double coset they have the same ranks by the first step. Conversely, if $r_g = r_h$ then the formula gives the same $w$ for both, and both lie in $BP_wB$ by the first half. This proves statement 2. $\blacksquare$

*Uses.* [[grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots]] (existence), [[grp.cosets.double-coset]].
*Packaging.* Direct: an invariant of the double coset, computed on a representative.

<!-- unit: kind=proof id=grp.linear.bruhat.proof-relative-position-of-two-flags of=grp.linear.bruhat check=attacked -->
**Proof B of the Bruhat decomposition (statements 1 and 3): two flags always have a common adapted basis, up to order.**

*Idea.* A matrix $g$ is known up to right multiplication by $B$ once the flag $g \cdot \mathcal{V}$ is known, and left multiplication by $B$ is what keeps $\mathcal{V}$ in place. So a double coset is a way for a second flag to sit relative to the standard one. Two flags turn out to be spanned by one and the same basis, read in two orders, and the permutation relating the orders is all there is to know.

*Step 1: a basis adapted to both flags.* Let $\mathcal{V}'$ and $\mathcal{W}'$ be complete flags. For each $j$ from $1$ to $n$ let

$$\sigma(j) = \min \lbrace i : V'_i \cap W'_j \not\subseteq W'_{j-1} \rbrace,$$

which exists because $V'_n \cap W'_j = W'_j$ is not contained in $W'_{j-1}$; and choose $x_j \in V'_{\sigma(j)} \cap W'_j$ with $x_j \notin W'_{j-1}$. By the choice of $\sigma(j)$ as a minimum,

$$V'_{\sigma(j) - 1} \cap W'_j \subseteq W'_{j-1}. \qquad (\dagger)$$

As in Proof A of [[grp.linear.flag-action]], $x_1, \dots, x_j$ is a basis of $W'_j$ for every $j$, because $x_j \in W'_j$ and $x_j \notin W'_{j-1}$.

*$\sigma$ is injective.* Suppose $\sigma(j) = \sigma(k) = i$ with $j < k$. By $(\dagger)$ for $j$, $x_j \notin V'_{i-1}$: otherwise $x_j \in V'_{i-1} \cap W'_j \subseteq W'_{j-1}$. Since $V'_i$ has dimension one more than $V'_{i-1}$ and $x_j, x_k \in V'_i$ with $x_j \notin V'_{i-1}$, there is a scalar $c$ with $x_k - c\,x_j \in V'_{i-1}$. Also $x_k - c\,x_j \in W'_k$, since $x_j \in W'_j \subseteq W'_k$. By $(\dagger)$ for $k$, $x_k - c\,x_j \in W'_{k-1}$. But $x_j \in W'_j \subseteq W'_{k-1}$, so $x_k \in W'_{k-1}$, contrary to the choice of $x_k$.

So $\sigma$ is a permutation of $\lbrace 1, \dots, n \rbrace$. Put $v_{\sigma(j)} = x_j$. Then $v_1, \dots, v_n$ is the basis $x_1, \dots, x_n$ in another order; $W'_j = \langle x_1, \dots, x_j \rangle = \langle v_{\sigma(1)}, \dots, v_{\sigma(j)} \rangle$; and $v_i = x_{\sigma^{-1}(i)} \in V'_i$, so $v_1, \dots, v_i$ are $i$ independent vectors of $V'_i$ and $V'_i = \langle v_1, \dots, v_i \rangle$.

*Step 2: the permutation is determined by the flags.* Suppose a basis $v_1, \dots, v_n$ and a permutation $\sigma$ satisfy $V'_i = \langle v_1, \dots, v_i \rangle$ and $W'_j = \langle v_{\sigma(1)}, \dots, v_{\sigma(j)} \rangle$. A vector $\sum_m c_m v_m$ lies in $V'_i$ exactly when $c_m = 0$ for $m > i$, and in $W'_j$ exactly when $c_m = 0$ for $m \notin \lbrace \sigma(1), \dots, \sigma(j) \rbrace$. So $V'_i \cap W'_j$ has the basis $\lbrace v_{\sigma(k)} : k \le j,\ \sigma(k) \le i \rbrace$, and

$$\dim(V'_i \cap W'_j) = |\lbrace k \le j : \sigma(k) \le i \rbrace|.$$

Then $\dim(V'_i \cap W'_j) - \dim(V'_i \cap W'_{j-1})$ is $1$ if $\sigma(j) \le i$ and $0$ otherwise, so $\sigma(j)$ is the least $i$ for which this difference is $1$. The dimensions depend only on the two flags; so $\sigma$ does.

*Step 3: orbits on pairs of flags.* With $v_1, \dots, v_n$ and $\sigma$ as in Step 1, let $h$ be the matrix with columns $v_1, \dots, v_n$. Then $h \cdot \mathcal{V} = \mathcal{V}'$, and $hP_\sigma e_j = he_{\sigma(j)} = v_{\sigma(j)}$, so $hP_\sigma \cdot \mathcal{V} = \mathcal{W}'$. Hence

$$(\mathcal{V}', \mathcal{W}') = h \cdot (\mathcal{V},\ P_\sigma \cdot \mathcal{V}).$$

So every ordered pair of flags lies in the orbit of one of the $n!$ pairs $(\mathcal{V}, P_\sigma \cdot \mathcal{V})$. An invertible matrix preserves the dimension of an intersection, so by Step 2 pairs with different $\sigma$ lie in different orbits. This is the last sentence of statement 3.

*Step 4: back to matrices.* Let $g \in GL_n(F)$ and apply Step 3 to the pair $(\mathcal{V}, g \cdot \mathcal{V})$: there are $h$ and $\sigma$ with $h \cdot \mathcal{V} = \mathcal{V}$ and $hP_\sigma \cdot \mathcal{V} = g \cdot \mathcal{V}$. The first says $h \in B$ and the second says $g^{-1}hP_\sigma \in B$, by statement 1 of [[grp.linear.borel-subgroup]]. So $g \in hP_\sigma B \subseteq BP_\sigma B$. If $g = b\,P_w\,b'$ with $b, b' \in B$, then $gV_j = bP_wV_j$ and $V_i = bV_i$, so

$$\dim(V_i \cap gV_j) = \dim(V_i \cap P_wV_j) = |\lbrace k \le j : w(k) \le i \rbrace|,$$

the last equality by Step 2 for the basis $e_1, \dots, e_n$ and the permutation $w$, since $P_wV_j = \langle e_{w(1)}, \dots, e_{w(j)} \rangle$. This is the first sentence of statement 3; and as in Step 2 these numbers determine $w$, so $g$ lies in only one of the double cosets $BP_wB$. This proves statement 1 again. $\blacksquare$

*Uses.* [[grp.linear.borel-subgroup]], [[grp.linear.flag-action]], [[grp.linear.regular-action-on-bases]].
*Packaging.* Direct; injectivity of $\sigma$ by contradiction.

**Comparing the proofs.** The two halves of Proof A are one proof, by matrices: the first half produces a representative by an algorithm, and the second separates the double cosets by an invariant. Proof B does both jobs in the language of subspaces: Step 1 is existence, Step 2 is the invariant. The invariants are the same numbers in two notations. Indeed $V_i \cap gV_j$ is the image, under the first $j$ columns of $g$, of the kernel of the block of $g$ in rows $i+1, \dots, n$ and columns $1, \dots, j$, so

$$\dim(V_i \cap gV_j) = j - r_g(i + 1, j),$$

with $r_g(n+1, j) = 0$. So for the uniqueness the two proofs share one idea. For existence they differ. The algorithm of Proof A is what one uses to find $w$ and the factors of a given matrix, and it yields more than the theorem asks: the left factor it produces lies in the small group $U_w$ ([[grp.linear.bruhat-normal-form]]). Proof B never chooses coordinates; it shows that the theorem is a statement about pairs of flags (any two flags are in a position described by one permutation), and its Step 1 is the form in which the theorem is used in geometry. Proof B needs nothing about elementary matrices, and it is the one that explains why the answer does not depend on the field.

<!-- unit: kind=proof id=grp.linear.bruhat-normal-form.proof-follow-the-row-operations of=grp.linear.bruhat-normal-form check=attacked -->
**Proof of the normal form.**

*Idea.* Look at which row operations the reduction algorithm used: a multiple of the pivot row $w(j)$ is added to a higher row $i$ only if row $i$ has not yet received its pivot. These are exactly the elementary matrices in $U_w$. Uniqueness comes from $U^- \cap B = \lbrace I \rbrace$.

*1.* $U^-$ is a subgroup of $GL_n(F)$: it is the set of transposes of elements of $U$, and $(uv)^{\mathsf T} = v^{\mathsf T} u^{\mathsf T}$. So $P_w U^- P_w^{-1}$ is a subgroup, and $U_w$, an intersection of two subgroups, is a subgroup. By statement 2 of [[grp.linear.permutation-matrices-and-inversions]], a matrix $c$ lies in $P_w U^- P_w^{-1}$ if and only if the matrix with entries $A_{ab} = c_{w(a) w(b)}$ is lower unitriangular, that is, if and only if $c_{kk} = 1$ for all $k$ and $c_{kl} = 0$ whenever $w^{-1}(k) < w^{-1}(l)$. Intersecting with $U$: an element of $U_w$ is a unitriangular matrix whose entry in place $(k, l)$ with $k < l$ is $0$ if $w^{-1}(k) < w^{-1}(l)$ and is unrestricted if $w^{-1}(k) > w^{-1}(l)$. Now $w^{-1}(k)$ is the position of the value $k$ in the list $w(1), \dots, w(n)$. The unrestricted places are the pairs $k < l$ with $w^{-1}(k) > w^{-1}(l)$, which are the inversions of $w^{-1}$; there are $\ell(w^{-1}) = \ell(w)$ of them by statement 3 of the same lemma. Over $\mathbb{F}_q$ this gives $|U_w| = q^{\ell(w)}$.

*2, existence.* Let $g \in BP_wB$. Run the algorithm of [[grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots]] on $g$. It produces a permutation $w'$ with $g \in BP_{w'}B$, and $w' = w$ because the double cosets are disjoint. In step $j$, part (a), the matrices used are $E_{ik}(c)$ with $k = w(j)$, $i < k$, and $i$ not among $w(1), \dots, w(j)$, as was noted there. So $w^{-1}(i) > j = w^{-1}(k)$, and $E_{ik}(c) \in U_w$ by 1. Hence the left factor $u_1$ of the algorithm, a product of such matrices, lies in $U_w$, and $g = u_1^{-1}\,P_w\,(d\,u_2^{-1})$ with $u_1^{-1} \in U_w$ and $d\,u_2^{-1} \in B$.

*2, uniqueness.* Suppose $u\,P_w\,b = u'\,P_w\,b'$ with $u, u' \in U_w$ and $b, b' \in B$. Then $P_w^{-1}(u'^{-1}u)P_w = b'b^{-1}$. The left side lies in $U^-$, because $u'^{-1}u \in U_w \subseteq P_wU^-P_w^{-1}$; the right side lies in $B$. A matrix that is lower unitriangular and upper triangular is $I$. So $u = u'$ and $b = b'$. $\blacksquare$

*Uses.* [[grp.linear.bruhat]] (both halves of Proof A), [[grp.linear.permutation-matrices-and-inversions]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.bruhat-cell-size.proof-intersect-b-with-its-conjugate of=grp.linear.bruhat-cell-size check=attacked -->
**Proof A of the sizes of the cells: intersect $B$ with its conjugate.**

*Idea.* The size of a double coset $BgB$ is $|B|^2$ divided by the order of $B \cap gBg^{-1}$. For $g = P_w$ the conjugate $P_wBP_w^{-1}$ is the set of matrices with zeros in a permuted set of places, and the intersection with $B$ loses one free entry for each inversion.

*1.* By statement 2 of [[grp.linear.permutation-matrices-and-inversions]], an invertible matrix $c$ lies in $P_wBP_w^{-1}$ if and only if the matrix with entries $A_{ab} = c_{w(a)w(b)}$ is upper triangular, that is, if and only if $c_{kl} = 0$ whenever $w^{-1}(k) > w^{-1}(l)$. So $c$ lies in $B \cap P_wBP_w^{-1}$ if and only if $c$ is invertible, $c_{kl} = 0$ for $k > l$, and $c_{kl} = 0$ for those $k < l$ with $w^{-1}(k) > w^{-1}(l)$. Diagonal matrices satisfy all of these conditions.

*2.* An upper triangular matrix is invertible exactly when its diagonal entries are non-zero. So an element of $B \cap P_wBP_w^{-1}$ is given by $n$ non-zero diagonal entries and by arbitrary entries in the places $(k, l)$, $k < l$, that are not inversions of $w^{-1}$. There are $N_0 - \ell(w^{-1}) = N_0 - \ell(w)$ such places. So $|B \cap P_wBP_w^{-1}| = (q-1)^n q^{N_0 - \ell(w)}$, and by [[grp.cosets.double-coset-size]] and $|B| = (q-1)^n q^{N_0}$,

$$|BP_wB| = \frac{|B|^2}{|B \cap P_wBP_w^{-1}|} = |B| \cdot \frac{(q-1)^n q^{N_0}}{(q-1)^n q^{N_0 - \ell(w)}} = q^{\ell(w)}\,|B|.$$

*3.* By [[grp.linear.bruhat]] the cells partition $GL_n(\mathbb{F}_q)$, so $|B| \sum_w q^{\ell(w)} = |GL_n(\mathbb{F}_q)|$, and $\sum_w q^{\ell(w)} = [GL_n(\mathbb{F}_q) : B] = \prod_{i=1}^n [i]_q$ by [[grp.linear.flag-action]]. Both sides are polynomials in $q$ with integer coefficients (the coefficient of $q^l$ on the left is the number of permutations of length $l$). They agree at every prime power, hence at infinitely many values, so they are equal as polynomials. $\blacksquare$

*Uses.* [[grp.cosets.double-coset-size]], [[grp.linear.permutation-matrices-and-inversions]], [[grp.linear.borel-subgroup]], [[grp.linear.bruhat]], [[grp.linear.flag-action]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.bruhat-cell-size.proof-count-the-free-entries of=grp.linear.bruhat-cell-size check=attacked -->
**Proof B of statement 2: count the free entries of the normal form.**

*Idea.* Each element of the cell is $u\,P_w\,b$ in exactly one way with $u \in U_w$, so the cell has as many elements as there are pairs $(u, b)$.

By statement 2 of [[grp.linear.bruhat-normal-form]], $(u, b) \mapsto u\,P_w\,b$ is a bijection from $U_w \times B$ to $BP_wB$. By statement 1 of the same theorem $|U_w| = q^{\ell(w)}$. So $|BP_wB| = q^{\ell(w)}\,|B|$. $\blacksquare$

*Uses.* [[grp.linear.bruhat-normal-form]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A needs only the formula for the size of a double coset and a description of one intersection; it does not need to know any element of the cell other than $P_w$. Proof B parametrises the cell, which is more than counting it: over any field it shows that $BP_wB$ is in bijection with $F^{\ell(w)} \times B$. The two proofs look at complementary sets of places above the diagonal. The $\ell(w)$ places where an element of $B \cap P_wBP_w^{-1}$ must vanish are exactly the places where an element of $U_w$ is free: both are the pairs $k < l$ with $w^{-1}(k) > w^{-1}(l)$. This is not a coincidence: $U_w$ is a set of representatives for the left cosets of $B \cap P_wBP_w^{-1}$ in $B$ that meet $U$, which is the content of Exercise 17.

<!-- unit: kind=proof id=grp.linear.bn-pair-of-gl.proof-reduce-to-a-two-by-two-block of=grp.linear.bn-pair-of-gl check=attacked -->
**Proof of the multiplication rule.**

*Idea.* Split $B$ as $B'X$, where $X$ is the one-parameter group of the matrices $E_{i\,i+1}(c)$ and $B'$ is the part of $B$ that $P_s$ normalises. Then $P_sBP_w = B'\,P_s X P_w$, and everything comes down to where $P_s E_{i\,i+1}(c) P_w$ lies. Either $P_w$ carries $E_{i\,i+1}(c)$ into $B$ on its right, or not; in the second case the $2 \times 2$ decomposition of $\begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}$ takes over.

Write $s = s_i$, $X = \lbrace E_{i\,i+1}(c) : c \in F \rbrace$ and $B' = B \cap P_sBP_s^{-1}$. Note $P_s^{-1} = P_s$.

*Step 1: $B = B'X$ and $P_sB'P_s = B'$.* By statement 1 of [[grp.linear.bruhat-cell-size]] with $w = s$, the only place $(k, l)$, $k < l$, with $s(k) > s(l)$ is $(i, i+1)$, so $B' = \lbrace b \in B : b_{i\,i+1} = 0 \rbrace$. For $b \in B$ put $c = b_{i\,i+1}/b_{i+1\,i+1}$. Then $E_{i\,i+1}(-c)\,b$ is in $B$, and its entry in place $(i, i+1)$ is $b_{i\,i+1} - c\,b_{i+1\,i+1} = 0$; so $b \in X B'$. Thus $B = XB'$, and taking inverses of both sides, $B = B'X$, since $B$, $B'$ and $X$ are subgroups. Conjugation by $P_s$ exchanges $B$ and $P_sBP_s$, because $P_s^2 = I$; so it carries their intersection $B'$ to itself.

Consequently

$$P_s B P_w = P_s B' X P_w = B'\,P_s X P_w. \qquad (\ddagger)$$

*Step 2: statement 1.* Suppose $w^{-1}(i) < w^{-1}(i+1)$. By statement 2 of [[grp.linear.permutation-matrices-and-inversions]] for the permutation $w^{-1}$, $P_w^{-1} E_{i\,i+1}(c) P_w = E_{w^{-1}(i)\,w^{-1}(i+1)}(c)$, which is upper triangular. So $P_s E_{i\,i+1}(c) P_w = P_sP_w\,(P_w^{-1} E_{i\,i+1}(c) P_w) \in P_{sw}B$. By $(\ddagger)$, $P_sBP_w \subseteq B'P_{sw}B \subseteq BP_{sw}B$. Therefore $C(s)C(w) = B\,P_sBP_w\,B \subseteq C(sw)$; the left side is a non-empty union of double cosets, so it equals $C(sw)$. The equivalence with $\ell(sw) = \ell(w) + 1$ is statement 4 of the lemma.

*Step 3: a $2 \times 2$ identity.* For $c \ne 0$,

$$\begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix} = \begin{pmatrix} 1 & c^{-1} \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} c & 1 \\ 0 & -c^{-1} \end{pmatrix},$$

as one checks by multiplying out: the product of the last two factors is $\begin{pmatrix} 0 & -c^{-1} \\ c & 1 \end{pmatrix}$, and adding $c^{-1}$ times its second row to its first gives the left side. (It is the case $\alpha = 1$, $\beta = 0$, $\gamma = c$, $\delta = 1$ of statement 3 of [[grp.linear.bruhat-gl2]].) Placing these $2 \times 2$ matrices in rows and columns $i, i+1$ of an $n \times n$ identity matrix gives

$$P_s E_{i\,i+1}(c) P_s = E_{i+1\,i}(c) = E_{i\,i+1}(c^{-1})\,P_s\,d_c,$$

where the first equality is statement 2 of the lemma and $d_c \in B$ is the identity matrix with the block $\begin{pmatrix} c & 1 \\ 0 & -c^{-1} \end{pmatrix}$ in rows and columns $i, i+1$.

*Step 4: statement 2.* Suppose $w^{-1}(i) > w^{-1}(i+1)$, and put $v = sw$, so that $w = sv$ and $P_w = P_sP_v$. Then $v^{-1} = w^{-1}s$, so $v^{-1}(i) = w^{-1}(i+1) < w^{-1}(i) = v^{-1}(i+1)$, and Step 2 applies to $v$: $P_sBP_v \subseteq BP_{sv}B = C(w)$. Now let $c \in F$. Then

$$P_s E_{i\,i+1}(c) P_w = \big(P_s E_{i\,i+1}(c) P_s\big) P_v = E_{i+1\,i}(c)\,P_v.$$

If $c = 0$ this is $P_v = P_{sw} \in C(sw)$. If $c \ne 0$, by Step 3 it is $E_{i\,i+1}(c^{-1})\,(P_s\,d_c\,P_v)$, which lies in $B \cdot P_sBP_v \subseteq B\,C(w) = C(w)$. So $P_sXP_w \subseteq C(sw) \cup C(w)$, and by $(\ddagger)$, $P_sBP_w \subseteq B'\,(C(sw) \cup C(w)) = C(sw) \cup C(w)$. The two elements named in the statement are the cases $c = 0$ and $c = 1$. Finally $C(s)C(w) = B\,P_sBP_w\,B$ is a union of double cosets, contained in $C(sw) \cup C(w)$ and meeting both; so it is $C(sw) \cup C(w)$.

*Step 5: statement 3.* For $w = s$ we have $s^{-1}(i) = i + 1 > i = s^{-1}(i+1)$, so statement 2 gives $C(s)C(s) = C(e) \cup C(s) = B \cup C(s)$. The set $H = B \cup C(s)$ contains $I$; it is closed under products, since $BB = B$, $B\,C(s) = C(s)B = C(s)$ and $C(s)C(s) = H$; and it is closed under inverses, since $(BP_sB)^{-1} = BP_s^{-1}B = BP_sB$. So $H$ is a subgroup.

*Step 6: statement 4.* By [[grp.linear.bruhat]] every element of $GL_n(F)$ is $b\,P_w\,b'$, a product of elements of $B$ and of $N$. $B \cap N = T$ and $T \trianglelefteq N$ are statements 2 and 1 of [[grp.linear.monomial-group]], which also gives $N/T \cong W \cong S_n$, the coset $TP_w$ corresponding to $w$. The adjacent transpositions generate $S_n$: by statements 4 and 5 of the lemma, every $w \ne e$ has an $i$ with $\ell(s_iw) = \ell(w) - 1$, so by induction on $\ell(w)$ every $w$ is a product of $\ell(w)$ adjacent transpositions (this is part of [[grp.permutations.generators-of-sn]]). Finally $P_sE_{i\,i+1}(1)P_s = E_{i+1\,i}(1)$ is not upper triangular, so $P_sBP_s \ne B$. $\blacksquare$

*Uses.* [[grp.linear.bruhat]], [[grp.linear.bruhat-cell-size]] (statement 1, for $B'$), [[grp.linear.permutation-matrices-and-inversions]], [[grp.linear.bruhat-gl2]], [[grp.linear.monomial-group]], [[grp.permutations.generators-of-sn]].
*Packaging.* Direct; statement 2 is reduced to statement 1 for the shorter permutation $sw$.

<!-- unit: kind=proof id=grp.linear.borel-self-normalising.proof-recover-the-flag-from-the-subgroup of=grp.linear.borel-self-normalising check=attacked -->
**Proof that $U$ and $B$ determine the flag and that $B$ is its own normaliser.**

*Idea.* The subgroup $U$ remembers the standard flag: the subspaces it carries to themselves are the $V_k$ and no others. An element that normalises $U$ must carry the flag fixed by $U$ to a flag fixed by $U$, that is, to itself; and the elements that fix the standard flag are those of $B$.

*1.* Each $V_k$ is carried to itself by every element of $B$ ([[grp.linear.borel-subgroup]]), in particular by every element of $U$. Conversely let $X \ne 0$ be a subspace with $uX \subseteq X$ for every $u \in U$. Let $k$ be the largest index such that some $x \in X$ has $k$-th coordinate $x_k \ne 0$; then $X \subseteq V_k$. Fix such an $x$. For $i < k$ the matrix $E_{ik}(1)$ lies in $U$, and $E_{ik}(1)x = x + x_k e_i$; so $x_k e_i = E_{ik}(1)x - x \in X$, and $e_i \in X$. Then $x_k e_k = x - \sum_{i < k} x_i e_i \in X$, so $e_k \in X$. Hence $V_k \subseteq X$, and $X = V_k$. A complete flag fixed by $U$ consists of subspaces of dimensions $1, \dots, n - 1$ each carried to itself by $U$; by what was shown, the one of dimension $k$ is $V_k$. So the flag is $\mathcal{V}$. A flag fixed by $B$ is fixed by $U \le B$, so it is $\mathcal{V}$ too, and $B$ does fix $\mathcal{V}$.

*2.* Let $H$ be $U$ or $B$, and let $g \in G$ with $gHg^{-1} = H$. For $h \in H$, $h \cdot (g \cdot \mathcal{V}) = g \cdot ((g^{-1}hg) \cdot \mathcal{V}) = g \cdot \mathcal{V}$, because $g^{-1}hg \in H \le B$ fixes $\mathcal{V}$. So the flag $g \cdot \mathcal{V}$ is fixed by $H$, and by 1, $g \cdot \mathcal{V} = \mathcal{V}$. By statement 1 of [[grp.linear.borel-subgroup]], $g \in B$. So $N_G(U) \le B$ and $N_G(B) \le B$. Conversely $B \le N_G(B)$, and $B \le N_G(U)$ because $U \trianglelefteq B$.

*3.* By the computation in Proof A of [[grp.linear.flag-action]], $|GL_n(\mathbb{F}_q)| = q^{N_0} \prod_{i=1}^n (q^i - 1)$, and no factor $q^i - 1$ is divisible by $p$. So $q^{N_0} = |U|$ is the largest power of $p$ dividing the order: $U$ is a Sylow $p$-subgroup ([[grp.sylow.sylow-of-gl]]; for $\mathbb{F}_q$, [[x.grp.linear.order-of-gl.16]]). All Sylow $p$-subgroups are conjugate ([[grp.sylow.conjugacy]]), so they are the groups $gUg^{-1}$, $g \in GL_n(\mathbb{F}_q)$.

The group $gUg^{-1}$ fixes the flag $g \cdot \mathcal{V}$. If it fixes a flag $\mathcal{W}$, then $U$ fixes $g^{-1} \cdot \mathcal{W}$, so $g^{-1} \cdot \mathcal{W} = \mathcal{V}$ by 1 and $\mathcal{W} = g \cdot \mathcal{V}$. So each Sylow $p$-subgroup $S$ fixes exactly one complete flag, $\varphi(S)$. The map $\varphi$ is onto, since every flag is $g \cdot \mathcal{V}$ for some $g$ ([[grp.linear.flag-action]]) and is fixed by $gUg^{-1}$. It is injective: if $gUg^{-1}$ and $hUh^{-1}$ fix the same flag, then $g \cdot \mathcal{V} = h \cdot \mathcal{V}$, so $h^{-1}g \in B = N_G(U)$, and $gUg^{-1} = h\,(h^{-1}g)U(h^{-1}g)^{-1}h^{-1} = hUh^{-1}$. So the number of Sylow $p$-subgroups is the number of complete flags, $\prod_{i=1}^n [i]_q$. Each $[i]_q = 1 + q + \dots + q^{i-1}$ is congruent to $1$ modulo $p$, so the product is; this agrees with [[grp.sylow.counting]]. $\blacksquare$

*Uses.* [[grp.linear.borel-subgroup]], [[grp.linear.flag-action]], [[grp.cosets.normaliser]], [[grp.sylow.sylow-subgroup]], [[grp.sylow.sylow-of-gl]], [[grp.sylow.conjugacy]].
*Packaging.* Direct.

Only one proof of this theorem is given. Over $\mathbb{F}_q$ there is a second route to $N_G(B) = B$ from $N_G(U) = B$ and the Sylow theorems, which is Exercise 14; and both equalities also follow from the theorem on the subgroups containing $B$, by Exercise 21.

<!-- unit: kind=proof id=grp.linear.parabolic-subgroups.proof-a-double-coset-brings-its-simple-reflections of=grp.linear.parabolic-subgroups check=attacked -->
**Proof of the theorem on the subgroups containing $B$.**

*Idea.* A subgroup $H$ containing $B$ is a union of cells, so it is known once the set of permutations $w$ with $P_w \in H$ is known. The multiplication rule shows that a cell $C(w)$ in $H$ brings with it the cell $C(s_i)$ for every adjacent transposition that shortens $w$. Peeling these off one at a time, $w$ is a product of adjacent transpositions that lie in $H$. So $H$ is determined by which $P_{s_i}$ it contains, and the stabilisers $P_J$ show that every set of them occurs.

*Step 1: statement 1.* $P_J$ is an intersection of stabilisers of subspaces, so it is a subgroup; it contains $B$ by statement 1 of [[grp.linear.borel-subgroup]]. For $J = \emptyset$ all $V_k$ must be fixed, so $P_\emptyset = B$; for $J = \lbrace 1, \dots, n-1 \rbrace$ there is no condition. The matrix $P_{s_i}$ exchanges $e_i$ and $e_{i+1}$ and fixes the other basis vectors. If $k < i$ it fixes $e_1, \dots, e_k$; if $k > i$ it permutes $e_1, \dots, e_k$; in both cases $P_{s_i}V_k = V_k$. But $P_{s_i}e_i = e_{i+1} \notin V_i$. So $P_{s_i}$ fixes every $V_k$ with $k \ne i$ and does not fix $V_i$: it lies in $P_J$ exactly when $i \in J$.

*Step 2: the key lemma.* Let $H$ be a subgroup of $G$ with $B \le H$, and let $W_H = \lbrace w \in S_n : P_w \in H \rbrace$. Then

(i) $W_H$ is a subgroup of $S_n$, and $H = \bigcup_{w \in W_H} BP_wB$;

(ii) if $w \in W_H$ and $w^{-1}(i) > w^{-1}(i+1)$, then $s_i \in W_H$;

(iii) $W_H$ is generated by the $s_i$ that it contains.

For (i): $W_H$ is the preimage of the subgroup $H$ under the homomorphism $w \mapsto P_w$. Since $BHB = H$, $H$ is a union of double cosets of $B$; by [[grp.linear.bruhat]] each is $BP_wB$ for one $w$, and $BP_wB \subseteq H$ exactly when $P_w \in H$.

For (ii): by statement 2 of [[grp.linear.bn-pair-of-gl]], $x = P_{s_i} E_{i\,i+1}(1) P_w$ lies in $C(w)$, and $C(w) \subseteq H$ by (i). So $P_{s_i} = x\,P_w^{-1}\,E_{i\,i+1}(1)^{-1}$ is a product of three elements of $H$.

For (iii): let $w \in W_H$; we show by induction on $\ell(w)$ that $w$ is a product of adjacent transpositions belonging to $W_H$. If $\ell(w) = 0$ then $w = e$. Otherwise, by statement 5 of [[grp.linear.permutation-matrices-and-inversions]] there is $i$ with $w^{-1}(i) > w^{-1}(i+1)$. By (ii), $s_i \in W_H$, so $s_iw \in W_H$; and $\ell(s_iw) = \ell(w) - 1$ by statement 4 of the lemma. By induction $s_iw$ is such a product, and so is $w = s_i(s_iw)$.

*Step 3: statements 2 and 3.* Apply the key lemma to $H = P_J$. By Step 1 the $s_i$ in $W_{P_J}$ are those with $i \in J$, so by (iii) $W_{P_J} = W_J$, and by (i) $P_J = \bigcup_{w \in W_J} BP_wB$. This is statement 2.

Now let $H$ be any subgroup containing $B$, and $J = \lbrace i : P_{s_i} \in H \rbrace$. By (iii), $W_H = W_J$; by (i) and statement 2, $H = \bigcup_{w \in W_J} BP_wB = P_J$. If $H = P_K$ for some $K$, then $K = \lbrace i : P_{s_i} \in H \rbrace = J$ by Step 1; so $J$ is unique. There are $2^{n-1}$ subsets $J$, and the groups $P_J$ are pairwise different, again by Step 1. If $J \subseteq K$ then $P_J$ is defined by more conditions than $P_K$, so $P_J \le P_K$; conversely, if $P_J \le P_K$ and $i \in J$, then $P_{s_i} \in P_J \le P_K$, so $i \in K$.

*Step 4: statement 4.* By statement 3, $J \mapsto P_J$ is a bijection from the subsets of $\lbrace 1, \dots, n-1 \rbrace$ to the subgroups containing $B$ that preserves inclusion in both directions. $B = P_\emptyset$ is a maximal subgroup exactly when $\emptyset$ is a proper subset with no subset strictly between it and the whole set, that is, when the whole set has exactly one element: $n = 2$. For $n \ge 2$ the maximal subgroups containing $B$ correspond to the maximal proper subsets, which are the complements of single elements $k$; and $P_J$ for $J = \lbrace 1, \dots, n-1 \rbrace \setminus \lbrace k \rbrace$ is by definition the stabiliser of $V_k$.

*Step 5: statement 5.* As in the proof of [[grp.linear.borel-subgroup]], $gV_k = V_k$ if and only if the entries of $g$ in rows $k+1, \dots, n$ and columns $1, \dots, k$ are zero. Cut the indices $1, \dots, n$ into consecutive blocks of sizes $m_1, \dots, m_{r+1}$, the cuts being after $k_1, \dots, k_r$. Then $g \in P_J$ if and only if $g_{rc} = 0$ whenever some cut lies between $c$ and $r$ with $c$ before it, that is, whenever the block of $r$ comes after the block of $c$. So $P_J$ is the set of invertible block upper triangular matrices. Such a matrix is invertible exactly when its diagonal blocks are; over $\mathbb{F}_q$ there are $\prod_a |GL_{m_a}(\mathbb{F}_q)|$ choices for the diagonal blocks and $q^{m_a m_b}$ choices for the block in block-row $a$ and block-column $b$, for each $a < b$. The second expression for $|P_J|$ follows from statement 2 and [[grp.linear.bruhat-cell-size]], the cells being disjoint. $\blacksquare$

*Uses.* [[grp.linear.bruhat]], [[grp.linear.bn-pair-of-gl]], [[grp.linear.permutation-matrices-and-inversions]], [[grp.linear.borel-subgroup]], [[grp.linear.bruhat-cell-size]], [[grp.foundations.maximal-subgroup]].
*Packaging.* Direct; (iii) by induction on the length of $w$.

Only one proof is given. For $n = 2$ the statement "no subgroup lies strictly between $B$ and $GL_2(F)$" has a second proof of a different kind: $B$ is the stabiliser of a point in a $2$-transitive action ([[grp.linear.sl-two-transitive-on-points]]), a $2$-transitive action is primitive, and the stabiliser of a point in a primitive action is a maximal subgroup ([[grp.permutations.primitive-iff-stabiliser-maximal]]). That argument does not extend to $n \ge 3$, where the action on flags is not primitive, and the theorem measures by how much.

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-six-double-cosets-of-gl3-f2 check=attacked,script -->
**Example (the six cells of $GL_3(\mathbb{F}_2)$).** Here $|G| = 168$ and $B = U$ has order $8$, since the only non-zero element of $\mathbb{F}_2$ is $1$. There are $3! = 6$ cells, of sizes $8 \cdot 2^{\ell(w)}$. Write $w$ as the list $w(1)w(2)w(3)$, and $\mu$ for the minor $g_{21}g_{32} - g_{31}g_{22}$ of $g$ in rows $2, 3$ and columns $1, 2$. By statement 2 of [[grp.linear.bruhat]], $w(1)$ is the row of the lowest non-zero entry of column $1$, and $w(2)$ is then decided by the ranks of the two corner blocks with two columns.

| $w$ | $\ell(w)$ | size of $C(w)$ | the matrices $g$ of $C(w)$ | the flag $g \cdot \mathcal{V} = (p, L)$ |
|---|---|---|---|---|
| $123$ | $0$ | $8$ | $g_{21} = g_{31} = g_{32} = 0$ | $p = p_0$, $L = L_0$ |
| $213$ | $1$ | $16$ | $g_{31} = g_{32} = 0$, $g_{21} \ne 0$ | $p \ne p_0$, $L = L_0$ |
| $132$ | $1$ | $16$ | $g_{21} = g_{31} = 0$, $g_{32} \ne 0$ | $p = p_0$, $L \ne L_0$ |
| $231$ | $2$ | $32$ | $g_{31} = 0$, $g_{21} \ne 0$, $g_{32} \ne 0$ | $p \ne p_0$ on $L_0$, and $L \ne L_0$ |
| $312$ | $2$ | $32$ | $g_{31} \ne 0$, $\mu = 0$ | $p$ not on $L_0$, and $L$ passes through $p_0$ |
| $321$ | $3$ | $64$ | $g_{31} \ne 0$, $\mu \ne 0$ | $p$ not on $L_0$, and $L$ does not pass through $p_0$ |

The sizes add up: $8 + 16 + 16 + 32 + 32 + 64 = 168$. In the last column $p_0 = \langle e_1 \rangle$ and $L_0 = V_2$ are the point and the line of the standard flag in the Fano plane ([[grp.linear.fano-plane]]), and the entries are read from $\dim(V_i \cap gV_j)$ as in statement 3 of the theorem. Dividing the sizes by $|B| = 8$ gives the number of flags in each position relative to $(p_0, L_0)$: $1, 2, 2, 4, 4, 8$, in all $21 = 7 \cdot 3$ flags. For instance in the row $231$ there are two points $p \ne p_0$ on $L_0$ and, through each, two lines other than $L_0$.

The same table describes the cells of $GL_3(F)$ for every field $F$; only the sizes are special to $\mathbb{F}_2$.

<!-- unit: kind=example id=grp.linear.eg-reduce-a-matrix-over-f5 check=attacked,script -->
**Example (a matrix over $\mathbb{F}_5$ reduced to $u\,P_w\,b$, and its permutation read from ranks).** Let

$$g = \begin{pmatrix} 4 & 3 & 4 \\ 1 & 2 & 0 \\ 0 & 4 & 2 \end{pmatrix} \in GL_3(\mathbb{F}_5).$$

*By the algorithm.* Column $1$: the lowest non-zero entry is in row $2$, so $w(1) = 2$, with pivot $1$. Clear above it: add $1$ times row $2$ to row $1$, that is, multiply on the left by $E_{12}(1)$; row $1$ becomes $(5, 5, 4) = (0, 0, 4)$. Clear to the right of the pivot: add $3$ times column $1$ to column $2$ (multiply on the right by $E_{12}(3)$), which turns the entry $2$ of row $2$ into $2 + 3 = 0$ and changes nothing else, column $1$ being zero outside row $2$. Now

$$m = \begin{pmatrix} 0 & 0 & 4 \\ 1 & 0 & 0 \\ 0 & 4 & 2 \end{pmatrix}.$$

Column $2$: the lowest non-zero entry is in row $3$, so $w(2) = 3$, with pivot $4$. Nothing above it needs clearing. To its right stands $2$: add $2$ times column $2$ to column $3$ (multiply on the right by $E_{23}(2)$), since $2 + 2 \cdot 4 = 10 = 0$. Column $3$ now has its only non-zero entry in row $1$, so $w(3) = 1$:

$$E_{12}(1)\; g\; E_{12}(3)\,E_{23}(2) = \begin{pmatrix} 0 & 0 & 4 \\ 1 & 0 & 0 \\ 0 & 4 & 0 \end{pmatrix} = P_w\,\mathrm{diag}(1, 4, 4), \qquad w = 231.$$

Solving for $g$, with $E_{ab}(c)^{-1} = E_{ab}(-c)$:

$$g = E_{12}(4)\; P_w\; b, \qquad b = \mathrm{diag}(1, 4, 4)\,E_{23}(3)\,E_{12}(2) = \begin{pmatrix} 1 & 2 & 0 \\ 0 & 4 & 2 \\ 0 & 0 & 4 \end{pmatrix}.$$

Here $\ell(w) = 2$, and $U_w$ consists of the unitriangular matrices with zero in place $(2, 3)$: the value $1$ stands to the right of $2$ and of $3$ in the list $231$, so the places $(1, 2)$ and $(1, 3)$ are free, while $2$ stands to the left of $3$. The left factor $E_{12}(4)$ is in $U_w$, as [[grp.linear.bruhat-normal-form]] says it must be.

*By ranks, without reducing.* The numbers $r_g(i, j)$, with $i$ indexing the rows of the table and $j$ the columns, are

| | $j = 1$ | $j = 2$ | $j = 3$ |
|---|---|---|---|
| $i = 1$ | $1$ | $2$ | $3$ |
| $i = 2$ | $1$ | $2$ | $2$ |
| $i = 3$ | $0$ | $1$ | $1$ |

For example $r_g(2, 2)$ is the rank of $\begin{pmatrix} 1 & 2 \\ 0 & 4 \end{pmatrix}$, which is $2$, and $r_g(2, 3) = 2$ because the block has only two rows. In column $j = 1$ the entries jump from $0$ (the value for $j = 0$) in rows $1$ and $2$, the lowest being row $2$: $w(1) = 2$. From $j = 1$ to $j = 2$ they increase in rows $1, 2, 3$: $w(2) = 3$. From $j = 2$ to $j = 3$ only in row $1$: $w(3) = 1$. So $w = 231$, as found.

<!-- unit: kind=example id=grp.linear.eg-the-big-cell check=attacked,script -->
**Example (the big cell).** The cell $C(w_0)$ of the longest permutation $w_0(j) = n + 1 - j$ is the set of $g \in GL_n(F)$ all of whose *lower left corner minors* are non-zero: for $k = 1, \dots, n$, the determinant of the block in rows $n - k + 1, \dots, n$ and columns $1, \dots, k$.

*Reason.* For $P_{w_0}$ the number of $k \le j$ with $w_0(k) = n + 1 - k \ge i$ is $\min(j, n + 1 - i)$. So by statement 2 of [[grp.linear.bruhat]], $g \in C(w_0)$ if and only if $r_g(i, j) = \min(j, n + 1 - i)$ for all $i, j$, that is, if and only if every corner block has the largest rank its shape allows. For the square corner blocks ($i = n + 1 - j$) this says that the minor is non-zero. Conversely, if the square corner blocks are all invertible, take any $i, j$: when $j \le n + 1 - i$, the block in rows $i, \dots, n$ and columns $1, \dots, j$ contains the rows of the invertible square block of size $j$, so it has rank $j$; when $j > n + 1 - i$, it contains the columns of the invertible square block of size $n + 1 - i$, so it has rank $n + 1 - i$.

Over $\mathbb{F}_q$ the big cell has $q^{N_0}|B|$ elements, the fraction $q^{N_0}/\prod_{i=1}^n [i]_q$ of the group: $q/(q+1)$ for $n = 2$, and $64/168 = 8/21$ for $GL_3(\mathbb{F}_2)$. In terms of flags, $g \in C(w_0)$ if and only if $V_i \cap gV_j = 0$ whenever $i + j \le n$: the flags $\mathcal{V}$ and $g \cdot \mathcal{V}$ are as far from each other as two flags can be. By [[grp.linear.bruhat-normal-form]] every element of the big cell is $u\,P_{w_0}\,b$ with unique $u \in U$ and $b \in B$.

<!-- unit: kind=example id=grp.linear.eg-flag-count-for-n-three check=attacked,script -->
**Example (the flag count for $n = 3$).** The six permutations of $\lbrace 1, 2, 3 \rbrace$ have lengths $0, 1, 1, 2, 2, 3$, so statement 3 of [[grp.linear.bruhat-cell-size]] reads

$$1 + 2q + 2q^2 + q^3 = (1 + q)(1 + q + q^2).$$

The right side counts the flags of $\mathbb{F}_q^3$ directly: $1 + q + q^2$ points of the projective plane, and $1 + q$ lines through each. The left side counts them by their position relative to the standard flag, as in the table for $GL_3(\mathbb{F}_2)$: one flag in position $123$, $q$ each in positions $213$ and $132$, $q^2$ each in positions $231$ and $312$, and $q^3$ in general position. For $q = 2$ both sides are $21$; for $q = 3$ they are $52$.

<!-- unit: kind=example id=grp.linear.eg-four-subgroups-above-b-in-gl3 check=attacked,script -->
**Example (the four subgroups of $GL_3(F)$ containing $B$).** For $n = 3$ the subsets $J$ of $\lbrace 1, 2 \rbrace$ give, by [[grp.linear.parabolic-subgroups]]:

$$B = \begin{pmatrix} \ast & \ast & \ast \\ 0 & \ast & \ast \\ 0 & 0 & \ast \end{pmatrix}, \quad P_{\lbrace 1 \rbrace} = \begin{pmatrix} \ast & \ast & \ast \\ \ast & \ast & \ast \\ 0 & 0 & \ast \end{pmatrix}, \quad P_{\lbrace 2 \rbrace} = \begin{pmatrix} \ast & \ast & \ast \\ 0 & \ast & \ast \\ 0 & \ast & \ast \end{pmatrix}, \quad GL_3(F).$$

$P_{\lbrace 1 \rbrace}$ is the stabiliser of the plane $V_2$ (it need not fix $V_1$, and it contains $P_{s_1}$); it is $B \cup C(213)$. $P_{\lbrace 2 \rbrace}$ is the stabiliser of the line $V_1 = \langle e_1 \rangle$, the group of [[grp.linear.point-stabiliser-structure]]; it is $B \cup C(132)$. The two meet in $B$ and together generate $GL_3(F)$, because the only $J$ containing both $1$ and $2$ is $\lbrace 1, 2 \rbrace$. Over $\mathbb{F}_q$ the four orders are

$$|B| = (q-1)^3 q^3, \qquad |P_{\lbrace 1 \rbrace}| = |P_{\lbrace 2 \rbrace}| = (1 + q)\,|B|, \qquad |GL_3(\mathbb{F}_q)| = (1 + q)(1 + q + q^2)\,|B|,$$

that is, $8, 24, 24, 168$ for $q = 2$ and $216, 864, 864, 11232$ for $q = 3$. For $q = 2$ the two middle groups are the two kinds of subgroup $S_4$ of [[grp.linear.eg-two-classes-of-s4-in-gl3-f2]]. They have the same order for every $q$ but are never conjugate in $GL_3(F)$ (Exercise 21).

**Dropping hypotheses.**

- *$F$ a field.* Over the ring $\mathbb{Z}$ the decomposition fails already for $2 \times 2$ matrices. The invertible upper triangular integer matrices have diagonal entries $\pm 1$, so the lower left entry of $b\,w\,b'$ is $\pm 1$ (it is the product $z x'$ computed in the pair above). The matrix $\begin{pmatrix} 1 & 1 \\ 2 & 3 \end{pmatrix}$ has determinant $1$ and lower left entry $2$: it is neither upper triangular nor of the form $b\,w\,b'$. The step of the algorithm that fails is the division by the pivot.
- *$|F| \ge 3$ in the normaliser of $T$:* see [[grp.linear.false-normaliser-of-torus-over-f2]].
- *$F$ finite in the counts.* Statements about orders need $\mathbb{F}_q$; everything else in the lesson (the decomposition, the normal form, the multiplication rule, the normalisers, the $2^{n-1}$ subgroups) holds over every field, with the same proofs.
- *Adjacent transpositions in the multiplication rule.* For a transposition that is not adjacent the rule fails: see Exercise 19, where $B \cup C(w)$ is a subgroup only for $w = e$ and $w = s_i$.

<!-- unit: kind=false-statement id=grp.linear.false-double-cosets-multiply check=attacked,script -->
**False: "$(BP_wB)(BP_{w'}B) = BP_{ww'}B$ for all $w, w' \in S_n$."**

*Why it is tempting.* Cosets of a normal subgroup multiply this way, $P_wP_{w'} = P_{ww'}$ does lie in the product, and the statement is true whenever $w$ is an adjacent transposition that lengthens $w'$ (statement 1 of [[grp.linear.bn-pair-of-gl]]).

*Witness.* In $GL_2(\mathbb{F}_2)$ take $w = w' = s_1$, so $ww' = e$. The product $(BP_sB)(BP_sB)$ contains $P_s \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} P_s = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, which is not in $B$. In fact the product is the whole group of order $6$, while $BP_eB = B$ has order $2$.

*The step that fails.* $(BP_wB)(BP_{w'}B) = BP_w\,B\,P_{w'}B$, and the tempting argument now moves the middle $B$ past $P_w$ as if $P_wB = BP_w$. That would need $P_w$ to normalise $B$; but $N_G(B) = B$ ([[grp.linear.borel-self-normalising]]), and $P_w \in B$ only for $w = e$. What is true is statement 2 of the multiplication rule: the product of $C(s)$ and $C(w)$ can be a union of two cells.

<!-- unit: kind=false-statement id=grp.linear.false-lu-decomposition check=attacked,script -->
**False: "every invertible matrix is a product $LU$ of a lower triangular and an upper triangular matrix."**

*Why it is tempting.* Gaussian elimination seems to produce exactly this: the row operations that clear a column below its pivot are lower triangular, and what remains is upper triangular.

*Witness.* The swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, over any field. If it were $LU$ with $L$ lower and $U$ upper triangular, both would be invertible, so their diagonal entries would be non-zero; but the top left entry of $LU$ is $L_{11}U_{11} \ne 0$, and the top left entry of the swap is $0$.

*The step that fails.* Elimination without exchanging rows needs a non-zero pivot in the diagonal place at every stage, and an exchange of rows is not a lower triangular operation. The true statements are: $g$ is $LU$ if and only if its leading principal minors are all non-zero (Exercise 16); and every invertible $g$ is $L\,P_w\,U$ for exactly one permutation $w$. The second follows from [[grp.linear.bruhat]]: the lower triangular group is $B^- = P_{w_0}BP_{w_0}$ by statement 2 of [[grp.linear.permutation-matrices-and-inversions]], and if $P_{w_0}g = b\,P_v\,b'$ then $g = (P_{w_0}bP_{w_0})\,P_{w_0v}\,b'$. So the matrices with an $LU$ decomposition form one of $n!$ pieces, $B^-B = P_{w_0}C(w_0)$, a translate of the big cell.

<!-- unit: kind=false-statement id=grp.linear.false-normaliser-of-torus-over-f2 check=attacked,script -->
**False: "the normaliser of the diagonal subgroup $T$ in $GL_n(F)$ is the monomial group, for every field $F$" (the hypothesis $|F| \ge 3$ of statement 3 of [[grp.linear.monomial-group]], dropped).**

*Why it is tempting.* The proof seems to use only that conjugation by $g$ permutes the lines fixed by $T$, and the coordinate lines $\langle e_j \rangle$ look as if they are always the lines fixed by $T$.

*Witness.* Over $\mathbb{F}_2$ the only diagonal matrix with non-zero diagonal entries is $I$. So $T = \lbrace I \rbrace$, its normaliser is all of $GL_n(\mathbb{F}_2)$, and the monomial group is the group $W$ of permutation matrices, of order $n!$. For $n = 2$: $|W| = 2$ and $|GL_2(\mathbb{F}_2)| = 6$; for $n = 3$: $6$ and $168$.

*The step that fails.* The proof chooses $a \in F^\ast$ with $a \ne 1$ to show that a vector with two non-zero coordinates is not a common eigenvector of $T$. Over $\mathbb{F}_2$ there is no such $a$: every line is fixed by the trivial group $T$, and the lines fixed by $T$ no longer single out the coordinate lines.

<!-- unit: kind=false-statement id=grp.linear.false-double-cosets-equal-size check=attacked,script -->
**False: "all double cosets $BP_wB$ have the same number of elements" (so that their number would be $|G|/|B|$ or some other quotient of orders).**

*Why it is tempting.* All left cosets of $B$ have $|B|$ elements, and a double coset looks like a coset with a little more symmetry.

*Witness.* $GL_2(\mathbb{F}_2)$: $|B| = 2$ and $|BP_sB| = 4$ (the pair at the top). In $GL_2(\mathbb{F}_3)$ the sizes are $12$ and $36$, and $36$ does not even divide $48$.

*The step that fails.* The map $b \mapsto b\,g\,b'$ is a bijection from $B$ to $Bgb'$, but a double coset is a union of several right cosets $Bgb'$, and the number of them, $[B : B \cap g^{-1}Bg]$, depends on $g$. The sizes are given by [[grp.linear.bruhat-cell-size]]. This is the witness of [[grp.actions.false-double-cosets-have-equal-size]] under $GL_2(\mathbb{F}_2) \cong S_3$ ([[grp.linear.eg-gl2-f2-is-s3]]).

<!-- unit: kind=false-statement id=grp.linear.false-borel-is-maximal check=attacked,script -->
**False: "$B$ is a maximal subgroup of $GL_n(F)$."**

*Why it is tempting.* It is true for $n = 2$: there $GL_2(F) = B \cup BwB$, and a subgroup that contains $B$ and one element of $BwB$ contains all of $BwB$. One expects the stabiliser of a flag to be maximal as the stabiliser of a point is.

*Witness.* $GL_3(\mathbb{F}_2)$: $B$ has order $8$ and lies in the stabiliser $P_{\lbrace 2 \rbrace}$ of the point $\langle e_1 \rangle$, of order $24$, which is not the whole group of order $168$. The same inclusions $B < P_{\lbrace 2 \rbrace} < GL_3(F)$ are proper over every field.

*The step that fails.* For $n \ge 3$ there are more than two double cosets, and a subgroup can contain $B$ and some of the others without containing all. Equivalently, the action on flags is not primitive: the flags with a given point form a block. By [[grp.linear.parabolic-subgroups]] exactly $2^{n-1}$ subgroups contain $B$, and $B$ is maximal only for $n = 2$.

<!-- unit: kind=false-statement id=grp.linear.false-bruhat-factors-are-unique check=attacked,script -->
**False: "in $g = b\,P_w\,b'$ with $b, b' \in B$, the three factors are determined by $g$."**

*Why it is tempting.* The permutation $w$ is determined, and the algorithm seems to produce definite factors.

*Witness.* In $GL_2(\mathbb{F}_3)$, with $w = P_{s_1}$: $\mathrm{diag}(1, 2)\,w = w\,\mathrm{diag}(2, 1)$, so $w = \mathrm{diag}(1,2)\,w\,\mathrm{diag}(2,1)^{-1}$ is a second expression for $w = I\,w\,I$. And for $w = e$ every $g \in B$ is $b\,I\,(b^{-1}g)$ for each of the $|B|$ choices of $b$.

*The step that fails.* If $b\,P_w\,b' = g$ and $c \in B \cap P_wBP_w^{-1}$, then $(bc)\,P_w\,(P_w^{-1}c^{-1}P_w\,b')$ is another expression, and $B \cap P_wBP_w^{-1}$ always contains $T$. Only $w$ is determined. The factors become unique when the left one is restricted to $U_w$ ([[grp.linear.bruhat-normal-form]]); the number of expressions $b\,P_w\,b'$ of a given $g$ is $|B \cap P_wBP_w^{-1}|$, which over $\mathbb{F}_q$ is $(q-1)^n q^{N_0 - \ell(w)}$.

## Exercises

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $GL_2(\mathbb{F}_5)$ let $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and

$$g_1 = \begin{pmatrix} 2 & 3 \\ 1 & 3 \end{pmatrix}, \qquad g_2 = \begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix}, \qquad g_3 = \begin{pmatrix} 0 & 2 \\ 3 & 1 \end{pmatrix}.$$

(a) Which of these lie in $B$, and which in $BwB$?

(b) Write each one that lies in $BwB$ as $u\,w\,b$ with $u \in U$ and $b \in B$.

(c) In how many ways can $g_1$ be written as $b\,w\,b'$ with $b, b' \in B$?

<details>
<summary>Solution</summary>

**(a)** $g_2$ is upper triangular, so $g_2 \in B$. The lower left entries of $g_1$ and $g_3$ are $1$ and $3$, not zero, so $g_1, g_3 \in BwB$ by statement 2 of [[grp.linear.bruhat-gl2]].

**(b)** Use statement 3: for a matrix with rows $(\alpha, \beta)$ and $(\gamma, \delta)$, $u$ has the entry $\alpha/\gamma$ and $b = \begin{pmatrix} \gamma & \delta \\ 0 & -\Delta/\gamma \end{pmatrix}$.

For $g_1$: $\alpha/\gamma = 2$, $\Delta = 2 \cdot 3 - 3 \cdot 1 = 3$ and $-\Delta/\gamma = -3 = 2$. So

$$g_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix} w \begin{pmatrix} 1 & 3 \\ 0 & 2 \end{pmatrix}.$$

Check: $w \begin{pmatrix} 1 & 3 \\ 0 & 2 \end{pmatrix} = \begin{pmatrix} 0 & 2 \\ 1 & 3 \end{pmatrix}$, and adding twice the second row to the first gives $\begin{pmatrix} 2 & 8 \\ 1 & 3 \end{pmatrix} = g_1$, since $8 = 3$ in $\mathbb{F}_5$.

For $g_3$: $\alpha/\gamma = 0$, $\Delta = 0 - 6 = 4$, and $-\Delta/\gamma = -4/3 = 1/3 = 2$, because $3 \cdot 2 = 6 = 1$. So $g_3 = I \cdot w \begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix}$; indeed $w$ exchanges the two rows of $\begin{pmatrix} 3 & 1 \\ 0 & 2 \end{pmatrix}$.

**(c)** $16$. Fix one expression $g_1 = b_0\,w\,b_0'$. If $b\,w\,b' = b_0\,w\,b_0'$ then $c = b_0^{-1}b$ satisfies $c\,w = w\,b_0'b'^{-1}$, so $c \in B \cap wBw^{-1}$. A matrix in $wBw^{-1}$ is lower triangular (conjugating by $w$ exchanges the two rows and the two columns), so $c$ is diagonal. Conversely every diagonal $t$ gives the expression $(b_0t)\,w\,(w^{-1}t^{-1}w\,b_0')$, and different $t$ give different left factors. So the number of expressions is $|T| = 4 \cdot 4 = 16$. As a check: there are $80 \cdot 80 = 6400$ pairs $(b, b')$ and $|BwB| = 5 \cdot 80 = 400$ matrices, and $6400/400 = 16$.

**Techniques.** None from the registry. Parts (a) and (b) apply the formula of the theorem; part (c) describes the pairs giving one product as a coset of $B \cap wBw^{-1}$.

**Where else.** The same count for every $w$ is in [[grp.linear.false-bruhat-factors-are-unique]]; the formula for the size of a double coset that (c) re-derives is [[grp.cosets.double-coset-size]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** (a) Without reducing the matrices, find the permutation $w$ with $h \in BP_wB$, its length, and the number of elements of the cell, for

$$h_1 = \begin{pmatrix} 1 & 0 & 1 & 1 \\ 0 & 1 & 1 & 0 \\ 1 & 1 & 0 & 0 \\ 0 & 1 & 0 & 1 \end{pmatrix} \in GL_4(\mathbb{F}_2), \qquad h_2 = \begin{pmatrix} 0 & 1 & 2 \\ 1 & 1 & 0 \\ 2 & 2 & 1 \end{pmatrix} \in GL_3(\mathbb{F}_3).$$

(b) Now reduce $h_2$: find $u \in U_w$ and $b \in B$ with $h_2 = u\,P_w\,b$.

<details>
<summary>Solution</summary>

**(a)** Use statement 2 of [[grp.linear.bruhat]]: $w(j)$ is the largest $i$ for which the block in rows $i, \dots, n$ gains rank when column $j$ is added to columns $1, \dots, j - 1$.

**$h_1$.** Column $1$ is $(1, 0, 1, 0)$; its lowest non-zero entry is in row $3$, so $w(1) = 3$. Adding column $2$: row $4$ of the first two columns is $(0, 1)$, of rank $1$, while row $4$ of the first column alone is $(0)$; the rank of the block starting at row $4$ jumps, so $w(2) = 4$. Adding column $3$: rows $4$ alone, $(0, 1, 0)$, still rank $1$; rows $3, 4$, namely $(1, 1, 0)$ and $(0, 1, 0)$, rank $2$ as before; rows $2, 3, 4$, namely $(0, 1, 1), (1, 1, 0), (0, 1, 0)$, have determinant $1$, so rank $3$, up from $2$. So $w(3) = 2$, and then $w(4) = 1$. Thus $w = 3421$. The full table of ranks $r(i, j)$ is

| | $j = 1$ | $j = 2$ | $j = 3$ | $j = 4$ |
|---|---|---|---|---|
| $i = 1$ | $1$ | $2$ | $3$ | $4$ |
| $i = 2$ | $1$ | $2$ | $3$ | $3$ |
| $i = 3$ | $1$ | $2$ | $2$ | $2$ |
| $i = 4$ | $0$ | $1$ | $1$ | $1$ |

The inversions of $3421$ are all pairs except the first one $(3, 4)$: $\ell(w) = 5$. The cell has $2^5\,|B| = 32 \cdot 64 = 2048$ elements.

**$h_2$.** Column $1$ is $(0, 1, 2)$, lowest non-zero entry in row $3$: $w(1) = 3$. Adding column $2$: row $3$ is $(2, 2)$, rank $1$, no jump; rows $2, 3$ are $(1, 1), (2, 2)$, proportional, rank $1$, no jump; rows $1, 2, 3$ have rank $2$, up from $1$. So $w(2) = 1$ and $w(3) = 2$: $w = 312$, with $\ell(w) = 2$. Here $|B| = 2^3 \cdot 3^3 = 216$, and the cell has $3^2 \cdot 216 = 1944$ elements.

**(b)** Run the algorithm of [[grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots]] over $\mathbb{F}_3$.

Column $1$ is $(0, 1, 2)$: the pivot is the $2$ in row $3$. Above it, row $2$ has a $1$; add $1$ times row $3$ to row $2$ (multiply on the left by $E_{23}(1)$), since $1 + 2 = 0$. Row $2$ becomes $(0, 0, 1)$. To the right of the pivot, row $3$ is $(2, 2, 1)$: add $2$ times column $1$ to column $2$ ($2 + 2 \cdot 2 = 0$) and $1$ times column $1$ to column $3$ ($1 + 2 = 0$), that is, multiply on the right by $E_{12}(2)$ and then by $E_{13}(1)$. Column $1$ is zero outside row $3$, so only row $3$ changes:

$$m = \begin{pmatrix} 0 & 1 & 2 \\ 0 & 0 & 1 \\ 2 & 0 & 0 \end{pmatrix}.$$

Column $2$ is $(1, 0, 0)$: the pivot is the $1$ in row $1$, with nothing above it. To its right stands $2$: add $1$ times column $2$ to column $3$ (multiply on the right by $E_{23}(1)$). Column $3$ becomes $(0, 1, 0)$, and

$$E_{23}(1)\; h_2\; E_{12}(2)\,E_{13}(1)\,E_{23}(1) = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 2 & 0 & 0 \end{pmatrix} = P_w\,\mathrm{diag}(2, 1, 1), \qquad w = 312,$$

in agreement with (a). Solving for $h_2$, with $E_{ab}(c)^{-1} = E_{ab}(-c)$ and $-1 = 2$, $-2 = 1$ in $\mathbb{F}_3$:

$$h_2 = E_{23}(2)\; P_w\; b, \qquad b = \mathrm{diag}(2, 1, 1)\,E_{23}(2)\,E_{13}(2)\,E_{12}(1) = \begin{pmatrix} 2 & 2 & 1 \\ 0 & 1 & 2 \\ 0 & 0 & 1 \end{pmatrix}.$$

Check: $P_w$ has its ones in places $(3,1), (1,2), (2,3)$, so the rows of $P_wb$ are rows $2, 3, 1$ of $b$: $(0,1,2), (0,0,1), (2,2,1)$. Adding $2$ times the third to the second gives $(4, 4, 3) = (1, 1, 0)$, and the result is $h_2$. The left factor $E_{23}(2)$ lies in $U_w$: in the list $312$ the value $2$ stands to the right of $3$, so the place $(2, 3)$ is free (the place $(1,3)$ is free too, and $(1,2)$ is not). By [[grp.linear.bruhat-normal-form]] these $u$ and $b$ are the only ones.

**Techniques.** [[tech.separate-orbits-by-an-invariant]] (proposed) in (a): the corner ranks do not change under $B$ on either side, and on a permutation matrix they count ones. [[tech.reduce-to-the-identity-by-generators]] in (b).

**Where else.** [[grp.linear.bruhat.proof-ranks-of-corner-submatrices]]; the worked case over $\mathbb{F}_5$ in [[grp.linear.eg-reduce-a-matrix-over-f5]]; for another invariant that separates orbits, the collinearity of a triple in [[grp.linear.collinear-triples]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.03 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 3.** For each item, give an example or show that none exists.

(a) A finite group $\Gamma$, a subgroup $H$ and an element $g$ such that the number of elements of $HgH$ does not divide $|\Gamma|$.

(b) An $n$, a field $F$ and a matrix $g \in GL_n(F)$ such that $g$ and $g^{-1}$ lie in different double cosets of $B$.

(c) A matrix $g \in GL_2(F)$ such that $g$ and $g^{-1}$ lie in different double cosets of $B$.

<details>
<summary>Solution</summary>

**(a)** $\Gamma = GL_2(\mathbb{F}_2)$, $H = B$, $g = w$ the swap: $|BwB| = 4$ and $|\Gamma| = 6$. Under $GL_2(\mathbb{F}_2) \cong S_3$ this is $H = \langle (1\,2) \rangle$ and $g = (1\,3)$. Another example: $GL_2(\mathbb{F}_3)$, where $|BwB| = 36$ and the group has order $48$.

**(b)** $n = 3$, any field, $g = P_w$ with $w = 231$. Its inverse is $P_{w^{-1}}$ with $w^{-1} = 312 \ne w$, and by [[grp.linear.bruhat]] the cells $C(231)$ and $C(312)$ are disjoint. In general $(BP_wB)^{-1} = BP_w^{-1}B = BP_{w^{-1}}B$, so the inverses of the elements of $C(w)$ form the cell $C(w^{-1})$.

**(c)** None exists. By the formula in (b), inversion carries $C(w)$ to $C(w^{-1})$, and both elements of $S_2$ are their own inverses. Directly: the inverse of $\begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ has lower left entry $-\gamma/\Delta$, where $\Delta$ is the determinant, and this is zero exactly when $\gamma$ is.

**Techniques.** None from the registry. The examples are read off from the list of cells and their sizes.

**Where else.** [[grp.linear.false-double-cosets-equal-size]]; [[grp.actions.false-double-cosets-have-equal-size]]; for cosets, where the size always divides, [[grp.cosets.lagrange]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** (a) How many permutations in $S_4$ have each length $0, 1, \dots, 6$?

(b) List the sizes of the cells of $GL_4(\mathbb{F}_2)$, with the number of cells of each size, and check that they add up to the order of the group.

(c) What fraction of the elements of $GL_4(\mathbb{F}_2)$ lies in the big cell? What fraction of $GL_2(\mathbb{F}_q)$? For fixed $n$, what happens to the fraction of $GL_n(\mathbb{F}_q)$ in the big cell as $q$ grows?

<details>
<summary>Solution</summary>

**(a)** By statement 3 of [[grp.linear.bruhat-cell-size]], as an identity of polynomials,

$$\sum_{w \in S_4} x^{\ell(w)} = (1 + x)(1 + x + x^2)(1 + x + x^2 + x^3).$$

$(1 + x)(1 + x + x^2) = 1 + 2x + 2x^2 + x^3$, and multiplying by $1 + x + x^2 + x^3$ adds up each run of four consecutive coefficients of $1, 2, 2, 1$: the result is $1 + 3x + 5x^2 + 6x^3 + 5x^4 + 3x^5 + x^6$. So the numbers of permutations of lengths $0, \dots, 6$ are $1, 3, 5, 6, 5, 3, 1$ (total $24$).

**(b)** $|B| = 2^6 = 64$, and $|C(w)| = 64 \cdot 2^{\ell(w)}$:

| length | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ |
|---|---|---|---|---|---|---|---|
| size of each cell | $64$ | $128$ | $256$ | $512$ | $1024$ | $2048$ | $4096$ |
| number of cells | $1$ | $3$ | $5$ | $6$ | $5$ | $3$ | $1$ |

The total is $64\,(1 + 3 \cdot 2 + 5 \cdot 4 + 6 \cdot 8 + 5 \cdot 16 + 3 \cdot 32 + 64) = 64 \cdot 315 = 20160 = |GL_4(\mathbb{F}_2)|$, and $315 = 3 \cdot 7 \cdot 15$ is the number of complete flags of $\mathbb{F}_2^4$.

**(c)** For $GL_4(\mathbb{F}_2)$: $4096/20160 = 64/315$, about a fifth. In general the fraction is $q^{N_0}|B|/|G| = q^{N_0}/\prod_{i=1}^n [i]_q$. For $n = 2$ it is $q/(q + 1)$. Since $N_0 = 0 + 1 + \dots + (n-1)$,

$$\frac{q^{N_0}}{\prod_{i=1}^n [i]_q} = \prod_{i=1}^{n} \frac{q^{i-1}}{1 + q + \dots + q^{i-1}},$$

and each factor tends to $1$ as $q \to \infty$. So for fixed $n$ and large $q$ almost every invertible matrix lies in the big cell; for small $q$ this is far from true.

**Techniques.** None from the registry. The answers are read off from the polynomial identity and the sizes of the cells.

**Where else.** The identity is proved without matrices in Exercise 9; [[grp.linear.eg-the-big-cell]]; the count of flags in [[grp.linear.flag-action]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.05 form=compute marking=rule level=2 check=attacked -->
**Exercise 5.** For each of the six $w \in S_3$, say which entries above the diagonal must vanish for a matrix of $B_3(F)$ to lie in $B \cap P_wBP_w^{-1}$, and give the order of this group over $\mathbb{F}_q$. What does the group stabilise?

<details>
<summary>Solution</summary>

By statement 1 of [[grp.linear.bruhat-cell-size]], the entry in place $(k, l)$, $k < l$, must vanish exactly when $w^{-1}(k) > w^{-1}(l)$, that is, when the value $k$ stands to the right of the value $l$ in the list $w(1)w(2)w(3)$.

| $w$ | places that must be $0$ | order over $\mathbb{F}_q$ |
|---|---|---|
| $123$ | none | $(q-1)^3 q^3$ |
| $213$ | $(1,2)$ | $(q-1)^3 q^2$ |
| $132$ | $(2,3)$ | $(q-1)^3 q^2$ |
| $231$ | $(1,2)$, $(1,3)$ | $(q-1)^3 q$ |
| $312$ | $(1,3)$, $(2,3)$ | $(q-1)^3 q$ |
| $321$ | $(1,2)$, $(1,3)$, $(2,3)$ | $(q-1)^3$ |

For instance in $231$ the value $1$ stands to the right of $2$ and of $3$, and $2$ stands to the left of $3$. In each row the number of forced zeros is $\ell(w)$ and the order is $(q-1)^3 q^{3 - \ell(w)}$. For $w = 321$ the group is $T$.

$B$ is the stabiliser of $\mathcal{V}$ and $P_wBP_w^{-1}$ is the stabiliser of $P_w \cdot \mathcal{V}$ ([[grp.linear.flag-action]]), so $B \cap P_wBP_w^{-1}$ is the set of matrices fixing both flags, the standard one and the one spanned by $e_{w(1)}, e_{w(2)}, e_{w(3)}$ in this order. For $w = 321$ these are the flags of the basis read forwards and backwards, and a matrix fixing both fixes each $V_k \cap P_{w_0}V_{4-k} = \langle e_k \rangle$.

**Techniques.** [[tech.stabilise-a-flag]]: the intersection is recognised as the stabiliser of two flags.

**Where else.** [[grp.linear.bruhat-cell-size.proof-intersect-b-with-its-conjugate]]; the stabiliser of two points of the projective line in [[grp.linear.stabilisers-on-the-line]] is the case $n = 2$, $w = 21$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** True or false, for every $n \ge 2$, every field $F$ and every $w \in S_n$?

(a) $U\,P_w\,B = B\,P_w\,B$.

(b) $B\,P_w\,B = B\,P_{w^{-1}}\,B$.

(c) If $B\,P_w\,B$ is a subgroup of $GL_n(F)$, then $w = e$.

<details>
<summary>Solution</summary>

**(a) True.** $B = UT$ ([[grp.linear.borel-subgroup]]), and $TP_w = P_w(P_w^{-1}TP_w) = P_wT$ by statement 2 of [[grp.linear.permutation-matrices-and-inversions]]. So $BP_wB = U\,T\,P_w\,B = U\,P_w\,T\,B = U\,P_w\,B$.

**(b) False.** For $n = 3$ and $w = 231$, $w^{-1} = 312 \ne w$, and different permutations give disjoint cells ([[grp.linear.bruhat]]). The statement holds exactly when $w^2 = e$.

**(c) True.** A subgroup contains $I$, and $I \in B = C(e)$. The cells are pairwise disjoint, so a cell containing $I$ is $C(e)$, and then $w = e$ because different permutations give different cells.

**Techniques.** None from the registry. Each part applies a statement of the lesson directly.

**Where else.** For (c), compare: a coset $gH$ is a subgroup only if it is $H$ ([[grp.cosets.coset]]). For (a), the stronger statement with $U_w$ in place of $U$ and unique factors is [[grp.linear.bruhat-normal-form]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** The lines below, in the right order, prove that every $g \in GL_n(F)$ lies in $BP_wB$ for some permutation $w$. Two lines do not belong. Give the order, and name the two lines that do not belong.

- **A.** Add multiples of column $j$ to the columns to its right so as to clear the rest of row $w(j)$. This multiplies $m$ on the right by elements of $U$, and it changes only row $w(j)$, because column $j$ is now zero outside that row.
- **B.** After the last column, every row and every column of $m$ contains exactly one non-zero entry, so $m = P_w d$ with $d$ diagonal.
- **C.** If the entry of $m$ in place $(j, j)$ is zero, exchange row $j$ with a lower row whose entry in column $j$ is not zero.
- **D.** In column $j$, take as pivot the lowest non-zero entry, and call its row $w(j)$. By the property carried along, column $j$ is zero in the rows $w(1), \dots, w(j-1)$, so $w(j)$ is a new row.
- **E.** Set $m = g$ and treat the columns $j = 1, 2, \dots, n$ in turn, carrying along this property: each earlier column $k < j$ has exactly one non-zero entry, in a row $w(k)$, and that entry is the only non-zero entry of its row.
- **F.** Since $m = u_1\,g\,u_2$ with $u_1, u_2 \in U$, we get $g = u_1^{-1}\,P_w\,(d\,u_2^{-1}) \in BP_wB$.
- **G.** Add multiples of row $w(j)$ to the rows above it so as to clear the rest of column $j$. This multiplies $m$ on the left by elements of $U$, and it leaves columns $1, \dots, j-1$ alone, because row $w(j)$ is zero there.
- **H.** In column $j$, take as pivot the highest non-zero entry, and add multiples of its row to the rows below it so as to clear the rest of column $j$.

<details>
<summary>Solution</summary>

**Answer.** E, D, G, A, B, F. Lines C and H do not belong.

E sets up the procedure and the property that the later lines rely on. D chooses the pivot of column $j$ and needs that property. G must come before A: A's reason, that column $j$ is zero outside row $w(j)$, is what G achieves. After G and A the property holds for column $j$ as well, so the step can be repeated. B describes the end, and F turns it into the statement.

Line C is a row exchange, which is multiplication by a permutation matrix and not by an element of $B$; the whole point of the algorithm is to do without it. Line H adds multiples of a row to rows *below* it, which is multiplication on the left by a lower triangular matrix, again not an element of $B$.

**Techniques.** [[tech.reduce-to-the-identity-by-generators]]: the matrix is multiplied by elementary matrices of a fixed kind until it has a standard shape; here the kind is restricted to $U$, and the standard shapes are the monomial matrices.

**Where else.** This is [[grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots]]. Reduction with all elementary transvections allowed, ending at a diagonal matrix, is [[grp.linear.transvections-generate]]; the Euclidean algorithm as a reduction over $\mathbb{Z}$ is [[grp.linear.sl2-over-the-integers]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.08 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 8.** The following argument claims to show, without ranks, that the permutation $w$ with $g \in BP_wB$ is determined by $g$. Exactly one step is wrong. Which, and why?

> (1) Let $g = b\,P_w\,b'$ with $b, b' \in B$.
> (2) Multiplying on the right by $b'$ replaces each column by a non-zero multiple of itself plus a combination of earlier columns. So column $j$ of $P_wb'$ is a non-zero multiple of $e_{w(j)}$ plus a combination of $e_{w(1)}, \dots, e_{w(j-1)}$.
> (3) Multiplying on the left by $b$ replaces each row by a non-zero multiple of itself plus a combination of lower rows. So it does not change the row in which a column has its lowest non-zero entry.
> (4) By (2), the lowest non-zero entry of column $1$ of $P_wb'$ is in row $w(1)$; by (3) the same holds for $g$.
> (5) By (2), the lowest non-zero entry of column $j$ of $P_wb'$ is in row $w(j)$, for every $j$; by (3) the same holds for $g$.
> (6) So $w(j)$ is the row of the lowest non-zero entry of column $j$ of $g$, for every $j$, and $w$ is determined by $g$.

<details>
<summary>Solution</summary>

**Answer.** Step (5).

Step (2) says that column $j$ of $P_wb'$ is $c\,e_{w(j)} + \sum_{k < j} c_k e_{w(k)}$ with $c \ne 0$. Its lowest non-zero entry is in row $w(j)$ only if no $k < j$ has $c_k \ne 0$ and $w(k) > w(j)$. For $j = 1$ there are no earlier columns, so (4) is correct; for $j \ge 2$ the claim is false. A witness: $n = 2$, $w = 21$, and $g = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, which lies in $BP_wB$ because its lower left entry is not zero. Column $2$ of $g$ is $(0, 1)$, with its lowest non-zero entry in row $2$, while $w(2) = 1$.

Steps (2) and (3) are correct, and (6) follows correctly from (5). The quantity "row of the lowest non-zero entry of each column" is unchanged by left multiplication by $B$ but not by right multiplication, so it is not an invariant of the double coset. The correct invariants are the ranks of the corner blocks ([[grp.linear.bruhat.proof-ranks-of-corner-submatrices]]): they look at the first $j$ columns together, and so do not notice that earlier columns have been added to column $j$. The algorithm gets the right answer because it first clears each pivot row to the right.

**Techniques.** [[tech.separate-orbits-by-an-invariant]] (proposed): a proposed invariant is tested against both multiplications.

**Where else.** [[grp.linear.bruhat.proof-relative-position-of-two-flags]], where the invariant is the dimension of $V_i \cap gV_j$; a wrong step of the same kind about points in general position is [[x.grp.linear.projective-space.11]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.09 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 9.** The following argument proves, with no matrices, that for every $n \ge 1$

$$I_n(x) := \sum_{w \in S_n} x^{\ell(w)} = \prod_{i=1}^{n} (1 + x + \dots + x^{i-1}).$$

One step is missing. Supply it, with its proof.

> The proof is by induction on $n$; $I_1(x) = 1$. Let $n \ge 2$. Write $w \in S_n$ as the list $w(1), \dots, w(n)$. Removing the value $n$ from the list leaves a list of $1, \dots, n-1$, that is, an element $w' \in S_{n-1}$; let $k \in \lbrace 0, \dots, n-1 \rbrace$ be the number of entries standing to the right of $n$ in the list of $w$. Then $w \mapsto (w', k)$ is a bijection from $S_n$ to $S_{n-1} \times \lbrace 0, \dots, n-1 \rbrace$, since $n$ can be put back in exactly one way with $k$ entries to its right.
>
> [Missing step.]
>
> Hence $I_n(x) = \sum_{w'} \sum_{k=0}^{n-1} x^{\ell(w') + k} = I_{n-1}(x)\,(1 + x + \dots + x^{n-1})$, and the formula follows from the induction hypothesis.

<details>
<summary>Solution</summary>

**The missing step.** $\ell(w) = \ell(w') + k$.

*Proof.* An inversion of $w$ is a pair of positions $i < j$ with $w(i) > w(j)$. Sort the inversions by whether the value $n$ is involved. If neither $w(i)$ nor $w(j)$ is $n$, the two values also occur in the list of $w'$, in the same order, so these inversions correspond exactly to the inversions of $w'$: there are $\ell(w')$ of them. If one of the values is $n$, it must be $w(i)$, the left one, because $n$ is larger than every other value; and then every position $j$ to the right of $n$ gives an inversion. There are $k$ such positions. $\blacksquare$

**Techniques.** [[tech.count-by-successive-choices]]: the permutation is built by inserting the values one at a time, and the contribution of each insertion to the length is independent of the earlier ones.

**Where else.** [[grp.linear.bruhat-cell-size]] proves the same identity by counting flags; the definition of inversions is [[grp.permutations.inversions]]; the same insertion argument gives $|S_n| = n!$ on putting $x = 1$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $\Gamma$ be a group, $H$ a subgroup, and $X$ the set of left cosets of $H$, on which $\Gamma$ acts by left multiplication. Let $\Gamma$ act on $X \times X$ by $g \cdot (x, y) = (g \cdot x, g \cdot y)$.

(a) Show that $(aH, cH) \mapsto Ha^{-1}cH$ is well defined, and that it induces a bijection from the set of orbits of $\Gamma$ on $X \times X$ to the set of double cosets of $H$ in $\Gamma$.

(b) Suppose $H \ne \Gamma$. Show that for any two ordered pairs of distinct points of $X$ some element of $\Gamma$ carries the first pair to the second, if and only if $H$ has exactly two double cosets in $\Gamma$.

(c) What do (a) and (b) say for $\Gamma = GL_n(F)$ and $H = B$, when $n = 2$ and when $n \ge 3$?

<details>
<summary>Solution</summary>

**(a)** *Well defined.* If $aH = a'H$ and $cH = c'H$, then $a' = ah$ and $c' = ch'$ with $h, h' \in H$, and $Ha'^{-1}c'H = Hh^{-1}a^{-1}ch'H = Ha^{-1}cH$.

*Constant on orbits.* $(gaH, gcH) \mapsto H(ga)^{-1}(gc)H = Ha^{-1}cH$.

*Onto.* $(H, gH) \mapsto HgH$.

*Injective on orbits.* Suppose $Ha^{-1}cH = Ha'^{-1}c'H$. Then $a'^{-1}c' = h\,a^{-1}c\,h'$ for some $h, h' \in H$. Put $g = a'ha^{-1}$. Then $g \cdot aH = a'hH = a'H$, and $g \cdot cH = a'ha^{-1}cH = c'h'^{-1}H = c'H$. So $(a'H, c'H)$ is in the orbit of $(aH, cH)$.

**(b)** The action on $X$ is transitive, so the diagonal $\lbrace (x, x) : x \in X \rbrace$ is one orbit on $X \times X$; under the bijection of (a) it corresponds to the double coset $Ha^{-1}aH = H$. Since $H \ne \Gamma$, $X$ has at least two points, so the set of pairs of distinct points is not empty; it is a union of orbits. The condition in (b) says that it is a single orbit, that is, that $\Gamma$ has exactly two orbits on $X \times X$; by (a) this is the same as $H$ having exactly two double cosets.

**(c)** For $H = B$, $X$ is the set of complete flags ([[grp.linear.flag-action]]). For $n = 2$ the flags are the points of the projective line, and $B$ has two double cosets ([[grp.linear.bruhat-gl2]]): so $GL_2(F)$ carries any ordered pair of distinct points of the projective line to any other. For $n \ge 3$ there are $n! > 2$ double cosets ([[grp.linear.bruhat]]), so the action on complete flags is transitive but pairs of distinct flags fall into $n! - 1$ orbits, one for each $w \ne e$: this is the last sentence of statement 3 of the theorem, obtained from statement 1.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]]: the orbits of $\Gamma$ on pairs are the orbits of the point stabiliser $H$ on $X$, and these are the double cosets. [[tech.act-on-cosets]] for the set $X$.

**Where else.** [[grp.actions.double-cosets]] and [[grp.actions.orbits-on-pairs]] state the general facts; [[grp.linear.psl2-two-transitive]] and [[grp.linear.sl-two-transitive-on-points]] are 2-transitivity proved directly; [[grp.linear.bruhat.proof-relative-position-of-two-flags]] is (a) used in the other direction.

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.11 form=compute marking=rule level=2 check=attacked -->
**Exercise 11.** In $GL_2(\mathbb{F}_q)$ let $C = BwB$ be the set of matrices with non-zero lower left entry.

(a) How many ordered pairs $(x, y)$ with $x, y \in C$ have $xy \in B$?

(b) Two elements of $C$ are chosen independently and uniformly at random. What is the probability that their product is upper triangular?

(c) Is every element of $GL_2(\mathbb{F}_q)$ a product of two elements of $C$?

<details>
<summary>Solution</summary>

**(a)** Fix $x \in C$. Then $xy \in B$ if and only if $y \in x^{-1}B$. Now $x^{-1} \in C$, since the inverse of a matrix with non-zero lower left entry has non-zero lower left entry (Exercise 3(c)), and $x^{-1}B \subseteq CB = C$. So all $|B|$ elements $y$ of the coset $x^{-1}B$ lie in $C$, and they are exactly the $y \in C$ with $xy \in B$. The number of pairs is $|C|\,|B| = q\,|B|^2 = q^3(q-1)^4$.

**(b)** $|C|\,|B| / |C|^2 = |B|/|C| = 1/q$.

**(c)** Yes. The set $CC$ of products satisfies $B(CC)B = CC$, so it is a union of double cosets, that is, it is $B$, $C$ or the whole group. By (a) it contains elements of $B$. Among the $|C|^2 = q^2|B|^2$ pairs only $q|B|^2$ have product in $B$, and $q^2 > q$; so some product lies in $C$. Hence $CC = B \cup C = GL_2(\mathbb{F}_q)$. This is statement 3 of [[grp.linear.bn-pair-of-gl]] for $n = 2$.

**Techniques.** None from the registry. Part (a) counts the solutions $y$ of $xy \in B$ as a coset; part (c) uses that a set stable under $B$ on both sides is a union of double cosets.

**Where else.** [[grp.linear.false-double-cosets-multiply]]; the same computation for a subgroup $H$ of index $2$ in place of $B$, where the product of two elements outside $H$ always lies in $H$, is [[grp.cosets.index-two-parity]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $n \ge 2$, and let $T$ and $N$ be the diagonal and the monomial subgroups of $G = GL_n(F)$.

(a) Suppose $F$ has at least three elements. Prove that the centraliser $C_G(T)$ is $T$, and deduce that $N_G(T)/C_G(T) \cong S_n$.

(b) What are $C_G(T)$ and $N_G(T)/C_G(T)$ when $F = \mathbb{F}_2$?

(c) Prove that $N$ is not a normal subgroup of $GL_n(F)$, for any field $F$.

<details>
<summary>Solution</summary>

**(a)** $T$ is abelian, so $T \le C_G(T)$. Let $g$ commute with every element of $T$. Fix $i$, choose $a \in F^\ast$ with $a \ne 1$, and let $t$ be the diagonal matrix with $a$ in place $i$ and $1$ elsewhere. Multiplying $g$ on the right by $t$ multiplies column $i$ by $a$; multiplying on the left by $t$ multiplies row $i$ by $a$. For $k \ne i$ the entry in place $(k, i)$ of $gt$ is $a\,g_{ki}$ and that of $tg$ is $g_{ki}$. From $gt = tg$ and $a \ne 1$ we get $g_{ki} = 0$. This holds for all $k \ne i$ and all $i$, so $g$ is diagonal. Hence $C_G(T) = T$.

By statement 3 of [[grp.linear.monomial-group]], $N_G(T) = N$, and by statement 1, $N/T \cong W \cong S_n$.

**(b)** Over $\mathbb{F}_2$, $T = \lbrace I \rbrace$, so $C_G(T) = N_G(T) = G$ and the quotient is trivial ([[grp.linear.false-normaliser-of-torus-over-f2]]).

**(c)** The matrix $P_{s_1}$ is monomial. Conjugate it by $E_{12}(1)$: in the upper left $2 \times 2$ corner,

$$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 1 & -1 \end{pmatrix},$$

and outside this corner the conjugate agrees with the identity matrix. Its second row has two non-zero entries, $1$ and $-1$, in every field. So $E_{12}(1)\,P_{s_1}\,E_{12}(1)^{-1} \notin N$.

**Techniques.** None from the registry. Part (a) tests commutation against one well-chosen diagonal matrix for each coordinate and compares entries; part (c) is one conjugation.

**Where else.** The same comparison of entries, against elementary matrices, finds the centre in [[grp.linear.centraliser-of-elementary-matrices]] and [[grp.linear.centre-of-gl]]; a diagonal subgroup that is not normal in $B$ is [[grp.linear.false-diagonal-normal-in-triangular]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** List all subgroups of $GL_4(\mathbb{F}_2)$ that contain the group $B$ of upper triangular matrices: for each, give its block shape and its order. Which of them are maximal subgroups of $GL_4(\mathbb{F}_2)$? How many of them contain the permutation matrix $P_{s_2}$ that exchanges $e_2$ and $e_3$?

<details>
<summary>Solution</summary>

By [[grp.linear.parabolic-subgroups]] there are $2^3 = 8$, one for each $J \subseteq \lbrace 1, 2, 3 \rbrace$; the cuts between blocks are after the $k \notin J$. Over $\mathbb{F}_2$, $|GL_1| = 1$, $|GL_2| = 6$, $|GL_3| = 168$, and the order is the product of the orders of the diagonal blocks times $2$ to the number of entries in the blocks above them.

| $J$ | block sizes | order |
|---|---|---|
| $\emptyset$ | $1, 1, 1, 1$ | $2^6 = 64$ |
| $\lbrace 1 \rbrace$ | $2, 1, 1$ | $6 \cdot 2^5 = 192$ |
| $\lbrace 2 \rbrace$ | $1, 2, 1$ | $6 \cdot 2^5 = 192$ |
| $\lbrace 3 \rbrace$ | $1, 1, 2$ | $6 \cdot 2^5 = 192$ |
| $\lbrace 1, 3 \rbrace$ | $2, 2$ | $6 \cdot 6 \cdot 2^4 = 576$ |
| $\lbrace 1, 2 \rbrace$ | $3, 1$ | $168 \cdot 2^3 = 1344$ |
| $\lbrace 2, 3 \rbrace$ | $1, 3$ | $168 \cdot 2^3 = 1344$ |
| $\lbrace 1, 2, 3 \rbrace$ | $4$ | $20160$ |

As a check with the second formula: $|P_{\lbrace 1, 3 \rbrace}| = 64 \sum_{w \in W_J} 2^{\ell(w)}$ with $W_J = \lbrace e, s_1, s_3, s_1s_3 \rbrace$ of lengths $0, 1, 1, 2$, which gives $64 \cdot 9 = 576$.

The maximal ones are those with $|J| = 2$: the stabilisers of $V_2$ (order $576$), of $V_3$ (order $1344$) and of $V_1$ (order $1344$). They are maximal subgroups of the whole group, not only among the subgroups containing $B$, because any subgroup containing one of them contains $B$.

$P_{s_2} \in P_J$ exactly when $2 \in J$: four of the eight.

**Techniques.** [[tech.stabilise-a-flag]]: each group is the stabiliser of part of the standard flag, and its order is read from the block shape.

**Where else.** [[grp.linear.eg-four-subgroups-above-b-in-gl3]]; the stabiliser of a line of $P^3(\mathbb{F}_2)$, of order $576$, appears in [[x.grp.linear.projective-space.14]]; the stabiliser of a point in [[grp.linear.point-stabiliser-structure]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $q$ be a power of the prime $p$ and $G = GL_n(\mathbb{F}_q)$. Use only the following two facts about $U$ and $B$: the order of $U$ is the largest power of $p$ dividing $|G|$, and $N_G(U) = B$.

(a) Show that $U$ is the only subgroup of $B$ of order $|U|$.

(b) Deduce that $N_G(B) = B$.

(c) Your argument for (b) proves a statement about any finite group $\Gamma$, a prime $p$ and a subgroup $P$ whose order is the largest power of $p$ dividing $|\Gamma|$. State it and say what changes in the proof.

<details>
<summary>Solution</summary>

**(a)** $U$ is normal in $B = N_G(U)$. Let $S \le B$ have order $|U|$. Then $S$ and $U$ are Sylow $p$-subgroups of $B$, since $|U|$ is the largest power of $p$ dividing $|G|$ and so also the largest dividing $|B|$. Sylow $p$-subgroups of $B$ are conjugate in $B$ ([[grp.sylow.conjugacy]]), so $S = bUb^{-1}$ for some $b \in B$, and $bUb^{-1} = U$ because $U \trianglelefteq B$.

**(b)** Let $g \in N_G(B)$. Then $gUg^{-1} \le gBg^{-1} = B$, and $gUg^{-1}$ has order $|U|$. By (a), $gUg^{-1} = U$, so $g \in N_G(U) = B$. The other inclusion $B \le N_G(B)$ always holds.

**(c)** *Statement.* If $P$ is a Sylow $p$-subgroup of a finite group $\Gamma$ and $M = N_\Gamma(P)$, then $N_\Gamma(M) = M$. *Proof.* Nothing changes: $P$ is normal in $M$, hence the only Sylow $p$-subgroup of $M$; an element $g$ normalising $M$ carries $P$ to a subgroup of $M$ of the same order, which is $P$; so $g \in N_\Gamma(P) = M$. This is [[grp.sylow.normaliser-self-normalising]]. So over a finite field the equality $N_G(B) = B$ is a general fact about Sylow normalisers, once $N_G(U) = B$ is known; over an infinite field there are no Sylow subgroups to appeal to, and the proof by flags in [[grp.linear.borel-self-normalising]] is needed.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]]: $U$ is the only Sylow $p$-subgroup of $B$, so whatever normalises $B$ normalises $U$.

**Where else.** [[grp.sylow.normaliser-self-normalising]]; that a normal Sylow subgroup is the only subgroup of its order rests on [[grp.sylow.conjugacy]]; the proof by flags is in [[grp.linear.borel-self-normalising.proof-recover-the-flag-from-the-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.15 form=compute marking=rule level=3 check=attacked -->
**Exercise 15.** (a) How many Sylow $3$-subgroups has $GL_3(\mathbb{F}_3)$? How many Sylow $2$-subgroups has $GL_4(\mathbb{F}_2)$? How many Sylow $5$-subgroups has $GL_2(\mathbb{F}_5)$, and how many Sylow $2$-subgroups has $GL_2(\mathbb{F}_4)$?

(b) Let $q$ be a power of the prime $p$. How many Sylow $p$-subgroups of $GL_3(\mathbb{F}_q)$ contain the matrix $t = E_{13}(1)$?

(c) Check the answer to (b) for $q = 2$ by an independent argument. You may use that $GL_3(\mathbb{F}_2)$ has $21$ elements of order $2$, all conjugate, and that $U_3(\mathbb{F}_2)$ is dihedral of order $8$.

<details>
<summary>Solution</summary>

**(a)** By statement 3 of [[grp.linear.borel-self-normalising]] the number is the number of complete flags, $\prod_{i=1}^n [i]_q$: for $GL_3(\mathbb{F}_3)$, $(1 + 3)(1 + 3 + 9) = 52$; for $GL_4(\mathbb{F}_2)$, $3 \cdot 7 \cdot 15 = 315$; for $GL_2(\mathbb{F}_5)$, $6$; for $GL_2(\mathbb{F}_4)$, $5$. Each is congruent to $1$ modulo the prime: $52 = 3 \cdot 17 + 1$, $315$ is odd, $6 = 5 + 1$, $5$ is odd.

**(b)** $2q + 1$.

*Step 1: $t$ lies in a Sylow $p$-subgroup $S$ if and only if $t$ fixes the flag fixed by $S$.* Write $S = gUg^{-1}$; the flag fixed by $S$ is $g \cdot \mathcal{V}$. If $t \in S$ then $t$ fixes $g \cdot \mathcal{V}$. Conversely, suppose $t$ fixes $g \cdot \mathcal{V}$. Then $t' = g^{-1}tg$ fixes $\mathcal{V}$, so $t' \in B$. Now $t^p = E_{13}(p) = I$, so $t'^p = I$. The image of $t'$ in $B/U \cong T$ has order dividing $p$ and dividing $|T| = (q-1)^3$, which is prime to $p$; so the image is trivial, $t' \in U$, and $t \in gUg^{-1} = S$.

So the answer is the number of complete flags $(L, M)$, a line $L$ inside a plane $M$ of $\mathbb{F}_q^3$, with $tL = L$ and $tM = M$.

*Step 2: the lines and planes fixed by $t$.* For a vector $x$, $tx = x + x_3e_1$. If $x_3 \ne 0$ then $tx - x$ is a non-zero multiple of $e_1$, which is not proportional to $x$; so $tx \notin \langle x \rangle$. If $x_3 = 0$ then $tx = x$. So the lines fixed by $t$ are the lines inside $V_2$. A plane $M$ is fixed if and only if $(t - I)M \subseteq M$, and $(t - I)M$ is $0$ if $M = V_2$ and $\langle e_1 \rangle$ otherwise. So the planes fixed by $t$ are those that contain $e_1$ ($V_2$ is one of them).

*Step 3: count the flags.* If $L = \langle e_1 \rangle$, then $M$ may be any plane containing $e_1$: there are $q + 1$ of them, by the count in Proof B of [[grp.linear.flag-action]] with $n = 3$ and $k = 2$: a line of $\mathbb{F}_q^3$ lies in $[2]_q = q + 1$ planes. If $L \ne \langle e_1 \rangle$, then $L$ is one of the other $q$ lines of $V_2$, and a plane containing both $L$ and $e_1$ is $V_2$: one flag for each such $L$. In all $(q + 1) + q = 2q + 1$ flags.

**(c)** For $q = 2$ the answer is $5$. Count the pairs $(x, S)$ with $S$ a Sylow $2$-subgroup and $x \in S$ of order $2$. There are $21$ Sylow $2$-subgroups, each dihedral of order $8$ and so containing $5$ elements of order $2$ (four reflections and the half-turn): $105$ pairs. On the other side there are $21$ elements of order $2$, all conjugate, so each lies in the same number $m$ of Sylow $2$-subgroups: $21m = 105$, $m = 5 = 2 \cdot 2 + 1$.

**Techniques.** [[tech.interpret-the-fixed-points]]: "$t$ lies in the Sylow subgroup belonging to a flag" is translated into "$t$ fixes the flag". [[tech.stabilise-a-flag]] for the correspondence between Sylow subgroups and flags. [[tech.count-two-ways]] in (c).

**Where else.** [[grp.linear.borel-self-normalising]]; the flags of the Fano plane as Sylow $2$-subgroups in [[x.grp.linear.projective-space.18]]; the $21$ involutions in [[grp.linear.eg-counting-transvections]] and the dihedral group in [[grp.linear.eg-heisenberg-over-f2-is-d4]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** For $g \in GL_n(F)$ and $1 \le k \le n$, the $k$-th *leading principal minor* of $g$ is the determinant of the block in rows $1, \dots, k$ and columns $1, \dots, k$.

(a) Prove that $g = LU$ for some lower triangular $L$ and upper triangular $U$ if and only if all leading principal minors of $g$ are non-zero.

(b) Prove that $L$ and $U$ are determined by $g$ if $L$ is required to have $1$ on the diagonal.

(c) Over $\mathbb{F}_q$, how many matrices in $GL_n(\mathbb{F}_q)$ have such a decomposition? Compare with the size of the big cell.

<details>
<summary>Solution</summary>

**(a)** *If $g = LU$.* Both factors are invertible. Split off the first $k$ rows and columns: $L = \begin{pmatrix} L_1 & 0 \\ \ast & \ast \end{pmatrix}$ and $U = \begin{pmatrix} U_1 & \ast \\ 0 & \ast \end{pmatrix}$, so the leading $k \times k$ block of $LU$ is $L_1U_1$, a product of two triangular matrices with non-zero diagonal entries. Its determinant is not zero.

*If the minors are non-zero.* Induction on $n$; for $n = 1$, $g = (1)(g)$. Let $n \ge 2$ and write

$$g = \begin{pmatrix} A & x \\ y & d \end{pmatrix},$$

with $A$ of size $n - 1$, $x$ a column, $y$ a row and $d$ a scalar. The leading principal minors of $A$ are the first $n - 1$ of $g$, so $A$ is invertible and, by induction, $A = L'U'$ with $L'$ lower and $U'$ upper triangular, both invertible. Then

$$\begin{pmatrix} L' & 0 \\ yU'^{-1} & 1 \end{pmatrix} \begin{pmatrix} U' & L'^{-1}x \\ 0 & d - yA^{-1}x \end{pmatrix} = \begin{pmatrix} L'U' & x \\ y & yU'^{-1}L'^{-1}x + d - yA^{-1}x \end{pmatrix} = g,$$

because $U'^{-1}L'^{-1} = A^{-1}$. The first factor is lower triangular and the second upper triangular.

**(b)** If $L_1U_1 = L_2U_2$ with $L_1, L_2 \in U^-$ and $U_1, U_2 \in B$, then $L_2^{-1}L_1 = U_2U_1^{-1}$ is lower unitriangular and upper triangular, hence $I$.

**(c)** The set in question is $B^-B$, where $B^-$ is the lower triangular group. $|B^-| = |B|$, and $B^- \cap B = T$. By the product formula ([[grp.cosets.product-formula]]),

$$|B^-B| = \frac{|B^-|\,|B|}{|B^- \cap B|} = \frac{|B|^2}{|T|} = (q-1)^n q^{2N_0} = q^{N_0}\,|B|.$$

This is the size of the big cell ([[grp.linear.bruhat-cell-size]] with $\ell(w_0) = N_0$). The two sets are translates of each other: $B^- = P_{w_0}BP_{w_0}$, so $B^-B = P_{w_0}\,(BP_{w_0}B)$, as in [[grp.linear.false-lu-decomposition]]. Reversing the order of the rows turns leading principal minors into lower left corner minors, up to sign, which matches [[grp.linear.eg-the-big-cell]].

**Techniques.** None from the registry. Part (a) is an induction on $n$ with an explicit block factorisation; (b) uses $U^- \cap B = \lbrace I \rbrace$, as in the uniqueness half of the normal form; (c) applies the product formula.

**Where else.** [[grp.linear.bruhat-normal-form]] (the same uniqueness argument); [[grp.linear.false-lu-decomposition]]; the product formula in [[grp.cosets.product-formula]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $q$ be a power of the prime $p$, and let $U = U_n(\mathbb{F}_q)$ act on the set $\mathcal{F}$ of complete flags of $\mathbb{F}_q^n$.

(a) Show that the orbit of the flag $P_w \cdot \mathcal{V}$ under $U$ is also its orbit under $B$, that it has $q^{\ell(w)}$ elements, and that these $n!$ orbits are all the orbits of $U$ on $\mathcal{F}$.

(b) Show that $u \mapsto uP_w \cdot \mathcal{V}$ is a bijection from $U_w$ to the orbit of $P_w \cdot \mathcal{V}$.

(c) Deduce, without using any formula for the number of flags, that $|\mathcal{F}| \equiv 1 \pmod p$.

<details>
<summary>Solution</summary>

Identify $\mathcal{F}$ with the left cosets of $B$ by $gB \leftrightarrow g \cdot \mathcal{V}$ ([[grp.linear.flag-action]]).

**(a)** $B = UT$, and for $t \in T$, $tP_w = P_w(P_w^{-1}tP_w)$ with $P_w^{-1}tP_w \in T \le B$; so $tP_w \cdot \mathcal{V} = P_w \cdot \mathcal{V}$. Hence $B \cdot (P_w \cdot \mathcal{V}) = UT \cdot (P_w \cdot \mathcal{V}) = U \cdot (P_w \cdot \mathcal{V})$. The orbit of the coset $P_wB$ under $B$ is the set of cosets $bP_wB$, $b \in B$, that is, the set of left cosets of $B$ contained in $BP_wB$. Their number is $|BP_wB|/|B| = q^{\ell(w)}$ by [[grp.linear.bruhat-cell-size]]. Every coset $gB$ lies in exactly one cell ([[grp.linear.bruhat]]), so every flag lies in exactly one of these orbits.

**(b)** By (a) and its proof, the orbit is the set of cosets $gB \subseteq BP_wB$. By [[grp.linear.bruhat-normal-form]] every $g \in BP_wB$ is $uP_wb$ with $u \in U_w$, so $gB = uP_wB$: the map is onto. If $uP_wB = u'P_wB$ with $u, u' \in U_w$, then $uP_w = u'P_wb$ for some $b \in B$, and the uniqueness in the normal form (applied to the element $uP_w = u\,P_w\,I$) gives $u = u'$. So the map is injective. In particular the orbit has $|U_w| = q^{\ell(w)}$ elements, which proves the count in (a) a second time.

**(c)** $U$ has order $q^{N_0}$, a power of $p$. When a group of prime-power order acts on a finite set, the number of fixed points is congruent to the size of the set modulo $p$ ([[grp.actions.fixed-point-congruence]]). A fixed point is an orbit with one element. By (a) the orbits have sizes $q^{\ell(w)}$, and $q^{\ell(w)} = 1$ only for $\ell(w) = 0$, that is, $w = e$. So $U$ fixes exactly one flag, and $|\mathcal{F}| \equiv 1 \pmod p$. (That $U$ fixes only $\mathcal{V}$ is statement 1 of [[grp.linear.borel-self-normalising]], found here by counting.)

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]]: the action of $G$ on flags is restricted to $B$ and to $U$, and the orbits are the double cosets. [[tech.count-fixed-points-mod-p]] in (c). [[tech.rewrite-to-a-normal-form]] in (b), where the normal form gives one representative for each point of the orbit.

**Where else.** [[grp.actions.fixed-point-congruence]]; the same congruence gives $n_p \equiv 1$ in [[grp.sylow.counting]], and here $|\mathcal{F}|$ is the number of Sylow $p$-subgroups; the orbits of $B$ on the points of the projective line, of sizes $1$ and $q$, are the case $n = 2$ ([[grp.linear.bruhat-gl2.proof-two-orbits-on-pairs-of-points]]).

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.18 form=true-false marking=rule level=3 check=attacked -->
**Exercise 18.** True or false?

(a) Every proper subgroup of $GL_3(\mathbb{F}_3)$ that contains $B_3(\mathbb{F}_3)$ is solvable.

(b) Every proper subgroup of $GL_3(\mathbb{F}_4)$ that contains $B_3(\mathbb{F}_4)$ is solvable.

<details>
<summary>Solution</summary>

By [[grp.linear.parabolic-subgroups]] the proper subgroups containing $B$ are $B$, $P_{\lbrace 1 \rbrace}$ and $P_{\lbrace 2 \rbrace}$, over any field. $B$ is solvable ([[grp.linear.triangular-group-solvable]]).

*The structure of $P = P_{\lbrace 2 \rbrace}$.* Its elements are the block matrices $\begin{pmatrix} a & r \\ 0 & A \end{pmatrix}$ with $a \in F^\ast$, $r$ a row of length $2$ and $A \in GL_2(F)$. Multiplying two of them multiplies the entries $a$ and multiplies the blocks $A$, so $\begin{pmatrix} a & r \\ 0 & A \end{pmatrix} \mapsto (a, A)$ is a homomorphism from $P$ onto $F^\ast \times GL_2(F)$. Its kernel $K$ consists of the matrices with $a = 1$, $A = I$, and $\begin{pmatrix} 1 & r \\ 0 & I \end{pmatrix}\begin{pmatrix} 1 & r' \\ 0 & I \end{pmatrix} = \begin{pmatrix} 1 & r + r' \\ 0 & I \end{pmatrix}$, so $K$ is abelian. In the same way $P_{\lbrace 1 \rbrace}$ maps onto $GL_2(F) \times F^\ast$ with an abelian kernel. A group with a solvable normal subgroup and solvable quotient is solvable, and quotients and subgroups of solvable groups are solvable ([[grp.solvable.closure-properties]]). So $P_{\lbrace 1 \rbrace}$ and $P_{\lbrace 2 \rbrace}$ are solvable if and only if $GL_2(F)$ is.

**(a) True.** $GL_2(\mathbb{F}_3)$ is solvable: its centre $Z$ has order $2$, and $GL_2(\mathbb{F}_3)/Z = PGL_2(\mathbb{F}_3)$ has order $24$ and acts faithfully on the four points of the projective line, so it is isomorphic to $S_4$ ([[grp.linear.eg-lines-over-f2-and-f3]]), which is solvable ([[grp.zoo.s4]]). An abelian normal subgroup with solvable quotient gives a solvable group.

**(b) False.** $GL_2(\mathbb{F}_4)$ contains $SL_2(\mathbb{F}_4)$, which is perfect ([[grp.linear.sl-perfect]]) and not trivial; a perfect non-trivial group is not solvable, since its derived series never moves. So $GL_2(\mathbb{F}_4)$ is not solvable, and neither is $P_{\lbrace 2 \rbrace} \le GL_3(\mathbb{F}_4)$, which has it as a quotient.

**Techniques.** [[tech.assemble-from-normal-subgroup-and-quotient]]: solvability of $P$ is decided from an abelian normal subgroup and the quotient $F^\ast \times GL_2(F)$.

**Where else.** [[grp.linear.triangular-group-solvable]] uses the same pattern for $B$ with $U$ and $T$; [[grp.linear.point-stabiliser-structure]] gives the structure of $P_{\lbrace 2 \rbrace}$ in every dimension; [[grp.linear.false-sl2-always-perfect]] is why $q = 2, 3$ behave differently.

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.19 form=prove marking=judged level=2 check=attacked -->
**Exercise 19.** Let $n \ge 2$ and $w \in S_n$ with $w \ne e$. Prove that $B \cup BP_wB$ is a subgroup of $GL_n(F)$ if and only if $w$ is an adjacent transposition $s_i$.

<details>
<summary>Solution</summary>

If $w = s_i$, then $B \cup BP_wB$ is a subgroup by statement 3 of [[grp.linear.bn-pair-of-gl]].

Conversely, let $H = B \cup BP_wB$ be a subgroup. It contains $B$, so by statement 3 of [[grp.linear.parabolic-subgroups]], $H = P_J$ with $J = \lbrace i : P_{s_i} \in H \rbrace$, and by statement 2, $H$ is the union of the cells $C(v)$ with $v \in W_J$. The cells are disjoint and $H$ is the union of exactly two of them, $C(e)$ and $C(w)$; so $W_J = \lbrace e, w \rbrace$. Since $H \ne B = P_\emptyset$, $J$ is not empty: there is $i \in J$, and $s_i \in W_J = \lbrace e, w \rbrace$ with $s_i \ne e$. So $w = s_i$.

**Techniques.** None from the registry. The solution applies the classification of the subgroups containing $B$.

**Where else.** [[grp.linear.parabolic-subgroups]]; for $n = 3$ the two groups $B \cup C(s_1)$ and $B \cup C(s_2)$ are the middle groups of [[grp.linear.eg-four-subgroups-above-b-in-gl3]]; a union of two cosets $H \cup gH$ that is a subgroup is the case of index $2$ in [[grp.cosets.index-two-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.20 form=explore marking=judged level=3 check=attacked -->
**Exercise 20.** The decomposition was proved for $GL_n(F)$. Explore what becomes of it in $SL_2(F)$ and in $PGL_2(F)$.

(a) Let $B_S = B \cap SL_2(F)$. The swap matrix has determinant $-1$. Find a replacement $w' \in SL_2(F)$ and show that $SL_2(F)$ is the disjoint union of $B_S$ and $B_Sw'B_S$.

(b) Over $\mathbb{F}_q$, find the orders of $B_S$ and of $B_Sw'B_S$ and the index of $B_S$ in $SL_2(\mathbb{F}_q)$. Do the same for the image of $B$ in $PGL_2(\mathbb{F}_q)$.

(c) The two indices in (b) and the index of $B$ in $GL_2(\mathbb{F}_q)$ agree. Explain this without computing orders.

(d) State and prove a version of the Bruhat decomposition for any group $H$ with $SL_n(F) \le H \le GL_n(F)$.

<details>
<summary>Solution</summary>

One line of development follows.

**(a)** Take $w' = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, of determinant $1$. Let $g \in SL_2(F)$. If its lower left entry is $0$, then $g \in B_S$. Otherwise, by statement 3 of [[grp.linear.bruhat-gl2]], $g = u\,w\,b$ with $u \in U$, $b \in B$. Now $w = w'\,\mathrm{diag}(1, -1)$, so $g = u\,w'\,b_1$ with $b_1 = \mathrm{diag}(1, -1)\,b \in B$; and $\det b_1 = \det g/(\det u \det w') = 1$, so $b_1 \in B_S$. Also $u \in U \le B_S$. So $g \in B_Sw'B_S$. The two pieces are disjoint because $B_Sw'B_S \subseteq BwB$, which does not meet $B$.

**(b)** $B_S = \lbrace \begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix} \rbrace$ has order $q(q - 1)$. The expression $u\,w'\,b_1$ is unique, because $u\,w\,(\mathrm{diag}(1,-1)\,b_1)$ is; so $|B_Sw'B_S| = q \cdot q(q-1)$. The total is $q(q-1)(1 + q) = q(q^2 - 1) = |SL_2(\mathbb{F}_q)|$ ([[grp.linear.order-of-sl]]), and the index of $B_S$ is $q + 1$.

In $PGL_2(\mathbb{F}_q) = GL_2(\mathbb{F}_q)/Z$, with $\pi$ the quotient map: the scalar matrices lie in $B$, so $B$ and $BwB$ are unions of cosets of $Z$, and $PGL_2(\mathbb{F}_q)$ is the disjoint union of $\pi(B)$, of order $q(q-1)^2/(q-1) = q(q-1)$, and $\pi(B)\pi(w)\pi(B)$, of order $q^2(q-1)$. The index of $\pi(B)$ is again $q + 1$.

**(c)** In all three groups the subgroup in question is the stabiliser of the point $\langle e_1 \rangle$ of the projective line, each group acts transitively on the $q + 1$ points ([[grp.linear.psl2-two-transitive]] for $SL_2$), and the index of a point stabiliser in a transitive action is the number of points ([[grp.actions.orbit-stabiliser]]). The decomposition into two double cosets says, in each group, that the stabiliser of a point is transitive on the remaining $q$ points (Exercise 10).

**(d)** *Statement.* Let $SL_n(F) \le H \le GL_n(F)$ and $B_H = B \cap H$. For $w \in S_n$ let $n_w = P_w\,\mathrm{diag}(\det P_w, 1, \dots, 1)$, a monomial matrix of determinant $1$ (note $\det P_w = \pm 1$). Then $H$ is the disjoint union of the double cosets $B_H\,n_w\,B_H$, $w \in S_n$, and $B_H\,n_w\,B_H = H \cap BP_wB$. Every element of $B_Hn_wB_H$ is $u\,n_w\,b$ for exactly one $u \in U_w$ and one $b \in B_H$, so over $\mathbb{F}_q$ the sizes are $q^{\ell(w)}|B_H|$ and $[H : B_H] = \prod_{i=1}^n [i]_q$.

*Proof.* Let $g \in H \cap BP_wB$. By [[grp.linear.bruhat-normal-form]], $g = u\,P_w\,b$ with $u \in U_w$ and $b \in B$. Put $d = \mathrm{diag}(\det P_w, 1, \dots, 1)$, so $P_w = n_wd^{-1}$ and $g = u\,n_w\,(d^{-1}b)$. Here $u$ and $n_w$ have determinant $1$, so they lie in $SL_n(F) \le H$; hence $d^{-1}b = n_w^{-1}u^{-1}g \in H \cap B = B_H$. So $H \cap BP_wB \subseteq B_Hn_wB_H$. Conversely $B_Hn_wB_H \subseteq H$, and $B_Hn_wB_H \subseteq BP_wdB = BP_wB$. The sets $H \cap BP_wB$ are disjoint and cover $H$ by [[grp.linear.bruhat]]. Uniqueness of $u$ and $b$ follows from the uniqueness in the normal form, applied to $g = u\,P_w\,(d\,b)$. $\blacksquare$

*What else a reader might find.* The same works for the image of any such $H$ in $PGL_n(F)$, because the scalars in $H$ lie in $B_H$; in particular for $PSL_n(F)$. So $PSL_n(\mathbb{F}_q)$ has a subgroup of index $\prod [i]_q$, and for $n = 2$ of index $q + 1$. One might also notice that $w'$ has order $4$ in $SL_2(F)$ when the characteristic is not $2$: the representatives $n_w$ do not form a group isomorphic to $S_n$, although they do modulo the diagonal matrices.

**Techniques.** [[tech.look-at-the-smallest-case]]: $SL_2$ is worked out before the general statement is guessed. [[tech.rewrite-to-a-normal-form]]: the normal form $u\,P_w\,b$ is adjusted by a diagonal matrix to land in $H$. [[tech.act-on-lines]] in (c).

**Where else.** [[grp.linear.psl-inside-pgl]] for the passage between $SL$, $PSL$ and $PGL$; [[grp.linear.stabilisers-on-the-line]] for the stabiliser of a point in $PGL_2$; the adjustment of a determinant by rescaling one basis vector is the step of [[grp.linear.sl-two-transitive-on-points.proof-extend-to-a-basis-and-fix-the-determinant]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.borel-and-bruhat.21 form=prove marking=judged level=4 check=attacked -->
**Exercise 21.** Let $n \ge 2$, $G = GL_n(F)$, and let $J, K$ be subsets of $\lbrace 1, \dots, n-1 \rbrace$. Suppose $g \in G$ satisfies $gP_Jg^{-1} = P_K$.

(a) Prove that $J = K$ and $g \in P_J$.

(b) Deduce that each $P_J$ is its own normaliser, that no two different groups $P_J$ are conjugate in $G$, and that over $\mathbb{F}_q$ the group $P_J$ has $[G : P_J]$ conjugates. What does this number count?

<details>
<summary>Solution</summary>

**(a)** *Reduction to a permutation matrix.* By [[grp.linear.bruhat]], $g = b\,P_w\,b'$ with $b, b' \in B$. Since $b' \in B \le P_J$ and $b \in B \le P_K$,

$$P_wP_JP_w^{-1} = b^{-1}\,(gP_Jg^{-1})\,b = b^{-1}P_Kb = P_K.$$

*Claim.* If $w \in S_n$ and $P_wP_JP_w^{-1} = P_K$, then $w \in W_K$ and $J = K$.

The proof is by induction on $\ell(w)$. If $\ell(w) = 0$ then $w = e$ and $P_J = P_K$, so $J = K$ by statement 3 of [[grp.linear.parabolic-subgroups]], and $e \in W_K$. Let $\ell(w) > 0$. By statement 5 of [[grp.linear.permutation-matrices-and-inversions]] there is $i$ with $w^{-1}(i) > w^{-1}(i+1)$. Put $a = w^{-1}(i+1)$ and $c = w^{-1}(i)$, so $a < c$ and $E_{ac}(1) \in B \le P_J$. By statement 2 of the lemma,

$$P_w\,E_{ac}(1)\,P_w^{-1} = E_{w(a)\,w(c)}(1) = E_{i+1\,i}(1),$$

and this lies in $P_wP_JP_w^{-1} = P_K$. By Step 3 of the proof of [[grp.linear.bn-pair-of-gl]], $E_{i+1\,i}(1) = E_{i\,i+1}(1)\,P_{s_i}\,d_1 \in BP_{s_i}B$. Since $P_K$ contains $B$, it contains $P_{s_i} = E_{i\,i+1}(1)^{-1}\,E_{i+1\,i}(1)\,d_1^{-1}$. So $s_i \in W_K$. Now let $w' = s_iw$. Then

$$P_{w'}P_JP_{w'}^{-1} = P_{s_i}\,(P_wP_JP_w^{-1})\,P_{s_i}^{-1} = P_{s_i}P_KP_{s_i}^{-1} = P_K,$$

because $P_{s_i} \in P_K$; and $\ell(w') = \ell(w) - 1$ by statement 4 of the lemma. By induction $w' \in W_K$ and $J = K$. Then $w = s_iw' \in W_K$. This proves the claim.

So $J = K$ and $w \in W_K = W_J$, hence $P_w \in P_J$ by statement 2 of [[grp.linear.parabolic-subgroups]]; and $g = b\,P_w\,b'$ is a product of three elements of $P_J$.

**(b)** Taking $K = J$ in (a): every $g$ with $gP_Jg^{-1} = P_J$ lies in $P_J$, so $N_G(P_J) = P_J$. For $J = \emptyset$ this is $N_G(B) = B$ again. If $P_J$ and $P_K$ are conjugate then $J = K$ by (a). The conjugates of a subgroup correspond to the cosets of its normaliser, so $P_J$ has $[G : N_G(P_J)] = [G : P_J]$ conjugates. This is the number of chains of subspaces $X_1 < X_2 < \dots < X_r$ of $F^n$ with $\dim X_a = k_a$, where $k_1 < \dots < k_r$ are the indices not in $J$: the group $G$ is transitive on such chains (a basis adapted to the chain can be completed, as in Proof A of [[grp.linear.flag-action]]), and $P_J$ is the stabiliser of the standard one. For example in $GL_3(\mathbb{F}_q)$ the groups $P_{\lbrace 1 \rbrace}$ and $P_{\lbrace 2 \rbrace}$ have the same order and each has $q^2 + q + 1$ conjugates, the stabilisers of the planes and the stabilisers of the lines; no plane stabiliser is a line stabiliser.

**Techniques.** [[tech.induct-on-word-length]]: the permutation is shortened one adjacent transposition at a time, each time showing that the transposition removed lies in the subgroup. [[tech.act-by-conjugation-on-subgroups]] for the count of conjugates. [[tech.interpret-the-fixed-points]] for reading the conjugates as stabilisers of chains.

**Where else.** The same peeling step is the key lemma of [[grp.linear.parabolic-subgroups.proof-a-double-coset-brings-its-simple-reflections]]; the two classes of $S_4$ in $GL_3(\mathbb{F}_2)$ ([[grp.linear.eg-two-classes-of-s4-in-gl3-f2]]) are the case $n = 3$, $q = 2$; the general fact that a subgroup containing the normaliser of a Sylow subgroup is its own normaliser is [[grp.sylow.normaliser-self-normalising]], which gives $N_G(P_J) = P_J$ over $\mathbb{F}_q$ without (a), since $P_J$ contains $B = N_G(U)$; it does not give that different $P_J$ are not conjugate.

</details>

## Techniques in this lesson

**[[tech.stabilise-a-flag]]: see the triangular matrices as the stabiliser of a chain of subspaces.** This is the point of view of the whole lesson: $B$ is the stabiliser of the standard flag, its conjugates are the stabilisers of the other flags, the index of $B$ is the number of flags, and the groups containing $B$ are the stabilisers of parts of the flag. Used in [[grp.linear.borel-subgroup]], [[grp.linear.flag-action]], [[grp.linear.borel-self-normalising]], [[grp.linear.parabolic-subgroups]] and in Exercises 5, 13 and 15. Where else: [[grp.linear.triangular-and-diagonal-groups]], [[grp.linear.p-subgroups-fix-a-vector]], [[x.grp.linear.projective-space.18]], [[grp.sylow.sylow-of-gl]].

**[[tech.extend-to-a-basis]] (proposed in lesson 7): turn subspaces into the first vectors of a basis.** Used in Proof A of [[grp.linear.flag-action]] (a basis adapted to one flag) and in Step 1 of [[grp.linear.bruhat.proof-relative-position-of-two-flags]] (a basis adapted to two flags at once, which is the heart of that proof). Where else: [[grp.linear.regular-action-on-bases]], [[grp.linear.sl-two-transitive-on-points.proof-extend-to-a-basis-and-fix-the-determinant]], [[grp.linear.projective-frames]].

**[[tech.separate-orbits-by-an-invariant]] (proposed): separate orbits by a quantity the action cannot change.** To show that two matrices lie in different double cosets, compute something that multiplication by $B$ on either side does not change. Used in [[grp.linear.bruhat.proof-ranks-of-corner-submatrices]] (ranks of corner blocks), in Step 2 of [[grp.linear.bruhat.proof-relative-position-of-two-flags]] (dimensions of $V_i \cap W_j$), and in Exercises 2 and 8. Where else: collinearity of triples in [[grp.linear.collinear-triples]], the cross-ratio in [[grp.linear.cross-ratio]]. It is near to [[tech.distinguish-by-an-invariant]], which separates groups up to isomorphism where this separates points up to a group action.

**[[tech.reduce-to-the-identity-by-generators]]: multiply by allowed elementary matrices until a standard shape is reached.** Used in [[grp.linear.bruhat.proof-row-reduce-from-the-bottom-keeping-pivots]] and Exercise 7, with the allowed matrices restricted to $U$ and the standard shapes the monomial matrices. Where else: [[grp.linear.transvections-generate]], [[grp.linear.row-reduction-in-gl]], [[grp.linear.sl2-over-the-integers]].

**[[tech.restrict-the-action-to-a-subgroup]] and [[tech.act-on-cosets]]: let only the stabiliser act on the cosets, and read double cosets as its orbits.** Used in Proof B of [[grp.linear.bruhat-gl2]] ($B$ acting on the points of the line), in [[grp.linear.bruhat.proof-relative-position-of-two-flags]] (orbits on pairs of flags), and in Exercises 10 and 17. Where else: [[grp.actions.double-cosets]], [[grp.actions.orbits-on-pairs]], [[grp.linear.psl2-two-transitive]].

**[[tech.compute-order-by-orbit-and-stabiliser]]: a count is an orbit, an order is orbit times stabiliser.** Used in Proof A of [[grp.linear.flag-action]] and in statement 3 of [[grp.linear.borel-self-normalising]]. Where else: [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]], [[grp.actions.orbit-stabiliser]].

**[[tech.count-by-successive-choices]]** (Proof B of [[grp.linear.flag-action]]; Exercise 9) and **[[tech.count-two-ways]]** (Exercise 15(c); the comparison of the two proofs of the flag count). Where else: [[grp.linear.order-of-gl.proof-count-ordered-bases]], [[grp.linear.counting-subspaces]].

**[[tech.interpret-the-fixed-points]]: translate "fixes the flag" into the language of the group.** A flag fixed by $U$ is the standard flag; an element fixes $g \cdot \mathcal{V}$ exactly when it lies in $gBg^{-1}$. Used in [[grp.linear.borel-self-normalising.proof-recover-the-flag-from-the-subgroup]] and in Exercises 15 and 21. Where else: [[grp.actions.stabilisers-conjugate]], [[grp.sylow.conjugacy]].

**[[tech.rewrite-to-a-normal-form]]: push every element into a fixed shape and count the shapes.** Used in [[grp.linear.bruhat-normal-form]], in Proof B of [[grp.linear.bruhat-cell-size]], and in Exercises 17 and 20. Where else: [[grp.linear.heisenberg-over-the-integers]], [[grp.linear.bruhat-gl2]].

**[[tech.induct-on-word-length]]: shorten a permutation one adjacent transposition at a time.** Used in the key lemma of [[grp.linear.parabolic-subgroups.proof-a-double-coset-brings-its-simple-reflections]], in Step 6 of the proof of [[grp.linear.bn-pair-of-gl]], and in Exercise 21. Where else: [[grp.permutations.generators-of-sn]], [[grp.permutations.adjacent-length-is-inversions]].

**[[tech.recognise-a-product-from-inside]]** (the monomial group as $T$ by $W$, in [[grp.linear.monomial-group]]) and **[[tech.act-on-lines]]** (the normaliser of $T$ permutes the lines fixed by $T$; Proof B of [[grp.linear.bruhat-gl2]]; Exercise 20(c)). Where else: [[grp.linear.unitriangular-normal-in-triangular]], [[grp.linear.kernel-on-lines]].

**[[tech.act-by-conjugation-on-subgroups]]** (the conjugates of $U$ and of $P_J$ counted as indices of normalisers: [[grp.linear.borel-self-normalising]], Exercise 21), **[[tech.count-fixed-points-mod-p]]** (Exercise 17(c)), **[[tech.pass-through-a-characteristic-subgroup]]** (Exercise 14), **[[tech.assemble-from-normal-subgroup-and-quotient]]** (Exercise 18) and **[[tech.look-at-the-smallest-case]]** (the pair; Exercise 20). Where else: [[grp.sylow.counting]], [[grp.actions.fixed-point-congruence]], [[grp.sylow.normaliser-self-normalising]], [[grp.linear.triangular-group-solvable]].

Exercises 1, 3, 4, 6, 11, 12, 16 and 19 use no registered technique, and each says in its **Techniques** line what it does instead. The blueprint's entry for this lesson names `tech.row-reduce`, `tech.rank-as-an-invariant`, `tech.double-cosets-as-orbits-on-pairs`, `tech.orbit-stabiliser-count`, `tech.adapt-a-basis` and `tech.recover-the-geometry-from-the-subgroup`, none of which is in the registry. They are covered here, in order, by [[tech.reduce-to-the-identity-by-generators]], [[tech.separate-orbits-by-an-invariant]] (proposed), [[tech.restrict-the-action-to-a-subgroup]], [[tech.compute-order-by-orbit-and-stabiliser]], [[tech.extend-to-a-basis]] (proposed) and [[tech.interpret-the-fixed-points]].

## Connections

- **What the results use.** The triangular, unitriangular and diagonal groups and $B = U \rtimes T$ ([[grp.linear.triangular-and-diagonal-groups]], [[grp.linear.unitriangular-normal-in-triangular]]); the regular action on ordered bases ([[grp.linear.regular-action-on-bases]]) for adapted bases; the elementary transvections ([[grp.linear.transvection]]); the order of $GL_n(\mathbb{F}_q)$ ([[grp.linear.order-of-gl]]). From outside the cluster: double cosets and their sizes ([[grp.cosets.double-coset]], [[grp.cosets.double-coset-size]]), inversions of a permutation ([[grp.permutations.inversions]]), orbit and stabiliser ([[grp.actions.orbit-stabiliser]], [[grp.actions.transitive-is-coset-action]]), and for the statements over $\mathbb{F}_q$ the conjugacy of Sylow subgroups ([[grp.sylow.conjugacy]]).
- **What they generalise.** The Bruhat decomposition of $GL_n(F)$ generalises that of $GL_2(F)$, which is 2-transitivity on the projective line in the language of double cosets ([[grp.linear.psl2-two-transitive]], Exercise 10). The groups $P_J$ generalise the stabiliser of a point ([[grp.linear.point-stabiliser-structure]]). The action on flags is a transitive action on cosets ([[grp.actions.transitive-is-coset-action]]) whose orbits on pairs can be listed completely, by $S_n$.
- **What they specialise.** Over $\mathbb{F}_q$, $N_G(B) = B$ is the theorem that the normaliser of a Sylow normaliser is itself ([[grp.sylow.normaliser-self-normalising]]), and the number of flags is a Sylow count ([[grp.sylow.counting]], [[grp.sylow.sylow-of-gl]]).
- **What uses them.** The stabiliser of a point, one of the maximal groups $P_J$, is the subgroup to which Iwasawa's criterion is applied ([[grp.linear.iwasawa]], [[grp.linear.psl-simple]]). The Borel subgroup of $GL_2(\mathbb{F}_q)$ and its two double cosets organise the conjugacy classes and the subgroups of $GL_2(\mathbb{F}_q)$ and $PSL_2(\mathbb{F}_q)$ ([[grp.linear.conjugacy-classes-of-gl2]], [[grp.linear.subgroups-of-psl2-statement]]). The mixed sheet of the cluster draws on [[grp.linear.bruhat]].
- **What they illuminate elsewhere.** The sizes $2$ and $4$, or $12$ and $36$, are the standard warning that double cosets are not cosets ([[grp.actions.false-double-cosets-have-equal-size]]). The key lemma on subgroups containing $B$ reproves that adjacent transpositions generate $S_n$ ([[grp.permutations.generators-of-sn]]), and the identity $\sum_w q^{\ell(w)} = \prod_i [i]_q$ is a statement about permutations ([[grp.permutations.inversions]]) proved by counting flags. The monomial group is a wreath product met in nature ([[grp.products.wreath-product]]).
- **Easily confused.** A double coset with a coset (sizes differ, products do not multiply); the decomposition $b\,P_w\,b'$ with the normal form $u\,P_w\,b$ (only the second is unique); $LU$ decomposition with the Bruhat decomposition (the first is one translated cell); the normaliser of $T$ with $N$ over $\mathbb{F}_2$; "$B$ is maximal" for $n = 2$ and for $n \ge 3$. Each is a false statement above, with a witness.
- No connection outside group theory and linear algebra was looked for. The general theory of BN-pairs and of buildings, of which this lesson is the first example, is not in the library.

## Check record

Written on 9 December 2026. Mathematically verified on 10 December 2026. Four objections were resolved concerning the range of the rank formula, parabolic blocks without cuts, the effect of adjacent swaps on inversions, and the number of indices in Exercise 20. SageMath independently checks the cell sizes, adjacent-cell products, and the determinant-one decomposition in `../../audit/cas/sage/borel_and_bruhat.py`.

**What the script asserts.** `checks/borel_and_bruhat.py` builds $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ and $\mathbb{F}_4 = \mathbb{F}_2[w]/(w^2 + w + 1)$ with exact arithmetic, lists the seven groups $GL_2(\mathbb{F}_q)$ for $q = 2, 3, 4, 5$, $GL_3(\mathbb{F}_2)$, $GL_3(\mathbb{F}_3)$ and $GL_4(\mathbb{F}_2)$ in full, and asserts, in each of them unless said otherwise:

- the pair: the sizes $2, 4$ and $12, 36$, that $BwB$ is the set of matrices with non-zero corner, and that each of its elements is $b\,w\,b'$ in $(q-1)^2$ ways and $u\,w\,b$ in one way;
- the Borel subgroup: $B$ is the stabiliser of the standard flag (computed from the subspaces), the orders of $U$, $T$ and $B$, and $B = UT$ with unique factors;
- flags: all chains of subspaces, found without the group, are the images of the standard flag, and their number is $\prod [i]_q$;
- the monomial group: its order, $N = TW$, $N \cap B = T$, the conjugation formula, that the normaliser and the centraliser of $T$ are $N$ and $T$ for $q \ge 3$ and the whole group for $q = 2$, and that $N$ is not normal;
- $GL_2$: the factorisation formula and its uniqueness for every matrix, $q = 2, 3, 4, 5$;
- the Bruhat decomposition: for every matrix of the five smaller groups, and every fourth matrix of $GL_3(\mathbb{F}_3)$ and $GL_4(\mathbb{F}_2)$, the reduction algorithm returns factors whose product is the matrix, a left factor in $U_w$, and the permutation given by the corner ranks; the double cosets $BP_wB$, computed by brute force, are the sets with given corner ranks, in all seven groups; the same agreement between algorithm and ranks, and the invariance of the ranks, on $150$ random matrices in each of $GL_3(\mathbb{F}_5)$, $GL_4(\mathbb{F}_3)$, $GL_5(\mathbb{F}_2)$, $GL_3(\mathbb{F}_4)$, $GL_4(\mathbb{F}_5)$;
- relative position: for the pairs $(\mathcal{V}, g \cdot \mathcal{V})$ (all $g$ in the small groups, $400$ random $g$ in the two large ones) the permutation defined by the jumps of $V_i \cap W_j$ is the Bruhat permutation, and $\dim(V_i \cap gV_j) = j - r_g(i+1, j)$; for random pairs $(a \cdot \mathcal{V}, c \cdot \mathcal{V})$ it is the permutation of $a^{-1}c$;
- the normal form and the cell sizes: $|U_w| = q^{\ell(w)}$, $U_w = U \cap P_wU^-P_w^{-1}$, the products $u\,P_w\,b$ are all different and fill the cell, the description and order of $B \cap P_wBP_w^{-1}$, $|C(w)| = q^{\ell(w)}|B|$, and the polynomial identity for $n \le 6$;
- the multiplication rule: for every $s_i$ and $w$, the set of cells met by $P_{s_i}BP_w$ is as stated; $B = XB'$; the $2 \times 2$ identity of Step 3 for every $c \ne 0$;
- self-normalising: $N_G(U) = N_G(B) = B$ (tested on generators), the subspaces carried to themselves by $U$ are the $V_k$, $U$ fixes exactly one flag, $|U|$ is the full power of $p$, and the number of flags is $1$ modulo $p$;
- the subgroups containing $B$: the cells met by each product of two cells are tabulated, the sets of cells closed under products are found, and they are exactly the $2^{n-1}$ sets $W_J$; each stabiliser $P_J$, computed from the subspaces, is the union of the cells of $W_J$, has the block shape and the order stated; independently, in $GL_3(\mathbb{F}_2)$ the subgroups generated by $B$ and one more element, and their joins, have orders $8, 24, 24, 168$;
- every example and false statement marked `script`;
- the conditions on the entries in the table of [[grp.linear.eg-six-double-cosets-of-gl3-f2]], for every matrix of $GL_3(\mathbb{F}_2)$ and of $GL_3(\mathbb{F}_3)$;
- the answers of Exercises 1, 2 (with each step of the reduction in part (b)), 3, 4 and 13, and instances of Exercises 5 ($q = 2, 3$), 6, 9 (the identity for $n \le 6$), 10 ($GL_3(\mathbb{F}_2)$), 11 ($q = 2, 3, 4, 5$), 12, 14, 15 ($q = 2, 3$ for part (b)), 16, 17, 18 (the derived series of $GL_2(\mathbb{F}_3)$ has orders $48, 24, 8, 2, 1$; $SL_2(\mathbb{F}_4)$ is perfect), 19, 20 ($n = 2$, $q = 2, 3, 4, 5$) and 21 (all elements in the small groups, permutation matrices only in the two large ones).

The script runs in about twenty seconds. The review also checked the proofs of general statements tested on instances here.

**Departures from the plan** (the entry `borel-and-bruhat` of `lessons/blueprint/grp.linear.yaml`):

- All eight statement ids, all seven proof slugs and all five false-statement ids of the entry are kept.
- Statements added: `grp.linear.permutation-matrices-and-inversions` (a lemma collecting what is needed about $P_w$ and inversions), `grp.linear.complete-flag` (definition), `grp.linear.bruhat-normal-form` (the unique form $u\,P_w\,b$ with $u \in U_w$, which the entry has only for $n = 2$) and `grp.linear.bn-pair-of-gl` (the rule for $C(s)C(w)$, which the entry has as an exercise theme; the proof of `parabolic-subgroups` needs it).
- False statement added: `grp.linear.false-bruhat-factors-are-unique`, from the earlier `plan.yaml`.
- Proofs added: one each for the lemma, `borel-subgroup`, `monomial-group`, `bruhat-normal-form` and `bn-pair-of-gl`; two for `flag-action`; `bruhat-gl2.proof-solve-for-the-factors`; `bruhat-cell-size.proof-count-the-free-entries`.
- `borel-subgroup` quotes $U \trianglelefteq B$ and $B = U \rtimes T$ from lesson 1 and does not prove them again. `flag-action` also states transitivity for $SL_n(F)$. `borel-self-normalising` adds the list of subspaces carried to themselves by $U$. `parabolic-subgroups` adds statements 4 (maximality) and 5 (block form and order).
- `borel-self-normalising` and `parabolic-subgroups` have one proof each; a second route is given as Exercise 14, respectively noted for $n = 2$ after the proof.
- The entry's example "the swap matrix has no $LU$ decomposition" is inside `false-lu-decomposition` and is not a separate example unit.
- Exercise themes of the entry not set as exercises: $B = U \rtimes T$ and the derived subgroup of $B$ (already lessons 1 and 5); "$B$ is a maximal subgroup of $GL_2(F)$" (statement 4 of `parabolic-subgroups` and the remark after its proof; lesson 7 has the general exercise); factorising matrices of $GL_3(\mathbb{F}_2)$ and $GL_3(\mathbb{F}_3)$ (Exercise 1 factorises in $GL_2(\mathbb{F}_5)$, the example in $GL_3(\mathbb{F}_5)$, and Exercise 2 finds only the permutation). Exercises 9, 11, 18, 19 and 21 are not among the entry's themes.
- The `assumes` list differs from the entry's: `grp.linear.general-linear-group`, `grp.linear.sl-two-transitive-on-points`, `grp.sylow.counting` and `grp.permutations.generators-of-sn` are cited where used but not assumed (the last is proved again on the way), and several units the entry does not list are assumed.
- None of the entry's six technique ids is in the registry; registered ids are used, and `tech.separate-orbits-by-an-invariant` is proposed.
