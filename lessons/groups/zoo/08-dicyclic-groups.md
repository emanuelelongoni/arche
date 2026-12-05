---
id: lesson.grp.zoo.dicyclic-groups
title: The dicyclic groups and the generalised quaternion groups
cluster: grp.zoo
state: draft
assumes:
  - id: grp.foundations.order-of-element
    reason: Every proof uses that a^k = e exactly when the order of a divides k.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The proof on element orders uses that a cyclic group of order 2n has exactly phi(d) elements of order d for each divisor d of 2n; the proof on abelian subgroups uses that a subgroup of a cyclic group is cyclic; the data sheet of Dic_3 and the solution of Exercise 16 use the list of subgroups of a cyclic group.
  - id: grp.foundations.finite-subgroup-test
    reason: The matrix proof and the solution of Exercise 4 use that a finite non-empty subset of a group closed under multiplication is a subgroup.
  - id: grp.cosets.index-two-normal
    reason: The uniqueness proof uses that the cyclic subgroup of index 2 is normal, so that the square of every element lies in it.
  - id: grp.cosets.quotient-group
    reason: The existence proof obtains the group of order 4n as a quotient by a central subgroup of order 2.
  - id: grp.cosets.centre
    reason: The centre of the group of order 8n is computed before the quotient is taken, and the centre of the dicyclic group is computed afterwards.
  - id: grp.cosets.product-formula
    reason: The proof of the odd case counts the product of a subgroup of order n and one of order 4.
  - id: grp.products.semidirect-product
    reason: The existence proof builds the group of order 8n as an external semidirect product of C_2n by C_4, and uses the description of its elements and of its product.
  - id: grp.products.internal-semidirect-product
    reason: The odd case is recognised as a semidirect product from inside, and so is the decomposition in Exercise 10.
  - id: grp.foundations.commuting-coprime-orders
    reason: In the odd case the element of order 2n is recovered as a product of commuting elements of orders n and 2.
  - id: grp.actions.cauchy
    reason: The proof that the even case does not split uses that a group of even order contains an element of order 2.
  - id: grp.zoo.v4
    reason: The existence proof identifies the centre of C_2n semidirect C_4, a group of order 4 whose non-identity elements have order 2, as a Klein four-group.
  - id: grp.zoo.s3
    reason: The data sheet of Dic_3 identifies its central quotient D_3 with S_3.
  - id: grp.zoo.q8
    reason: The case n = 2 is identified with the quaternion group, taken with its elements 1, i, j, k and their negatives.
  - id: grp.zoo.dn
    reason: The central quotient is identified with a dihedral group through its description by a rotation of order n and a reflection inverting it; the dihedral groups are also the comparison throughout.
  - id: grp.zoo.a4
    reason: The data sheet of the group of order 12 compares its element orders with those of A_4.
  - id: grp.pgroups.unique-subgroup-of-order-p
    reason: The statement on generalised quaternion groups says where they sit in that theorem, and the false statement on a unique involution applies it to a Sylow 2-subgroup; it is quoted, not used in a proof of this lesson's theorems.
  - id: grp.free.presentation
    reason: Exercise 9 reads the two relations a^n = b^2 and b a b^-1 = a^-1 as a presentation and finds the order of the group it defines.
  - id: grp.free.von-dyck
    reason: The solution of Exercise 9 maps the group given by the presentation onto the matrix group.
  - id: grp.classification.order-12
    reason: The data sheet of the group of order 12 places it among the three non-abelian groups of that order.
  - id: grp.zoo.c7-c3
    reason: The solution of Exercise 11 uses the non-abelian group of order 21 to build a non-abelian group of order 42 with one element of order 2.
  - id: grp.sylow.existence
    reason: The solution of Exercise 11(b) takes a subgroup of order 9 in a group of order 18, and the false statement on a unique involution takes a Sylow 2-subgroup.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 11(b) uses that a group of order 9 is abelian.
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 13 gives the size of each orbit of Dic_3 acting on m points as 12 divided by the order of a stabiliser.
  - id: grp.actions.stabilisers-conjugate
    reason: The solution of Exercise 13 uses that the stabilisers of the points of one orbit are conjugate, so that a normal subgroup inside one stabiliser fixes the whole orbit.
techniques: [tech.rewrite-to-a-normal-form, tech.separate-existence-completeness-distinctness, tech.build-a-semidirect-product, tech.work-in-a-quotient, tech.detect-in-a-concrete-model, tech.define-on-generators-and-check-relations, tech.rule-out-a-complement-by-element-orders, tech.count-elements-by-order, tech.recognise-a-product-from-inside, tech.check-on-generators, tech.distinguish-by-an-invariant, tech.pin-down-a-map-by-generator-images, tech.compare-sizes-to-force-equality, tech.let-the-group-act, tech.take-an-outside-element-and-find-its-relations, tech.squeeze-by-coprime-divisibility]
connections:
  - from: grp.zoo.dicn
    rel: generalises
    to: grp.zoo.q8
    reason: The quaternion group is the dicyclic group of order 8, with a = i and b = j; this is part 2 of grp.zoo.dicn-small-and-odd-cases.
  - from: grp.zoo.dicn
    rel: contrasts-with
    to: grp.zoo.dn
    reason: The dihedral group of order 4n and the dicyclic group of order 4n both have a cyclic subgroup of order 2n inverted by an outside element b; in the first b^2 = e, in the second b^2 = a^n. For n >= 2 they have the same class sizes and the same central quotient D_n (D_2 being the Klein four-group); they are never isomorphic.
  - from: grp.zoo.dicn-existence
    rel: uses
    to: grp.products.semidirect-product
    reason: The group of order 8n that is divided by a central subgroup is the semidirect product of C_2n by C_4 acting by inversion.
  - from: grp.zoo.dicn-small-and-odd-cases
    rel: uses
    to: grp.products.internal-semidirect-product
    reason: For odd n the group is recognised as the semidirect product of the subgroup generated by a^2 by the subgroup generated by b.
  - from: grp.classification.order-12
    rel: uses
    to: grp.zoo.dic3
    reason: The dicyclic group of order 12 is one of the three non-abelian groups of order 12, the one with an element of order 4.
  - from: grp.zoo.generalised-quaternion-groups
    rel: illuminates
    to: grp.pgroups.unique-subgroup-of-order-p
    reason: The generalised quaternion groups are the non-cyclic 2-groups with exactly one subgroup of order 2; the theorem says that there are no others.
  - from: grp.zoo.false-dropping-a-relation-keeps-the-order
    rel: illuminates
    to: grp.free.metacyclic-by-generators
    reason: Without the relation a^n = b^2 the same generators and relations give a group of order 8n, the full semidirect product, which is the count that statement makes for two cyclic groups.
checks:
  scripts: [checks/dicyclic.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "round 1, one attacker who read the whole lesson: 1 error, 2 gap, 3 unclear, 8 nit; the error (an overclaim about groups with one involution) and all other objections fixed, with one part of objection 10 answered (grp.homs.aut-of-cyclic is only a Where-else pointer); none disputed; round 2 pending"}
---

# The dicyclic groups and the generalised quaternion groups

A dihedral group is a cyclic group together with one more element $b$ that inverts it and has $b^2 = e$. This lesson is about what happens when $b$ inverts the cyclic group and $b^2$ is instead the element of order $2$ inside it. For every $n \ge 1$ there is exactly one such group of order $4n$. The quaternion group $Q_8$ is the case $n = 2$, and the case $n = 3$ is the group of order $12$ that is neither $A_4$ nor dihedral.

Throughout, $n \ge 1$ is an integer, $D_m$ is the dihedral group of order $2m$, and groups are written multiplicatively with identity $e$.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-eight-and-twelve-matrices check=attacked,script -->
**Eight matrices and twelve matrices.**

In both cases $B$ is the matrix

$$B = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad B^2 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix} = -I, \qquad B^{-1} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} = -B .$$

*Case 1.* Let $A = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$, where $i^2 = -1$. Then $A^2 = -I$, so $A$ has order $4$, and its powers are the four diagonal matrices $I, A, -I, -A$. Multiplying each by $B$ on the right gives four matrices with zeros on the diagonal:

$$B = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix},\quad AB = \begin{pmatrix} 0 & -i \\ -i & 0 \end{pmatrix},\quad A^2B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix},\quad A^3B = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}.$$

A direct multiplication gives $BA = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} = A^3 B$, that is, $BAB^{-1} = A^3 = A^{-1}$.

*Case 2.* Let $\zeta = \tfrac12 + \tfrac{\sqrt3}{2} i$, a complex number with $\zeta^3 = -1$ and $\zeta^6 = 1$, and let $A = \begin{pmatrix} \zeta & 0 \\ 0 & \zeta^{-1} \end{pmatrix}$. Then $A^k = \begin{pmatrix} \zeta^k & 0 \\ 0 & \zeta^{-k} \end{pmatrix}$, so $A$ has order $6$ and $A^3 = -I$. The six matrices $A^k B = \begin{pmatrix} 0 & -\zeta^k \\ \zeta^{-k} & 0 \end{pmatrix}$ for $0 \le k \le 5$ have zeros on the diagonal. Again $BA = \begin{pmatrix} 0 & -\zeta^{-1} \\ \zeta & 0 \end{pmatrix} = A^{-1}B$, that is, $BAB^{-1} = A^{-1}$.

**Prompt.** In each case, consider the set of matrices $A^k$ and $A^k B$. (a) How many are there, and why is the set closed under multiplication? (b) Which power of $A$ is $B^2$? (c) Square one of the matrices $A^kB$. What do you get, and does it depend on $k$? (d) How many of the matrices have order $2$? Compare with the symmetries of a square and of a regular hexagon, which have $5$ and $7$ elements of order $2$.

<details>
<summary>What the two cases share</summary>

(a) There are $8$ in Case 1 and $12$ in Case 2: the $2n$ powers of $A$ are diagonal and distinct, the $2n$ matrices $A^kB$ have zero diagonal and are distinct, with $n = 2$ and $n = 3$. The relation $BA = A^{-1}B$ moves every $B$ to the right of every $A$, and $B^2 = -I$ is a power of $A$, so a product of two matrices of the set is again $A^k$ or $A^kB$.

(b) $B^2 = -I = A^n$: in Case 1, $A^2$; in Case 2, $A^3$.

(c) $(A^kB)^2 = A^k (B A^k) B = A^k A^{-k} B^2 = B^2 = -I$, whatever $k$ is. So every one of the $2n$ matrices outside the powers of $A$ has order $4$.

(d) Exactly one: $-I$. Outside the powers of $A$ every matrix has order $4$, and among the powers of $A$ only $A^n = -I$ has order $2$. The symmetry group of a square (order $8$) and of a hexagon (order $12$) also consist of a cyclic group and a second half that inverts it, but there the second half consists of elements of order $2$. Here the second half consists of elements of order $4$ whose squares all equal the same element. The first group is the quaternion group, the second is the dicyclic group of order $12$.

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.dicn check=attacked -->
**Definition (dicyclic group; generalised quaternion group).** Let $n \ge 1$. A group $G$ is *dicyclic of order $4n$* if it has $4n$ elements and is generated by two elements $a$ and $b$ such that

$$|a| = 2n, \qquad |b| = 4, \qquad b a b^{-1} = a^{-1} .$$

The pair $(a, b)$ is then called a *standard pair of generators*. The relation $bab^{-1} = a^{-1}$ can also be written $ba = a^{-1}b = a^{2n-1}b$.

*A second formulation.* $G$ has $4n$ elements and is generated by two elements $a$ and $b$ such that

$$a^n = b^2, \qquad b a b^{-1} = a^{-1} .$$

The two formulations describe the same groups with the same pairs $(a, b)$: the first implies the second by part 1 of [[grp.zoo.dicn-uniqueness]], and the second implies the first by Exercise 9.

By [[grp.zoo.dicn-uniqueness]] and [[grp.zoo.dicn-existence]] there is, for each $n$, exactly one such group up to isomorphism. It is written $\mathrm{Dic}_n$. When $n = 2^{k-2}$ with $k \ge 3$, the group $\mathrm{Dic}_n$ has order $2^k$ and is called the *generalised quaternion group* $Q_{2^k}$; the first is $Q_8$.

The case $n = 1$ is allowed here and gives the cyclic group of order $4$; many books require $n \ge 2$. Statements that need $n \ge 2$ say so.

<!-- unit: kind=definition id=grp.zoo.dic3 check=attacked,script -->
**Definition (the dicyclic group of order 12).** $\mathrm{Dic}_3$ is the dicyclic group of order $12$: it is generated by $a$ of order $6$ and $b$ of order $4$ with $bab^{-1} = a^{-1}$, and then $a^3 = b^2$. With $c = a^2$ it is also the group of order $12$ generated by an element $c$ of order $3$ and an element $b$ of order $4$ with $bcb^{-1} = c^{-1}$, that is, $bc = c^2 b$ (part 3 of [[grp.zoo.dicn-small-and-odd-cases]]). Its data are collected in [[grp.zoo.dic3-data-sheet]].

<!-- unit: kind=theorem id=grp.zoo.dicn-uniqueness check=attacked -->
**Theorem (normal form; uniqueness).** Let $G$ be dicyclic of order $4n$ with standard pair of generators $(a, b)$.

1. The subgroup $\langle a \rangle$ has index $2$ and is normal, $b \notin \langle a \rangle$, and $\langle a \rangle \cap \langle b \rangle = \lbrace e, b^2 \rbrace$ has order $2$. Consequently $a^n = b^2$.
2. Every element of $G$ can be written as $a^i b^j$ with $0 \le i < 2n$ and $j \in \lbrace 0, 1 \rbrace$, in exactly one way.
3. Products are given by

$$(a^i b^j)(a^k b^l) = a^{\,i + (-1)^j k}\, b^{\,j + l},$$

where, if $j = l = 1$, the factor $b^2$ is replaced by $a^n$: $(a^i b)(a^k b) = a^{\,i - k + n}$. Since $2n - 1 \equiv -1$ modulo $2n$, the exponent of $a$ may also be written $i + k(2n-1)^j$.

4. If $G'$ is another dicyclic group of order $4n$, with standard pair $(a', b')$, then $a^i b^j \mapsto a'^{\,i} b'^{\,j}$ is an isomorphism from $G$ to $G'$. So any two dicyclic groups of order $4n$ are isomorphic.

The relation $bab^{-1} = a^{-1}$ is not used in parts 1 and 2; it is used in part 3.

<!-- unit: kind=theorem id=grp.zoo.dicn-existence check=attacked -->
**Theorem (existence, as a quotient of a semidirect product).** Let $n \ge 1$ and let $K = C_{2n} \rtimes C_4$ be the semidirect product in which a generator $b$ of $C_4$ acts on $C_{2n} = \langle a \rangle$ by inversion. So $K$ has order $8n$, every element is $a^i b^j$ for exactly one pair $0 \le i < 2n$, $0 \le j < 4$, and $bab^{-1} = a^{-1}$.

1. If $n \ge 2$, the centre of $K$ is $Z(K) = \lbrace e,\ a^n,\ b^2,\ a^n b^2 \rbrace$, a Klein four-group. If $n = 1$, $K$ is abelian of order $8$, so the statement fails for $n = 1$.
2. For every $n \ge 1$ the subgroup $N = \lbrace e, a^n b^2 \rbrace$ is central in $K$, and $K/N$ is dicyclic of order $4n$ with standard pair $(aN, bN)$.

So a dicyclic group of order $4n$ exists for every $n \ge 1$.

<!-- unit: kind=theorem id=grp.zoo.dicn-matrix-model check=attacked -->
**Theorem (existence, by matrices).** Let $n \ge 1$, let $\zeta = e^{\pi i / n}$, a complex number of multiplicative order $2n$ with $\zeta^n = -1$, and let

$$A = \begin{pmatrix} \zeta & 0 \\ 0 & \zeta^{-1} \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}.$$

The subgroup of $SL_2(\mathbb{C})$ generated by $A$ and $B$ is dicyclic of order $4n$ with standard pair $(A, B)$. It consists of the $2n$ diagonal matrices $A^k$ and the $2n$ matrices $A^k B$, which have zero diagonal. The same holds with $B^{-1}$ in place of $B$.

<!-- unit: kind=theorem id=grp.zoo.dicn-element-orders check=attacked -->
**Theorem (element orders, centre, central quotient).** Let $G$ be dicyclic of order $4n$ with standard pair $(a, b)$.

1. $(a^i b)^2 = a^n$ for every $i$, and $(a^i b)^{-1} = a^{i+n} b$. So each of the $2n$ elements outside $\langle a \rangle$ has order $4$.
2. $a^n$ is the only element of order $2$ in $G$.
3. For a divisor $d$ of $2n$ with $d \ne 4$, $G$ has exactly $\varphi(d)$ elements of order $d$, where $\varphi$ is Euler's function. It has $2n + 2$ elements of order $4$ if $n$ is even and $2n$ if $n$ is odd. No other orders occur.
4. If $n \ge 2$, then $G$ is not abelian, $Z(G) = \lbrace e, a^n \rbrace$, and $G/Z(G)$ is the dihedral group $D_n$ of order $2n$ when $n \ge 3$ and the Klein four-group when $n = 2$.

<!-- unit: kind=theorem id=grp.zoo.dicn-classes check=attacked -->
**Theorem (conjugacy classes).** Let $n \ge 2$ and let $G$ be dicyclic of order $4n$ with standard pair $(a, b)$. The conjugacy classes of $G$ are:

- $\lbrace e \rbrace$ and $\lbrace a^n \rbrace$;
- $\lbrace a^k, a^{-k} \rbrace$ for $1 \le k \le n - 1$, which are $n - 1$ classes of size $2$;
- $\lbrace a^i b : i \text{ even} \rbrace$ and $\lbrace a^i b : i \text{ odd} \rbrace$, two classes of size $n$.

So $G$ has $n + 3$ classes, and the class equation reads $4n = 1 + 1 + 2(n-1) + n + n$.

<!-- unit: kind=theorem id=grp.zoo.dicn-small-and-odd-cases check=attacked -->
**Theorem (small cases; odd and even $n$).** Let $G$ be dicyclic of order $4n$ with standard pair $(a, b)$.

1. If $n = 1$, then $G$ is cyclic of order $4$, generated by $b$, and $a = b^2$.
2. If $n = 2$, then $G \cong Q_8$; an isomorphism sends $a$ to $i$ and $b$ to $j$.
3. If $n$ is odd, put $c = a^2$. Then $c$ has order $n$, $\langle c \rangle$ is normal, $\langle c \rangle \cap \langle b \rangle = \lbrace e \rbrace$ and $G = \langle c \rangle \rtimes \langle b \rangle \cong C_n \rtimes C_4$, with $bcb^{-1} = c^{-1}$. Conversely, if $n$ is odd, every group of order $4n$ generated by an element $c$ of order $n$ and an element $b$ of order $4$ with $bcb^{-1} = c^{-1}$ is dicyclic, with standard pair $(c^{(n+1)/2}\, b^2, b)$; for this pair $a^2 = c$, so the two directions use the same $c$. For $n = 3$ the pair is $(c^2b^2, b) = (c^{-1}b^2, b)$.
4. For every $n$, $G$ has no two subgroups $N$ and $H$, both of even order, with $N \cap H = \lbrace e \rbrace$, whether or not $N$ is normal. In particular, if $n$ is even, $G$ is not a semidirect product of a group of order $n$ by a group of order $4$; and a generalised quaternion group is not a semidirect product of two proper subgroups at all.

<!-- unit: kind=theorem id=grp.zoo.dic3-data-sheet check=attacked,script -->
**Theorem (data sheet of $\mathrm{Dic}_3$).** Let $G$ be dicyclic of order $12$ with standard pair $(a, b)$, so $|a| = 6$, $|b| = 4$, $ba = a^5 b$ and $b^2 = a^3$.

| | |
|---|---|
| Elements | $a^i$ and $a^i b$ for $0 \le i \le 5$ |
| Orders | $e$: $1$; $a^3$: $2$; $a^2, a^4$: $3$; $a, a^5$: $6$; the six elements $a^ib$: $4$ |
| Number of elements of order $1, 2, 3, 4, 6$ | $1, 1, 2, 6, 2$ |
| Classes | $\lbrace e \rbrace$, $\lbrace a^3 \rbrace$, $\lbrace a, a^5 \rbrace$, $\lbrace a^2, a^4 \rbrace$, $\lbrace b, a^2b, a^4b \rbrace$, $\lbrace ab, a^3b, a^5b \rbrace$ |
| Centre | $\lbrace e, a^3 \rbrace$, with quotient $D_3 \cong S_3$ |
| Derived subgroup | $\langle a^2 \rangle$ of order $3$, with quotient cyclic of order $4$ |
| Subgroups (eight) | $\lbrace e \rbrace$, $\langle a^3 \rangle$, $\langle a^2 \rangle$, $\langle a \rangle$, $G$, and three cyclic subgroups of order $4$: $\langle b \rangle$, $\langle ab \rangle$, $\langle a^2b \rangle$ |
| Normal subgroups (five) | $\lbrace e \rbrace$, $\langle a^3 \rangle$, $\langle a^2 \rangle$, $\langle a \rangle$, $G$ |

The three subgroups of order $4$ are conjugate to one another. $G$ is not isomorphic to $D_6$ or to $A_4$, the other two non-abelian groups of order $12$ ([[grp.classification.order-12]]).

<!-- unit: kind=theorem id=grp.zoo.dic3-power-formula check=attacked,script -->
**Theorem (powers in $\mathrm{Dic}_3$).** Let $G$ be a group of order $12$ generated by an element $c$ of order $3$ and an element $b$ of order $4$ with $bc = c^2 b$. Every element of $G$ is $c^i b^j$ for exactly one pair $0 \le i < 3$, $0 \le j < 4$, and for every integer $m \ge 1$

$$(c^i b^j)^m = c^{\,i\,(1 + 2^j + 2^{2j} + \dots + 2^{(m-1)j})}\; b^{\,mj},$$

with the exponent of $c$ read modulo $3$ and the exponent of $b$ read modulo $4$. Since $2 \equiv -1$ modulo $3$, this says: if $j$ is even, $(c^ib^j)^m = c^{im} b^{mj}$; if $j$ is odd, $(c^ib^j)^m$ is $b^{mj}$ for even $m$ and $c^i b^{mj}$ for odd $m$.

In terms of a standard pair $(a, b)$ of $\mathrm{Dic}_3$, with $|a| = 6$: $(a^i)^m = a^{im}$, $(a^ib)^{2k} = a^{3k}$ and $(a^ib)^{2k+1} = a^{i + 3k} b$ for $k \ge 0$.

<!-- unit: kind=theorem id=grp.zoo.generalised-quaternion-groups check=attacked -->
**Theorem (abelian subgroups; the generalised quaternion groups).** Let $G$ be dicyclic of order $4n$ with standard pair $(a, b)$.

1. $G$ has exactly one element of order $2$.
2. Every abelian subgroup of $G$ is cyclic. More exactly, an abelian subgroup not contained in $\langle a \rangle$ is $\langle a^i b \rangle$ for some $i$ and has order $4$.
3. If $n = 2^{k-2}$ with $k \ge 3$, so that $G = Q_{2^k}$ has order $2^k$, then $G$ is a non-abelian $2$-group with exactly one subgroup of order $2$. It has one element of order $1$, one of order $2$, $2^{k-1} + 2$ of order $4$, and $2^{i-1}$ of order $2^i$ for $3 \le i \le k - 1$. For $Q_{16}$ the numbers of elements of orders $1, 2, 4, 8$ are $1, 1, 10, 4$.

The theorem [[grp.pgroups.unique-subgroup-of-order-p]] is the converse of part 3 for $2$-groups: a finite $2$-group with exactly one subgroup of order $2$ is cyclic or generalised quaternion. It is quoted here and not used.

## Proofs

<!-- unit: kind=proof id=grp.zoo.dicn-uniqueness.proof-normal-form-and-forced-products of=grp.zoo.dicn-uniqueness check=attacked -->
**Proof of the normal form and of uniqueness.**

*Idea.* The cyclic subgroup $\langle a \rangle$ is half of the group, so the group is $\langle a \rangle$ together with one more coset, and every element is $a^i$ or $a^i b$. The relations say how to bring any product back to that shape, so the whole multiplication table is forced.

*Part 1.* Write $A = \langle a \rangle$. Since $|a| = 2n$, the subgroup $A$ has $2n$ elements, half of $|G| = 4n$, so $[G : A] = 2$ and $A$ is normal ([[grp.cosets.index-two-normal]]). If $b$ were in $A$, then $G = \langle a, b \rangle$ would be contained in $A$ and have at most $2n$ elements; so $b \notin A$. The quotient $G/A$ has order $2$, so the square of each of its elements is the identity coset; hence $g^2 \in A$ for every $g \in G$, and in particular $b^2 \in A$. The powers of $b$ are $e, b, b^2, b^3$. Of these $e$ and $b^2$ lie in $A$; $b$ does not; and $b^3 = b^2 \cdot b$ does not, since otherwise $b = b^{-2} b^3$ would. So $A \cap \langle b \rangle = \lbrace e, b^2 \rbrace$, which has order $2$ because $|b| = 4$ gives $b^2 \ne e$.

Now $b^2$ is an element of order $2$ in the cyclic group $A$ of order $2n$. An element $a^k$ of $A$ has order $2$ exactly when $a^{2k} = e$ and $a^k \ne e$, that is, when $2n$ divides $2k$ and does not divide $k$; this means $k \equiv n$ modulo $2n$, so $a^k = a^n$ ([[grp.foundations.order-of-element]]). Hence $b^2 = a^n$.

*Part 2.* The index of $A$ is $2$ and $b \notin A$, so $G$ is the disjoint union of the two cosets $A$ and $Ab$. The elements of $A$ are $a^i$ for $0 \le i < 2n$, each once; the elements of $Ab$ are $a^i b$ for $0 \le i < 2n$, each once. So every element is $a^i b^j$ with $0 \le i < 2n$, $j \in \lbrace 0, 1 \rbrace$, for exactly one pair $(i, j)$.

*Part 3.* Conjugation by $b$ is a homomorphism from $G$ to $G$, so $b a^k b^{-1} = (bab^{-1})^k = a^{-k}$ for every integer $k$, that is, $b a^k = a^{-k} b$. Therefore

$$(a^i)(a^k b^l) = a^{i+k} b^l, \qquad (a^i b)(a^k b^l) = a^i a^{-k}\, b\, b^l = a^{i-k} b^{1+l},$$

which is the displayed formula for $j = 0$ and for $j = 1$. If $j = l = 1$ the result is $a^{i-k} b^2 = a^{i-k+n}$ by part 1. Reducing the exponent of $a$ modulo $2n$ gives the normal form of the product.

*Part 4.* Let $G'$ be dicyclic of order $4n$ with standard pair $(a', b')$. By part 2 applied to $G$, the rule $\phi(a^i b^j) = a'^{\,i} b'^{\,j}$ for $0 \le i < 2n$, $j \in \lbrace 0, 1 \rbrace$ defines a map $\phi$ on all of $G$ without ambiguity; by part 2 applied to $G'$ it is a bijection onto $G'$. By part 3, applied in both groups, the product of two normal forms is given in $G$ and in $G'$ by the same rule on the exponents: the normal form of $(a^ib^j)(a^kb^l)$ has exponents $(i + (-1)^j k + n j l \bmod 2n,\ j + l \bmod 2)$. So $\phi(xy) = \phi(x)\phi(y)$ for all $x, y \in G$, and $\phi$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.cosets.quotient-group]], [[grp.foundations.order-of-element]]. Techniques: [[tech.rewrite-to-a-normal-form]] for parts 2 and 3. Part 2 gets the count of elements from the two cosets of $\langle a \rangle$, not from the relations.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.dicn-existence.proof-quotient-of-a-semidirect-product of=grp.zoo.dicn-existence check=attacked -->
**Proof of existence as a quotient.**

*Idea.* A group of order $8n$ in which $b$ inverts $a$ is supplied by the semidirect product. It is twice too large, because in it $a^n$ and $b^2$ are different elements. Dividing by the central subgroup generated by $a^n b^2$ makes them equal, and keeps the orders $2n$ of $a$ and $4$ of $b$.

*The group $K$.* Inversion $x \mapsto x^{-1}$ is an automorphism of the abelian group $C_{2n} = \langle a \rangle$, and applying it twice gives the identity map. So $b^j \mapsto (x \mapsto x^{(-1)^j})$ is a well-defined homomorphism from $C_4 = \langle b \rangle$ to $\mathrm{Aut}(C_{2n})$: the value depends only on $j$ modulo $2$, hence only on $j$ modulo $4$. By [[grp.products.semidirect-product]] the semidirect product $K$ for this homomorphism has order $2n \cdot 4 = 8n$, contains $\langle a \rangle$ as a normal subgroup and $\langle b \rangle$ as a subgroup with $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$, every element of $K$ is $a^i b^j$ for exactly one pair $0 \le i < 2n$, $0 \le j < 4$, and $b^j a^k b^{-j} = a^{(-1)^j k}$. Hence

$$(a^i b^j)(a^k b^l) = a^{\,i + (-1)^j k}\, b^{\,j + l}. \tag{1}$$

*The centre.* An element is central exactly when it commutes with the generators $a$ and $b$, because the elements commuting with a given element form a subgroup ([[tech.check-on-generators]]). Let $z = a^i b^j$. By (1),

$$z a = a^{\,i + (-1)^j} b^j, \qquad a z = a^{\,i+1} b^j, \qquad z b = a^i b^{j+1}, \qquad b z = a^{-i} b^{j+1} .$$

By uniqueness of the form $a^ib^j$: $za = az$ exactly when $(-1)^j \equiv 1$ modulo $2n$, and $zb = bz$ exactly when $i \equiv -i$ modulo $2n$, that is, when $n$ divides $i$. If $n \ge 2$, then $2n \ge 4$ and $-1 \not\equiv 1$ modulo $2n$, so the first condition says that $j$ is even. So for $n \ge 2$ the central elements are the $a^ib^j$ with $i \in \lbrace 0, n \rbrace$ and $j \in \lbrace 0, 2 \rbrace$: these are $e$, $a^n$, $b^2$, $a^nb^2$. The three elements other than $e$ are distinct from one another and from $e$ by uniqueness of the form, and each has order $2$: $(a^n)^2 = e$, $(b^2)^2 = e$, and $(a^nb^2)^2 = a^{2n}b^4 = e$ because $a^n$ and $b^2$ commute. A group of order $4$ in which every element other than $e$ has order $2$ is a Klein four-group ([[grp.zoo.v4]]). If $n = 1$, then $-1 \equiv 1$ modulo $2$, both conditions hold for all $i$ and $j$, and $K$ is abelian of order $8$. This proves part 1.

*The quotient.* For every $n \ge 1$ the element $z = a^nb^2$ satisfies both conditions ($j = 2$ is even and $n$ divides $i = n$), so it is central, and $z^2 = e$, $z \ne e$. So $N = \lbrace e, z \rbrace$ is a central subgroup of order $2$; a central subgroup is normal. The quotient $K/N$ has order $8n/2 = 4n$ and is generated by $\bar a = aN$ and $\bar b = bN$.

- $\bar a^{\,k}$ is the identity of $K/N$ exactly when $a^k \in N$. Now $a^k \ne z$, since $z = a^nb^2$ has $j = 2$ in its unique form and $a^k$ has $j = 0$. So $a^k \in N$ exactly when $a^k = e$, that is, when $2n$ divides $k$. Hence $|\bar a| = 2n$.
- $\bar b^{\,k}$ is the identity exactly when $b^k \in N$. Now $b^k \ne z$, since $z$ has $i = n \not\equiv 0$ modulo $2n$ in its unique form and $b^k$ has $i = 0$. So $b^k \in N$ exactly when $4$ divides $k$. Hence $|\bar b| = 4$.
- $\bar b \bar a \bar b^{-1} = (bab^{-1})N = a^{-1}N = \bar a^{-1}$.

So $K/N$ is dicyclic of order $4n$ with standard pair $(\bar a, \bar b)$. $\blacksquare$

*Uses.* [[grp.products.semidirect-product]], [[grp.cosets.centre]], [[grp.cosets.quotient-group]], [[grp.zoo.v4]]. Techniques: [[tech.build-a-semidirect-product]], [[tech.check-on-generators]], [[tech.work-in-a-quotient]].
*Packaging.* Direct construction.

<!-- unit: kind=proof id=grp.zoo.dicn-matrix-model.proof-check-the-relations-on-matrices of=grp.zoo.dicn-matrix-model check=attacked -->
**Proof of existence by matrices.**

*Idea.* Write down two matrices, verify the three conditions of the definition by multiplying, and count the group they generate by separating diagonal matrices from matrices with zero diagonal.

For every integer $k$, $A^k = \begin{pmatrix} \zeta^k & 0 \\ 0 & \zeta^{-k} \end{pmatrix}$, which is $I$ exactly when $\zeta^k = 1$, that is, when $2n$ divides $k$. So $|A| = 2n$, and $A^n = -I$ because $\zeta^n = -1$. Next, $B^2 = -I$ and $B^4 = I$, so $|B| = 4$ and $B^{-1} = -B$. Multiplying out,

$$BA = \begin{pmatrix} 0 & -\zeta^{-1} \\ \zeta & 0 \end{pmatrix} = A^{-1}B, \qquad\text{so}\qquad BAB^{-1} = A^{-1} .$$

Let $S$ be the set of the matrices $A^k$ and $A^kB = \begin{pmatrix} 0 & -\zeta^k \\ \zeta^{-k} & 0 \end{pmatrix}$ for $0 \le k < 2n$. The $2n$ matrices $A^k$ are distinct because $|A| = 2n$; the $2n$ matrices $A^kB$ are distinct because their lower left entries $\zeta^{-k}$ are; and no $A^k$ equals an $A^lB$, since the first has non-zero diagonal entries and the second has zero diagonal. So $S$ has $4n$ elements. From $BA^k = A^{-k}B$ and $B^2 = A^n$ we get $A^i \cdot A^kB^l = A^{i+k}B^l$, $A^iB \cdot A^k = A^{i-k}B$ and $A^iB \cdot A^kB = A^{i-k+n}$, so $S$ is closed under multiplication. A finite non-empty subset of a group that is closed under multiplication is a subgroup ([[grp.foundations.finite-subgroup-test]]). In $GL_2(\mathbb{C})$ this needs a word, since matrices can have infinite order: for $x \in S$ the positive powers $x, x^2, x^3, \dots$ all lie in the finite set $S$, so $x^r = x^s$ for some $r < s$, hence $x^{s-r} = I$ and $x$ has finite order $t$; then $x^{-1} = x^{t-1}$ if $t \ge 2$, and $x^{-1} = x$ if $t = 1$, and in both cases $x^{-1}$ is a positive power of $x$ and lies in $S$. So $S$ is a subgroup; it contains $A$ and $B$ and every element of it is a product of powers of $A$ and $B$, so $S = \langle A, B \rangle$. It has order $4n$, and $(A, B)$ satisfies the three conditions of the definition. Both generators have determinant $1$, so $S \le SL_2(\mathbb{C})$.

Finally $B^{-1} = -B = A^nB$ lies in $S$, has order $4$, and $B^{-1}A(B^{-1})^{-1} = B^{-1}AB = B^{-2}(BAB^{-1})B^2 = A^{-1}$ because $B^2 = -I$ commutes with everything; and $\langle A, B^{-1} \rangle = \langle A, B \rangle$. So $(A, B^{-1})$ is a standard pair too. $\blacksquare$

*Uses.* Matrix multiplication, [[grp.foundations.order-of-element]], [[grp.foundations.finite-subgroup-test]]. Techniques: [[tech.detect-in-a-concrete-model]].
*Packaging.* Direct construction.

**The two existence proofs compared.** The quotient proof uses the semidirect product and the quotient group, and no numbers beyond integers; it shows where the relation $a^n = b^2$ comes from (two elements of a larger group are identified), and its method applies to other lists of relations: start from a known group that is too large but has the right conjugation relation, and divide by a central subgroup chosen so that the generators keep their orders. The matrix proof needs the complex numbers and a guess, but then every element can be written down and multiplied, and it shows more: the dicyclic groups are subgroups of $SL_2(\mathbb{C})$, in fact of the group of unitary matrices of determinant $1$. What the matrix proof hides is the reason inside the group for there being exactly one involution, namely that every element outside $\langle a \rangle$ squares to $a^n$ (part 1 of [[grp.zoo.dicn-element-orders]]). In the matrix model the same fact has an outside reason: $-I$ is the only matrix of order $2$ in $SL_2(\mathbb{C})$. Indeed, if $M^2 = I$ then $M$ is a root of $x^2 - 1 = (x - 1)(x + 1)$, which has two different roots, so $M$ is diagonalisable with eigenvalues in $\lbrace 1, -1 \rbrace$; their product is $\det M = 1$, so both are $1$ or both are $-1$, and $M = I$ or $M = -I$. The quotient proof generalises to presentations for which no matrix model is known; the matrix proof is the quicker check that a normal form does not collapse.

<!-- unit: kind=proof id=grp.zoo.dicn-element-orders.proof-square-an-element-outside-the-cyclic-part of=grp.zoo.dicn-element-orders check=attacked -->
**Proof of the statement on element orders, centre and central quotient.**

*Idea.* Squaring $a^ib$ moves the second $a^i$ past $b$, where it becomes $a^{-i}$ and cancels the first; what is left is $b^2 = a^n$.

*Part 1.* By part 3 of [[grp.zoo.dicn-uniqueness]] with $k = i$, $(a^ib)(a^ib) = a^{i - i + n} = a^n$, and $(a^ib)(a^{i+n}b) = a^{i - (i+n) + n} = e$. Since $a^n \ne e$ and $(a^n)^2 = e$, the element $a^ib$ has order $4$.

*Part 2.* By part 1 no element outside $\langle a \rangle$ has order $2$. Inside the cyclic group $\langle a \rangle$ of order $2n$ the only element of order $2$ is $a^n$, as in the proof of part 1 of [[grp.zoo.dicn-uniqueness]].

*Part 3.* A cyclic group of order $2n$ has exactly $\varphi(d)$ elements of order $d$ for each divisor $d$ of $2n$, and none of any other order ([[grp.foundations.subgroups-of-cyclic]]). The $2n$ elements outside $\langle a \rangle$ have order $4$. Adding: for $d \ne 4$ the count is $\varphi(d)$; for $d = 4$ it is $2n$, plus $\varphi(4) = 2$ if $4$ divides $2n$, that is, if $n$ is even.

*Part 4.* Let $n \ge 2$. An element is central exactly when it commutes with $a$ and with $b$. The element $a^i$ commutes with $a$, and $b a^i b^{-1} = a^{-i}$ equals $a^i$ exactly when $a^{2i} = e$, that is, when $i \equiv 0$ or $n$ modulo $2n$. The element $a^ib$ does not commute with $a$: $a \cdot a^ib = a^{i+1}b$ and $a^ib \cdot a = a^{i-1}b$, and these differ because $a^2 \ne e$ when $2n \ge 4$. So $Z(G) = \lbrace e, a^n \rbrace$ and $G$ is not abelian.

Put $Z = Z(G)$, $r = aZ$ and $s = bZ$. The quotient $G/Z$ has order $2n$ and is generated by $r$ and $s$. The power $r^k$ is the identity exactly when $a^k \in \lbrace e, a^n \rbrace$, that is, when $n$ divides $k$; so $|r| = n$. Since $b \notin Z$ and $b^2 = a^n \in Z$, $|s| = 2$. And $srs^{-1} = r^{-1}$. If $n \ge 3$, a group of order $2n$ generated by an element $r$ of order $n$ and an element $s$ of order $2$ with $srs^{-1} = r^{-1}$ is the dihedral group $D_n$ ([[grp.zoo.dn]]). If $n = 2$, $G/Z$ has order $4$ and contains two different elements $r$ and $s$ of order $2$ (different because $a^{-1}b \notin Z$), so it is not cyclic and is the Klein four-group. $\blacksquare$

*Uses.* [[grp.zoo.dicn-uniqueness]], [[grp.foundations.subgroups-of-cyclic]], [[grp.cosets.centre]], [[grp.cosets.quotient-group]], [[grp.zoo.dn]]. Techniques: [[tech.count-elements-by-order]], [[tech.check-on-generators]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.dicn-classes.proof-conjugate-the-normal-forms of=grp.zoo.dicn-classes check=attacked -->
**Proof of the list of conjugacy classes.**

*Idea.* Conjugate each normal form by the generators $a$ and $b$ and see which normal forms are reached.

Every element of $G$ is a product of powers of $a$ and $b$, so the class of $x$ is the smallest set containing $x$ that is closed under conjugation by $a$, $a^{-1}$, $b$ and $b^{-1}$. For a power of $a$: $a\,a^k a^{-1} = a^k$ and $b^{\pm 1} a^k b^{\mp 1} = a^{-k}$. So the class of $a^k$ is $\lbrace a^k, a^{-k} \rbrace$, which has one element when $a^{2k} = e$ (that is, for $a^k = e$ and $a^k = a^n$) and two elements otherwise; the $2n - 2$ powers of $a$ other than $e$ and $a^n$ fall into $n - 1$ pairs. For an element outside $\langle a \rangle$, by part 3 of [[grp.zoo.dicn-uniqueness]]:

$$a^{\pm 1}\,(a^ib)\,a^{\mp 1} = a^{i \pm 2} b, \qquad b\,(a^ib)\,b^{-1} = b a^i = a^{-i} b .$$

Conjugation by $b^{-1} = b^3$ is conjugation by $b$ three times and gives $a^{-i}b$ again. So the class of $a^ib$ consists of the elements $a^mb$ with $m \equiv \pm i$ modulo $2$, that is, with $m$ of the same parity as $i$ (parity is defined for exponents modulo $2n$ because $2n$ is even); every such $m$ is reached by repeated conjugation by $a$. This gives two classes of size $n$. The count of classes is $2 + (n - 1) + 2 = n + 3$. $\blacksquare$

*Uses.* [[grp.zoo.dicn-uniqueness]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.dicn-small-and-odd-cases.proof-split-off-the-odd-part of=grp.zoo.dicn-small-and-odd-cases check=attacked -->
**Proof of parts 1, 2 and 3 (small cases and odd $n$).**

*Idea.* For odd $n$ the cyclic group of order $2n$ is a product of a group of order $n$ and a group of order $2$. The part of order $2$ is $\langle b^2 \rangle$ and can be handed over to $\langle b \rangle$; what is left of $\langle a \rangle$ is $\langle a^2 \rangle$, which meets $\langle b \rangle$ only in $e$.

*Part 1.* If $n = 1$, $G$ has order $4$ and contains $b$ of order $4$, so $G = \langle b \rangle$. By part 1 of [[grp.zoo.dicn-uniqueness]], $a = a^1 = b^2$.

*Part 2.* In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ ([[grp.zoo.q8]]) we have $i^2 = j^2 = -1$, $ij = k$, $ji = -k$ and $kj = -i$. So $i$ and $j$ have order $4$, and $j i j^{-1} = j i (-j) = -(ji)j = kj = -i = i^{-1}$. The elements $i$ and $j$ generate $Q_8$, since $k = ij$ and $-1 = i^2$. So $Q_8$, which has order $8 = 4 \cdot 2$, is dicyclic with standard pair $(i, j)$, and part 4 of [[grp.zoo.dicn-uniqueness]] gives the isomorphism $a^ub^v \mapsto i^u j^v$ from $G$ to $Q_8$.

*Part 3.* Let $n$ be odd and $c = a^2$. Since $|a| = 2n$, $|c| = n$. The subgroup $\langle c \rangle$ is normal: $aca^{-1} = c$ and $bcb^{-1} = a^{-2} = c^{-1}$, so both generators of $G$ normalise it. The order of $\langle c \rangle \cap \langle b \rangle$ divides $n$ and $4$, which are coprime because $n$ is odd; so the intersection is $\lbrace e \rbrace$. By [[grp.cosets.product-formula]] the set $\langle c \rangle \langle b \rangle$ has $n \cdot 4 / 1 = 4n$ elements, so it is all of $G$. By [[grp.products.internal-semidirect-product]], $G = \langle c \rangle \rtimes \langle b \rangle$, and $b$ acts on $\langle c \rangle$ by inversion.

Conversely, let $n$ be odd and let $H$ be a group of order $4n$ generated by $c$ of order $n$ and $b$ of order $4$ with $bcb^{-1} = c^{-1}$. Put $d = c^{(n+1)/2}$, which makes sense because $n + 1$ is even. Since $2 \cdot \tfrac{n+1}{2} = n + 1$ and $c^n = e$, we have $d^2 = c$; so $c \in \langle d \rangle \le \langle c \rangle$, and $\langle d \rangle = \langle c \rangle$ has order $n$, that is, $|d| = n$. Conjugation by $b$ is a homomorphism, so $bdb^{-1} = (bcb^{-1})^{(n+1)/2} = d^{-1}$. Then $b^2 d b^{-2} = (d^{-1})^{-1} = d$, so $b^2$ and $d$ commute; their orders $2$ and $n$ are coprime, so $a = db^2$ has order $2n$ ([[grp.foundations.commuting-coprime-orders]]). Also $bab^{-1} = (bdb^{-1})b^2 = d^{-1}b^2$, and $a^{-1} = b^{-2}d^{-1} = d^{-1}b^2$, using $b^{-2} = b^2$ and that $b^2$ commutes with $d$. So $bab^{-1} = a^{-1}$. Next $a^2 = d^2 b^4 = c$, again because $b^2$ and $d$ commute. Finally $c = a^2$ lies in $\langle a, b \rangle$, so $a$ and $b$ generate $H$. Hence $H$ is dicyclic with standard pair $(c^{(n+1)/2} b^2, b)$, and $a^2 = c$. $\blacksquare$

*Uses.* [[grp.zoo.dicn-uniqueness]], [[grp.zoo.q8]], [[grp.cosets.product-formula]], [[grp.products.internal-semidirect-product]], [[grp.foundations.commuting-coprime-orders]]. Techniques: [[tech.recognise-a-product-from-inside]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.dicn-small-and-odd-cases.proof-two-involutions-would-be-needed of=grp.zoo.dicn-small-and-odd-cases check=attacked -->
**Proof of part 4 (two subgroups of even order always meet in more than $e$; even $n$ does not split).**

*Idea.* Two subgroups of even order that meet only in $e$ contain two different elements of order $2$, and a dicyclic group has only one.

Suppose $N$ and $H$ are subgroups of $G$ of even order with $N \cap H = \lbrace e \rbrace$. A group of even order contains an element of order $2$ ([[grp.actions.cauchy]] for the prime $2$). So there are $u \in N$ and $v \in H$ of order $2$, and $u \ne v$ because $N \cap H = \lbrace e \rbrace$. This contradicts part 2 of [[grp.zoo.dicn-element-orders]]. Neither normality of $N$ nor the parity of $n$ was used, which is why the statement is made for every $n$ and for any two subgroups.

If $n$ is even and $G$ were a semidirect product of a subgroup $N$ of order $n$ by a subgroup $H$ of order $4$, then $N \cap H = \lbrace e \rbrace$ with both orders even, which has just been excluded. If $G$ is generalised quaternion of order $2^k$ and $G = N \rtimes H$ with both subgroups proper, then $|N| \cdot |H| = 2^k$ with neither factor equal to $1$, so both orders are even, which is excluded again. $\blacksquare$

*Uses.* [[grp.zoo.dicn-element-orders]], [[grp.actions.cauchy]]. Techniques: [[tech.rule-out-a-complement-by-element-orders]].
*Packaging.* Contradiction.

**The two proofs compared.** They prove different parts of the theorem and do not replace one another: the first finds a complement when $n$ is odd, the second shows none can exist when $n$ is even. Together they show that the single fact deciding the matter is whether $b^2 = a^n$ lies in $\langle a^2 \rangle$. For odd $n$ it does not, and $\langle a^2 \rangle$ avoids $\langle b \rangle$. For even $n$ it does, and then every subgroup of even order contains it.

<!-- unit: kind=proof id=grp.zoo.dic3-data-sheet.proof-read-off-the-normal-form of=grp.zoo.dic3-data-sheet check=attacked,script -->
**Proof of the data sheet of $\mathrm{Dic}_3$.**

*Idea.* Everything is read off the normal form $a^ib^j$ and the general statements with $n = 3$; only the list of subgroups needs an argument.

*Elements, orders, classes, centre.* These are part 2 of [[grp.zoo.dicn-uniqueness]], parts 1 to 4 of [[grp.zoo.dicn-element-orders]] and [[grp.zoo.dicn-classes]] with $n = 3$; the order of $a^k$ is $6/\gcd(6, k)$. The central quotient is $D_3$, which is isomorphic to $S_3$ ([[grp.zoo.s3]]).

*Derived subgroup.* The commutator $bab^{-1}a^{-1} = a^{-2}$ generates $\langle a^2 \rangle$, so the derived subgroup contains $\langle a^2 \rangle$. Conversely $\langle a^2 \rangle$ is normal (a union of classes: $\lbrace e \rbrace$ and $\lbrace a^2, a^4 \rbrace$) and the quotient $G/\langle a^2 \rangle$ has order $4$, so it is abelian and the derived subgroup is contained in $\langle a^2 \rangle$. In the quotient the image of $b$ has order $4$, because $b^2 = a^3 \notin \langle a^2 \rangle$; so the quotient is cyclic of order $4$.

*Subgroups.* The subgroups of $\langle a \rangle \cong C_6$ are $\lbrace e \rbrace$, $\langle a^3 \rangle$, $\langle a^2 \rangle$ and $\langle a \rangle$. Let $H$ be a subgroup not contained in $\langle a \rangle$, and pick $x = a^ib \in H$. Then $x^2 = a^3 \in H$. The product of two elements outside the index-$2$ subgroup $\langle a \rangle$ lies inside it, so $H = (H \cap \langle a \rangle) \cup (H \cap \langle a \rangle)x$ and $|H| = 2\,|H \cap \langle a \rangle|$. The subgroup $H \cap \langle a \rangle$ of $\langle a \rangle$ contains $a^3$, so it is $\langle a^3 \rangle$ or $\langle a \rangle$. In the first case $|H| = 4$ and $H = \langle x \rangle$; the six elements of order $4$ give three such subgroups, $\langle b \rangle = \lbrace e, b, a^3, a^3b \rbrace$, $\langle ab \rangle = \lbrace e, ab, a^3, a^4b \rbrace$ and $\langle a^2b \rangle = \lbrace e, a^2b, a^3, a^5b \rbrace$. In the second case $|H| = 12$ and $H = G$. Total: $4 + 3 + 1 = 8$.

*Normal subgroups.* Each subgroup of $\langle a \rangle$ is normalised by $a$ and by $b$ (which inverts it), so it is normal; so is $G$. A subgroup of order $4$ is not: $a\,b\,a^{-1} = a^2b \notin \langle b \rangle$, and likewise $a(ab)a^{-1} = a^3b \notin \langle ab \rangle$ and $a(a^2b)a^{-1} = a^4b \notin \langle a^2b \rangle$. Conjugation by $a$ carries $\langle b \rangle$ to $\langle a^2b \rangle$ and $\langle a^2 b \rangle$ to $\langle a^4b \rangle = \langle ab \rangle$, so the three are conjugate.

*Not $D_6$, not $A_4$.* $G$ has one element of order $2$; $D_6$ has seven (six reflections and the half turn, [[grp.zoo.dn]]) and $A_4$ has three ([[grp.zoo.a4]]). Isomorphic groups have the same number of elements of each order. $\blacksquare$

*Uses.* [[grp.zoo.dicn-uniqueness]], [[grp.zoo.dicn-element-orders]], [[grp.zoo.dicn-classes]], [[grp.foundations.subgroups-of-cyclic]], [[grp.zoo.s3]], [[grp.zoo.dn]], [[grp.zoo.a4]]. Techniques: [[tech.distinguish-by-an-invariant]], [[tech.count-elements-by-order]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.dic3-power-formula.proof-induct-on-the-exponent of=grp.zoo.dic3-power-formula check=attacked -->
**Proof of the power formula.**

*Idea.* Moving $b^j$ past a power of $c$ raises that power to the exponent $2^j$. In $(c^ib^j)^m$ the $t$-th copy of $c^i$ has $t - 1$ copies of $b^j$ to its left, so it contributes $c^{\,i \cdot 2^{(t-1)j}}$; the exponents add up to a geometric sum.

*The normal form.* Since $bc = c^2b$ and $c^2 = c^{-1}$, we have $bcb^{-1} = c^{-1}$. The orders $3$ and $4$ are coprime, so $\langle c \rangle \cap \langle b \rangle = \lbrace e \rbrace$, and the $12$ products $c^ib^j$ with $0 \le i < 3$, $0 \le j < 4$ are distinct (if $c^ib^j = c^kb^l$ then $c^{i-k} = b^{l-j}$ lies in the intersection). As $|G| = 12$, each element is one of them exactly once.

*Moving $b^j$ past $c^k$.* Conjugation by $b$ is the map $x \mapsto x^{-1} = x^2$ on $\langle c \rangle$. Applying it $j$ times gives $b^j x b^{-j} = x^{2^j}$ for $x \in \langle c \rangle$ and $j \ge 0$, by induction on $j$: the case $j = 0$ is $x = x^{1}$, and $b^{j+1}xb^{-(j+1)} = b\,x^{2^j}\,b^{-1} = (x^{2^j})^2 = x^{2^{j+1}}$. So

$$b^j c^k = c^{\,2^j k}\, b^j \qquad (j \ge 0,\ k \in \mathbb{Z}). \tag{2}$$

*Induction on $m$.* Write $S_m = 1 + 2^j + \dots + 2^{(m-1)j}$. For $m = 1$, $S_1 = 1$ and the formula reads $c^ib^j = c^ib^j$. Suppose $(c^ib^j)^m = c^{\,iS_m} b^{\,mj}$. Then, by (2) with $mj$ in place of $j$ and $i$ in place of $k$,

$$(c^ib^j)^{m+1} = c^{\,iS_m}\, b^{\,mj}\, c^i\, b^j = c^{\,iS_m}\, c^{\,2^{mj} i}\, b^{\,mj}\, b^j = c^{\,i(S_m + 2^{mj})}\, b^{\,(m+1)j},$$

and $S_m + 2^{mj} = S_{m+1}$. Exponents of $c$ may be reduced modulo $3$ and exponents of $b$ modulo $4$ because of the orders of $c$ and $b$.

*The reduced form.* Modulo $3$, $2^j \equiv (-1)^j$. If $j$ is even, every term of $S_m$ is $\equiv 1$ and $S_m \equiv m$. If $j$ is odd, the terms alternate $1, -1, 1, \dots$, so $S_m \equiv 0$ for even $m$ and $S_m \equiv 1$ for odd $m$.

*In terms of $(a, b)$.* Let $(a, b)$ be a standard pair of a dicyclic group of order $4n$. Then $(a^i)^m = a^{im}$; by part 1 of [[grp.zoo.dicn-element-orders]], $(a^ib)^2 = a^n$, so $(a^ib)^{2k} = a^{nk}$ and $(a^ib)^{2k+1} = a^{nk}a^ib = a^{i+nk}b$. With $n = 3$ this is the last statement. The group of the theorem is dicyclic of order $12$, with standard pair $(a, b) = (c^2b^2, b)$ and $a^2 = c$, by part 3 of [[grp.zoo.dicn-small-and-odd-cases]] with $n = 3$; this is the dictionary $c = a^2$ of [[grp.zoo.dic3]]. $\blacksquare$

*Uses.* [[grp.zoo.dicn-element-orders]], [[grp.zoo.dicn-small-and-odd-cases]].
*Packaging.* Induction on the exponent $m$, with an inner induction on $j$ for (2).

<!-- unit: kind=proof id=grp.zoo.generalised-quaternion-groups.proof-an-abelian-subgroup-meets-the-cyclic-part-in-the-centre of=grp.zoo.generalised-quaternion-groups check=attacked -->
**Proof of the statement on abelian subgroups and generalised quaternion groups.**

*Idea.* An element outside $\langle a \rangle$ inverts every power of $a$, so it commutes only with the powers of $a$ that are their own inverses. An abelian subgroup that leaves $\langle a \rangle$ therefore has at most two elements inside it.

*Part 1* is part 2 of [[grp.zoo.dicn-element-orders]].

*Part 2.* Let $H$ be an abelian subgroup. If $H \le \langle a \rangle$, then $H$ is cyclic, as a subgroup of a cyclic group ([[grp.foundations.subgroups-of-cyclic]]). Otherwise pick $x = a^ib \in H$. For $a^k \in H$ we have $x a^k x^{-1} = a^{-k}$ (conjugation by $a^i$ fixes $a^k$ and conjugation by $b$ inverts it), and $x a^k x^{-1} = a^k$ because $H$ is abelian; so $a^{2k} = e$ and $a^k \in \lbrace e, a^n \rbrace$. Thus $H \cap \langle a \rangle \subseteq \lbrace e, a^n \rbrace$. The product of two elements outside the index-$2$ subgroup $\langle a \rangle$ lies inside it, so for every $h \in H$ outside $\langle a \rangle$ we get $x^{-1}h \in H \cap \langle a \rangle$; hence $H = (H \cap \langle a \rangle) \cup x(H \cap \langle a \rangle)$ has at most $4$ elements. But $H$ contains $\langle x \rangle$, which has $4$ elements by part 1 of [[grp.zoo.dicn-element-orders]]. So $H = \langle x \rangle$.

*Part 3.* Let $n = 2^{k-2}$ with $k \ge 3$. Then $|G| = 4n = 2^k$, and $G$ is not abelian because $n \ge 2$ (part 4 of [[grp.zoo.dicn-element-orders]]). A subgroup of order $2$ is generated by an element of order $2$, so by part 1 there is exactly one. The divisors of $2n = 2^{k-1}$ are $2^i$ for $0 \le i \le k - 1$, and $\varphi(2^i) = 2^{i-1}$ for $i \ge 1$. By part 3 of [[grp.zoo.dicn-element-orders]], with $n$ even, there are $2^{i-1}$ elements of order $2^i$ for $3 \le i \le k-1$, one of order $2$, one of order $1$, and $2n + 2 = 2^{k-1} + 2$ of order $4$. For $k = 4$: $1, 1, 10, 4$ elements of orders $1, 2, 4, 8$, and $1 + 1 + 10 + 4 = 16$. $\blacksquare$

*Uses.* [[grp.zoo.dicn-element-orders]], [[grp.foundations.subgroups-of-cyclic]]. Techniques: [[tech.count-elements-by-order]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-quaternion-group-is-dicyclic check=attacked,script -->
**Example (the quaternion relations from the dicyclic ones).** Let $G$ be dicyclic of order $8$ with standard pair $(a, b)$, so $ba = a^3b$ and $a^2 = b^2$. Then

$$abab = a\,(ba)\,b = a \cdot a^3 b \cdot b = a^4 b^2 = b^2 = a^2 .$$

So $a^2 = b^2 = (ab)^2$, and this common value is the element of order $2$. Writing $i = a$, $j = b$, $k = ab$ and $-1 = a^2$, these are the relations $i^2 = j^2 = k^2 = ijk = -1$ of the quaternion group (here $ijk = (ab)(ab)$). Conversely, a concrete model: with $\sqrt{-1}$ the complex number written $i$ in Case 1 (not the quaternion $i$ just named), the matrices

$$A = \begin{pmatrix} \sqrt{-1} & 0 \\ 0 & -\sqrt{-1} \end{pmatrix}, \qquad B^{-1} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$$

satisfy $A^4 = I$, $(B^{-1})^2 = A^2 = -I$ and $B^{-1}A = A^3B^{-1}$, and they generate the eight matrices of Case 1 above. So the dicyclic group of order $8$ exists, and by part 2 of [[grp.zoo.dicn-small-and-odd-cases]] it is $Q_8$.

<!-- unit: kind=example id=grp.zoo.eg-three-quotients-of-a-group-of-order-16 check=attacked,script -->
**Example (choosing the central subgroup to divide by).** To show that a list of relations is realised by a group of order $4n$, one can start from a known group of order $8n$ in which the conjugation relation already holds, and divide by a central subgroup $N$ of order $2$. The subgroup must be chosen so that $aN$ still has order $2n$ and $bN$ still has order $4$. Take $n = 2$: $K = C_4 \rtimes C_4$ has order $16$, with $a$ and $b$ of order $4$ and $bab^{-1} = a^{-1}$, and its centre $\lbrace e, a^2, b^2, a^2b^2 \rbrace$ contains three subgroups of order $2$.

| $N$ | order of $aN$ | order of $bN$ | $K/N$ |
|---|---|---|---|
| $\lbrace e, a^2b^2 \rbrace$ | $4$ | $4$ | $Q_8$ |
| $\lbrace e, b^2 \rbrace$ | $4$ | $2$ | $D_4$ |
| $\lbrace e, a^2 \rbrace$ | $2$ | $4$ | $C_2 \times C_4$ |

Only the first choice keeps both orders. The second makes $b$ an involution and gives the dihedral group; the third halves the order of $a$ and gives an abelian group. One group of order $16$ has three different groups of order $8$ as central quotients. Exercise 15 does this for every $n$.

<!-- unit: kind=false-statement id=grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral check=attacked,script -->
**False: "a group with a cyclic subgroup of index $2$ and an element outside it that inverts it is dihedral."**

*Why it is tempting.* That is what a dihedral group looks like: rotations, and a reflection $s$ with $srs^{-1} = r^{-1}$.

*Witness.* $\mathrm{Dic}_3$: the subgroup $\langle a \rangle$ is cyclic of index $2$ and $bab^{-1} = a^{-1}$, but $\mathrm{Dic}_3$ has one element of order $2$ and $D_6$ has seven.

*Where the argument fails.* The description of $D_m$ needs the outside element to have order $2$, and the hypotheses do not give it. Since $\langle a \rangle$ has index $2$, it is normal with a quotient of order $2$, so $b^2$ lies in $\langle a \rangle$; as $b$ inverts every power of $a$, $b\,b^2\,b^{-1} = b^{-2}$. But $b$ also commutes with $b^2$, so $b^2 = b^{-2}$: the square $b^2$ is a power of $a$ of order $1$ or $2$. If $|a| = 2n$ is even, this gives $b^2 = e$ or $b^2 = a^n$; the first case is the dihedral group $D_{2n}$ and the second the dicyclic group $\mathrm{Dic}_n$. If $|a| = m$ is odd, the only such power is $e$, so $b$ has order $2$ and the group is $D_m$: the statement is true when the cyclic subgroup has odd order.

<!-- unit: kind=false-statement id=grp.zoo.false-dropping-a-relation-keeps-the-order check=attacked,script -->
**False: "a group generated by $a$ of order $2n$ and $b$ of order $4$ with $bab^{-1} = a^{-1}$ has order $4n$."**

*Why it is tempting.* The definition of a dicyclic group lists these three conditions, and the relation $a^n = b^2$ was derived from them.

*Witness.* For every $n \ge 1$, the semidirect product $K = C_{2n} \rtimes C_4$ of [[grp.zoo.dicn-existence]] satisfies all three conditions and has order $8n$. In it $a^n \ne b^2$. The smallest case is $n = 1$: $K = C_2 \times C_4$, with $a$ of order $2$, $b$ of order $4$ and $bab^{-1} = a = a^{-1}$, has order $8$, not $4$.

*Where the argument fails.* The derivation of $a^n = b^2$ in [[grp.zoo.dicn-uniqueness]] starts from $|G| = 4n$, which makes $\langle a \rangle$ of index $2$. Without the order, $\langle a \rangle \cap \langle b \rangle$ may be $\lbrace e \rbrace$ instead of $\lbrace e, b^2 \rbrace$. The definition needs either the order $4n$ or the relation $a^n = b^2$; the relation is what halves the order from $8n$ to $4n$.

<!-- unit: kind=false-statement id=grp.zoo.false-dicyclic-is-always-cn-by-c4 check=attacked,script -->
**False: "every dicyclic group of order $4n$ is a semidirect product $C_n \rtimes C_4$."**

*Why it is tempting.* It is true for odd $n$, and for $n = 3$ it is the usual description of the group. The subgroup $\langle a^2 \rangle$ of order $n$ is normal for every $n$, and $\langle b \rangle$ has order $4$.

*Witness.* $n = 2$: $Q_8$ has no pair of subgroups of orders $2$ and $4$ meeting only in the identity, because its only subgroup of order $2$ lies in every subgroup of order $4$. The group $C_2 \rtimes C_4$ is $C_2 \times C_4$, which is abelian with three elements of order $2$.

*Where the argument fails.* For even $n$, $\langle a^2 \rangle \cap \langle b \rangle$ contains $b^2 = a^n = (a^2)^{n/2}$, so the two subgroups do not meet in $\lbrace e \rbrace$. Exercise 7 puts a finger on the step.

<!-- unit: kind=false-statement id=grp.zoo.false-unique-involution-means-cyclic-or-two-group check=attacked,script -->
**False: "a finite group with exactly one element of order $2$ is cyclic or a $2$-group."**

*Why it is tempting.* For $2$-groups, exactly one element of order $2$ forces the group to be cyclic or generalised quaternion ([[grp.pgroups.unique-subgroup-of-order-p]]), and the familiar examples are $C_{2m}$ and $Q_8$.

*Witness.* $\mathrm{Dic}_3$ has order $12$, is not abelian, and has exactly one element of order $2$. So does every $\mathrm{Dic}_n$ with $n \ge 2$ not a power of $2$: it is not abelian and has one element of order $2$ ([[grp.zoo.dicn-element-orders]]), and its order $4n$ is not a power of $2$. (When $n$ is a power of $2$, $\mathrm{Dic}_n$ is a $2$-group and is not a witness.)

*Where the argument fails.* The theorem is about $2$-groups. For a general finite group $G$, exactly one element $z$ of order $2$ does not force $G$ to be a $2$-group or cyclic. It does force two things. First, $z$ is central, because each conjugate $gzg^{-1}$ has order $2$ and so equals $z$. Second, a Sylow $2$-subgroup $P$ of $G$ ([[grp.sylow.existence]]) has exactly one element of order $2$ (it has at least one when $G$ has even order, by [[grp.actions.cauchy]], and $z$ is the only candidate), so $P$ is cyclic or generalised quaternion by [[grp.pgroups.unique-subgroup-of-order-p]]. In $\mathrm{Dic}_3$, $P = \langle b \rangle$ is cyclic of order $4$; in $\mathrm{Dic}_6$, $P = \langle a^3, b \rangle$ is $Q_8$ (Exercise 10). The rest of the group is restricted too: when $P$ has order $2$ and $G$ has a subgroup $M$ of index $2$, Exercise 11 shows that $G = M \times P$.

<!-- unit: kind=false-statement id=grp.zoo.false-same-class-sizes-means-isomorphic check=attacked,script -->
**False: "two groups of the same order whose conjugacy classes have the same sizes are isomorphic."**

*Why it is tempting.* The class sizes determine the order of the centre and the possible orders of normal subgroups, which looks like a lot of information.

*Witness.* $\mathrm{Dic}_3$ and $D_6$ both have class sizes $1, 1, 2, 2, 3, 3$; $Q_8$ and $D_4$ both have $1, 1, 2, 2, 2$. In each pair the numbers of elements of order $2$ differ ($1$ against $7$, and $1$ against $5$).

*Where the argument fails.* Class sizes record how elements are conjugated, not what their powers are. In $\mathrm{Dic}_n$ and in $D_{2n}$ the elements $a^ib$ are conjugated in the same way; they square to $a^n$ in one group and to $e$ in the other.

## Exercises

In these exercises $\mathrm{Dic}_n$ is a dicyclic group of order $4n$ with standard pair of generators $(a, b)$, unless something else is said.

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $\mathrm{Dic}_3$, find the order of each of the twelve elements $a^i b^j$ ($0 \le i \le 5$, $j \in \lbrace 0, 1 \rbrace$). How many elements of order $2$ are there?

<details>
<summary>Solution</summary>

**Answer.** $e$: $1$; $a$: $6$; $a^2$: $3$; $a^3$: $2$; $a^4$: $3$; $a^5$: $6$; each of $b, ab, a^2b, a^3b, a^4b, a^5b$: $4$. There is exactly one element of order $2$, namely $a^3$.

The order of $a^k$ in the cyclic group $\langle a \rangle$ of order $6$ is $6/\gcd(6, k)$. For the others, $(a^ib)^2 = a^i(ba^i)b = a^ia^{-i}b^2 = b^2 = a^3 \ne e$ and $(a^ib)^4 = a^6 = e$, so the order is $4$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The same sorting by order separates the groups of order $12$ in [[grp.classification.order-12]] and the groups of order $8$ in [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $\mathrm{Dic}_5$ (order $20$, $|a| = 10$), write each of the following as $a^i b^j$ with $0 \le i \le 9$ and $j \in \lbrace 0, 1 \rbrace$:

(a) $(a^3b)(a^7b)$; (b) $(a^7b)^{-1}$; (c) $b\,a^4\,b^{-1}$; (d) $a^4\,b\,a^7\,b^3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $a$. (b) $a^2b$. (c) $a^6$. (d) $a^7$.

Use $ba^k = a^{-k}b$ and $b^2 = a^5$. (a) $a^3\,(b a^7)\,b = a^3a^{-7}b^2 = a^{-4}a^5 = a$. (b) By (a)'s method, $(a^7b)(a^kb) = a^{7-k+5}$, which is $e$ when $k \equiv 12 \equiv 2$ modulo $10$; so the inverse is $a^2b$. (c) $ba^4b^{-1} = a^{-4} = a^6$. (d) $a^4\,(ba^7)\,b^3 = a^4a^{-7}b^4 = a^{-3} = a^7$.

**Techniques.** [[tech.rewrite-to-a-normal-form]].

**Where else.** Products in a dihedral group are computed the same way from $sr = r^{-1}s$ ([[grp.zoo.dn]]); so are products in the groups of order $pq$ ([[grp.sylow.order-pq]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false: for every $n \ge 2$, the group $\mathrm{Dic}_n$ has exactly $2n$ elements of order $4$.

<details>
<summary>Solution</summary>

**Answer.** False. $\mathrm{Dic}_2 = Q_8$ has $6$ elements of order $4$, not $4$.

The $2n$ elements outside $\langle a \rangle$ have order $4$. But $\langle a \rangle$, cyclic of order $2n$, also contains elements of order $4$ when $4$ divides $2n$, that is, when $n$ is even: $a^{n/2}$ and $a^{3n/2}$. So the count is $2n$ for odd $n$ and $2n + 2$ for even $n$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** Counting elements of order $4$ separates $Q_8$ (six) from $D_4$ (two), see [[grp.zoo.q8]] and [[grp.zoo.d4]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.04 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 4.** Let $n$ be even. The following argument shows that the subgroup $H = \langle a^2, b \rangle$ of $\mathrm{Dic}_n$ is dicyclic of order $2n = 4 \cdot \tfrac{n}{2}$. Supply step 3.

1. $x = a^2$ has order $n = 2 \cdot \tfrac{n}{2}$, because $|a| = 2n$.
2. $y = b$ has order $4$ and $yxy^{-1} = ba^2b^{-1} = a^{-2} = x^{-1}$.
3. $H$ has exactly $2n$ elements, because …
4. So $H$ is generated by $x$ of order $2 \cdot \tfrac n2$ and $y$ of order $4$ with $yxy^{-1} = x^{-1}$ and has order $4 \cdot \tfrac n2$: it is dicyclic.

<details>
<summary>Solution</summary>

**Step 3.** Let $T$ be the set of elements $a^{2i}b^j$ with $0 \le i < n$ and $j \in \lbrace 0, 1 \rbrace$. By part 2 of [[grp.zoo.dicn-uniqueness]] these are $2n$ different elements of $\mathrm{Dic}_n$. The set $T$ is closed under multiplication: by part 3 of the same theorem, $(a^{2i}b^j)(a^{2k}b^l)$ is $a^{2i \pm 2k}b^{j+l}$, or $a^{2i - 2k + n}$ when $j = l = 1$, and all these exponents of $a$ are even because $n$ is even. A finite non-empty set closed under multiplication is a subgroup. $T$ contains $a^2$ and $b$, and each of its elements is a product of powers of $a^2$ and $b$, so $T = H$.

Beyond making $\tfrac n2$ an integer in steps 1 and 4, the evenness of $n$ is used once, in step 3, to keep the exponent $2i - 2k + n$ even. For odd $n$ the subgroup $\langle a^2, b \rangle$ contains $b^2a^{-(n-1)} = a$ and is the whole group.

**Techniques.** [[tech.rewrite-to-a-normal-form]].

**Where else.** The rotations of even index together with one reflection form a dihedral subgroup of index $2$ in $D_{2m}$ in the same way ([[grp.zoo.dn]]); Exercise 16 lists all subgroups of this kind.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** Let $K$ be a group of order $8n$ generated by an element $a$ of order $2n$ and an element $b$ of order $4$ with $bab^{-1} = a^{-1}$ and $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$. True or false: for every $n \ge 1$, the centre of $K$ is $\lbrace e, a^n, a^nb^2, b^2 \rbrace$ and has order $4$.

<details>
<summary>Solution</summary>

**Answer.** False: it fails for $n = 1$ and holds for every $n \ge 2$.

For $n = 1$ the relation reads $bab^{-1} = a^{-1} = a$, so $a$ and $b$ commute, $K$ is abelian (it is $C_2 \times C_4$) and its centre is all of $K$, of order $8$.

For $n \ge 2$: since $\langle a \rangle$ is normalised by $a$ and $b$ it is normal, so $\langle a \rangle\langle b \rangle$ is a subgroup; it has $2n \cdot 4$ elements because the intersection is $\lbrace e \rbrace$, so every element of $K$ is $a^ib^j$ for exactly one pair $0 \le i < 2n$, $0 \le j < 4$. An element is central exactly when it commutes with $a$ and with $b$. From $ba^k = a^{-k}b$: $(a^ib^j)a = a^{i + (-1)^j}b^j$ and $a(a^ib^j) = a^{i+1}b^j$, which agree exactly when $(-1)^j \equiv 1$ modulo $2n$; as $2n \ge 4$, that means $j$ is even. And $b(a^ib^j) = a^{-i}b^{j+1}$, $(a^ib^j)b = a^ib^{j+1}$, which agree exactly when $a^{2i} = e$, that is, $i \in \lbrace 0, n \rbrace$. So the centre is $\lbrace e, a^n, b^2, a^nb^2 \rbrace$. The step that breaks for $n = 1$ is "$(-1)^j \equiv 1$ modulo $2n$ means $j$ is even".

**Techniques.** [[tech.check-on-generators]].

**Where else.** The centre of a dihedral group is found by the same two tests, and there too the smallest cases behave differently ([[grp.zoo.dn]]); the test on generators also gives the centre of the groups in [[grp.zoo.heisenberg-p]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** Let $G$ be a group of order $4n$ and let $a, b \in G$ with $|a| = 2n$ and $|b| = 4$. Five of the seven lines below, put in the right order, prove that $b^2 = a^n$. Give the order, and say which two lines do not belong.

- **P.** So $2n$ divides $2k$ and does not divide $k$; hence $k = nt$ with $t$ odd.
- **Q.** Hence the square of every element of $G$ lies in $\langle a \rangle$; in particular $b^2 = a^k$ for some integer $k$.
- **R.** The subgroups $\langle a \rangle$ and $\langle b \rangle$ meet only in $e$, because $b \notin \langle a \rangle$.
- **S.** The subgroup $\langle a \rangle$ has $2n$ elements, so it has index $2$ in $G$; it is therefore normal, with a quotient of order $2$.
- **T.** Therefore $b^2 = a^{nt} = (a^n)^t = a^n$, since $(a^n)^2 = e$ and $t$ is odd.
- **U.** Conjugation by $b$ sends $a$ to $a^{-1}$, so $b^2$ commutes with $a$.
- **V.** This $a^k$ satisfies $(a^k)^2 = b^4 = e$ and $a^k = b^2 \ne e$, because $b$ has order $4$.

<details>
<summary>Solution</summary>

**Answer.** S, Q, V, P, T. Lines R and U do not belong.

S gives the quotient of order $2$; Q uses it (in a group of order $2$ every square is the identity); V computes the order of the element $a^k$ that Q introduced; P translates V into divisibility, using $|a| = 2n$; T concludes. Each of Q, V, P, T refers to what the line before it produced, so no other order works.

Line R is false: the proof shows $b^2 \in \langle a \rangle \cap \langle b \rangle$ and $b^2 \ne e$. Line U assumes a relation that is not among the hypotheses, and even where it holds it is not needed: the conclusion $b^2 = a^n$ follows from the three orders alone.

**Techniques.** None from the registry. The proof is the fact that an index-$2$ subgroup contains all squares, followed by the description of the elements of order $2$ in a cyclic group.

**Where else.** The same first step (an outside element has a power inside a normal cyclic subgroup, and the possibilities for that power are few) organises [[grp.classification.order-8]] and [[grp.classification.order-2p]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** The following argument claims to show that for every $n \ge 2$ the group $\mathrm{Dic}_n$ is the internal semidirect product of $\langle a^2 \rangle$ by $\langle b \rangle$. Exactly one step is wrong. Which, and for which $n$ is that step correct?

1. $a\,a^2\,a^{-1} = a^2$ and $b\,a^2\,b^{-1} = a^{-2}$, so both generators normalise $\langle a^2 \rangle$, and $\langle a^2 \rangle$ is normal.
2. $a^2$ has order $n$ and $b$ has order $4$.
3. An element of $\langle a^2 \rangle \cap \langle b \rangle$ is a power of $b$ lying in $\langle a \rangle$, so it is $e$ or $b^2 = a^n$. As $a^n$ is not a power of $a^2$, the intersection is $\lbrace e \rbrace$.
4. Hence $\langle a^2 \rangle \langle b \rangle$ has $n \cdot 4$ elements and equals $\mathrm{Dic}_n$.
5. A normal subgroup and a subgroup that meet in $\lbrace e \rbrace$ and whose product is the whole group form an internal semidirect product.

<details>
<summary>Solution</summary>

**Answer.** Step 3, at "$a^n$ is not a power of $a^2$". That is correct exactly when $n$ is odd.

The powers of $a^2$ are the $a^m$ with $m$ even modulo $2n$. If $n$ is even, $a^n = (a^2)^{n/2}$ is one of them, so the intersection is $\lbrace e, a^n \rbrace$, the product in step 4 has only $n \cdot 4 / 2 = 2n$ elements, and the conclusion is false (part 4 of [[grp.zoo.dicn-small-and-odd-cases]]). If $n$ is odd, $n$ is not even modulo $2n$, step 3 is correct and the argument is the proof of part 3 of that theorem. Steps 1, 2, 4 and 5 are correct as inferences from what precedes them.

**Techniques.** [[tech.recognise-a-product-from-inside]]; the flaw is in checking its hypothesis that the two subgroups meet only in the identity.

**Where else.** The same check decides whether $C_{mn}$ is the product of its subgroups of orders $m$ and $n$ ([[grp.products.crt]]) and whether a normal subgroup has a complement at all ([[grp.products.complement]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** For the generalised quaternion group $Q_{16} = \mathrm{Dic}_4$ (so $|a| = 8$), list the conjugacy classes, give the class equation, and give the orders of the centre and of the derived subgroup.

<details>
<summary>Solution</summary>

**Answer.** Seven classes: $\lbrace e \rbrace$, $\lbrace a^4 \rbrace$, $\lbrace a, a^7 \rbrace$, $\lbrace a^2, a^6 \rbrace$, $\lbrace a^3, a^5 \rbrace$, $\lbrace b, a^2b, a^4b, a^6b \rbrace$, $\lbrace ab, a^3b, a^5b, a^7b \rbrace$. Class equation: $16 = 1 + 1 + 2 + 2 + 2 + 4 + 4$. The centre has order $2$ and the derived subgroup has order $4$.

The classes are those of [[grp.zoo.dicn-classes]] with $n = 4$: conjugation by $b$ inverts each power of $a$, conjugation by $a$ sends $a^ib$ to $a^{i+2}b$, and conjugation by $b$ sends $a^ib$ to $a^{-i}b$. The centre is the union of the classes of size $1$: $\lbrace e, a^4 \rbrace$. For the derived subgroup: $bab^{-1}a^{-1} = a^{-2}$, so it contains $\langle a^2 \rangle$, of order $4$. The subgroup $\langle a^2 \rangle$ is normal (a union of the classes $\lbrace e \rbrace$, $\lbrace a^4 \rbrace$, $\lbrace a^2, a^6 \rbrace$) with a quotient of order $4$, which is abelian; so the derived subgroup is contained in $\langle a^2 \rangle$ and equals it.

**Techniques.** None from the registry. The solution conjugates normal forms by the two generators.

**Where else.** The dihedral group $D_8$ of order $16$ has the same seven class sizes ([[grp.zoo.dn]]); see [[grp.zoo.false-same-class-sizes-means-isomorphic]]. Class sizes summing to the order is [[grp.actions.class-equation]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $n \ge 1$, let $H$ be any group, and let $a, b \in H$ satisfy $a^n = b^2$ and $bab^{-1} = a^{-1}$. No orders are assumed.

(a) Show that $a^{2n} = e$.
(b) Show that $\langle a, b \rangle$ has at most $4n$ elements.
(c) Show that if $\langle a, b \rangle$ has exactly $4n$ elements, then $|a| = 2n$ and $|b| = 4$.
(d) Show that the group given by the presentation $\langle a, b \mid a^n = b^2,\ bab^{-1} = a^{-1} \rangle$ has exactly $4n$ elements.

<details>
<summary>Solution</summary>

(a) The element $b$ commutes with $b^2 = a^n$. So $a^n = b\,a^n\,b^{-1} = (bab^{-1})^n = a^{-n}$, and $a^{2n} = e$.

(b) Let $T$ be the set of elements $a^ib^j$ with $0 \le i < 2n$ and $j \in \lbrace 0, 1 \rbrace$; it has at most $4n$ elements and contains $e$. We show that $T$ is closed under left multiplication by $a$, $a^{-1}$, $b$ and $b^{-1}$. For $a$: $a \cdot a^ib^j = a^{i+1}b^j$, and the exponent may be reduced modulo $2n$ by (a). For $a^{-1} = a^{2n-1}$: apply the previous case $2n - 1$ times. For $b$: from $bab^{-1} = a^{-1}$ we get $ba^i = a^{-i}b$, so $b \cdot a^i = a^{-i}b \in T$ and $b \cdot a^ib = a^{-i}b^2 = a^{-i+n} \in T$. For $b^{-1}$: $b^{-1} = b^{-2}b = a^{-n}b$, a product of elements already treated. Every element of $\langle a, b \rangle$ is a product of factors $a^{\pm 1}$ and $b^{\pm 1}$; multiplying them one at a time onto $e$ from the left never leaves $T$. So $\langle a, b \rangle \subseteq T$.

(c) If $\langle a, b \rangle$ has $4n$ elements, then by (b) it equals $T$ and the $4n$ expressions $a^ib^j$ are different elements. In particular $e, a, \dots, a^{2n-1}$ are different, so $|a| \ge 2n$, and $|a| = 2n$ by (a). Then $b^2 = a^n$ has order $2$, so $|b| = 4$.

(d) Let $P$ be the group given by the presentation ([[grp.free.presentation]]). Its generators satisfy the two relations, so $|P| \le 4n$ by (b). The matrices $A$ and $B$ of [[grp.zoo.dicn-matrix-model]] satisfy $A^n = B^2$ and $BAB^{-1} = A^{-1}$, so by [[grp.free.von-dyck]] there is a homomorphism from $P$ onto $\langle A, B \rangle$ sending $a$ to $A$ and $b$ to $B$. Since $\langle A, B \rangle$ has $4n$ elements, $|P| \ge 4n$.

Parts (a) to (c) show that the second formulation in [[grp.zoo.dicn]] implies the first.

**Techniques.** [[tech.rewrite-to-a-normal-form]] for the upper bound in (b); [[tech.define-on-generators-and-check-relations]] and [[tech.detect-in-a-concrete-model]] for the lower bound in (d).

**Where else.** The same two-sided count gives the order of a dihedral group from its presentation ([[grp.zoo.dn]]) and of the groups in [[grp.free.metacyclic-by-generators]]; in [[grp.free.reduced-words]] the lower bound is obtained by an action instead of a matrix model.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** Write $n = 2^s m$ with $m$ odd and $s \ge 0$. Show that $\mathrm{Dic}_n$ has a normal cyclic subgroup $C$ of order $m$ and a subgroup $Q$ of order $2^{s+2}$ that is itself dicyclic, with $C \cap Q = \lbrace e \rbrace$ and $CQ = \mathrm{Dic}_n$. Describe how each of the two generators of $Q$ that you use acts on $C$ by conjugation. What does this say about $\mathrm{Dic}_6$?

<details>
<summary>Solution</summary>

The order of $a$ is $2n = 2^{s+1}m$. Put $C = \langle a^{2^{s+1}} \rangle$, of order $m$, and $x = a^m$, of order $2^{s+1} = 2 \cdot 2^s$. Put $Q = \langle x, b \rangle$.

*$C$ is normal.* $a$ commutes with $a^{2^{s+1}}$ and $b$ inverts it, so both generators of $\mathrm{Dic}_n$ normalise $C$.

*$Q$ is dicyclic of order $2^{s+2}$.* We have $|x| = 2 \cdot 2^s$, $|b| = 4$ and $bxb^{-1} = x^{-1}$. The elements $x^ib^j = a^{mi}b^j$ with $0 \le i < 2^{s+1}$, $j \in \lbrace 0, 1 \rbrace$ are $2^{s+2}$ different elements by part 2 of [[grp.zoo.dicn-uniqueness]]. They are closed under multiplication, since $bx^k = x^{-k}b$ and $b^2 = a^n = (a^m)^{2^s} = x^{2^s}$ is a power of $x$. So they form the subgroup $Q$, which has order $4 \cdot 2^s$ and satisfies the definition with standard pair $(x, b)$.

*$C \cap Q = \lbrace e \rbrace$ and $CQ = G$.* The order of $C \cap Q$ divides the odd number $m$ and the power of two $2^{s+2}$, so it is $1$. By [[grp.cosets.product-formula]], $|CQ| = m \cdot 2^{s+2} = 4n$.

So $\mathrm{Dic}_n = C \rtimes Q$ ([[grp.products.internal-semidirect-product]]). The generator $x = a^m$ of $Q$ commutes with $C$, and $b$ inverts every element of $C$. The subgroup $Q$ is a Sylow $2$-subgroup: cyclic of order $4$ if $s = 0$, and the generalised quaternion group of order $2^{s+2}$ if $s \ge 1$.

For $n = 6$: $\mathrm{Dic}_6 = C_3 \rtimes Q_8$, where the subgroup $\langle a^3 \rangle$ of order $4$ in $Q_8 = \langle a^3, b \rangle$ acts as the identity on $C_3 = \langle a^4 \rangle$ and the elements outside it invert $C_3$.

**Techniques.** [[tech.recognise-a-product-from-inside]]; the coprime orders are used as in [[tech.squeeze-by-coprime-divisibility]].

**Where else.** Splitting off the odd part of a cyclic group is [[grp.products.crt]]; a normal subgroup of order prime to its index has a complement in general, which is the Schur–Zassenhaus theorem; the dihedral group $D_{2^s m}$ splits in the same way as $C_m \rtimes D_{2^s}$ ([[grp.zoo.dn]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.11 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 11.** For each order, give a non-abelian group of that order with exactly one element of order $2$, or show that none exists: (a) order $20$; (b) order $18$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\mathrm{Dic}_5$. (b) None exists.

(a) $\mathrm{Dic}_5$ has order $20$, is not abelian because $5 \ge 2$, and its only element of order $2$ is $a^5$ ([[grp.zoo.dicn-element-orders]]).

(b) Let $G$ have order $18$ and exactly one element $z$ of order $2$. For $g \in G$ the conjugate $gzg^{-1}$ has order $2$, so it is $z$; hence $z$ is central. By [[grp.sylow.existence]] $G$ has a subgroup $P$ of order $9$. A group of order $9 = 3^2$ is abelian ([[grp.pgroups.order-p-squared]]). The order of $P \cap \langle z \rangle$ divides $9$ and $2$, so it is $1$, and $P\langle z \rangle$ has $9 \cdot 2 = 18$ elements ([[grp.cosets.product-formula]]), so $G = P\langle z \rangle$. Any two elements $pz^\epsilon$ and $qz^\delta$ of $G$ (with $p, q \in P$) commute, because $p$ and $q$ commute and $z$ commutes with everything. So $G$ is abelian.

The same argument shows more. Let $G$ have order $2m$ with $m$ odd and exactly one element $z$ of order $2$, and suppose $G$ has a subgroup $M$ of order $m$ (such a subgroup always exists for these orders, a fact proved elsewhere and not used in (b)). Then, as above, $z$ is central, $M \cap \langle z \rangle = \lbrace e \rbrace$ and $G = M \times \langle z \rangle$. So a non-abelian example of order $2m$ with $m$ odd needs a non-abelian group of odd order $m$; the smallest such $m$ is $21$, and $C_2 \times (C_7 \rtimes C_3)$ of order $42$ ([[grp.zoo.c7-c3]]) is an example.

**Techniques.** [[tech.recognise-a-product-from-inside]] in (b); none from the registry in (a), which reads off a theorem of this lesson.

**Where else.** An element that is the only one of its kind is fixed by every conjugation: this is [[tech.show-normal-by-uniqueness]] applied to an element instead of a subgroup. The product decomposition is the one used for groups of order $2p$ in [[grp.classification.order-2p]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.12 form=compute marking=rule level=3 check=attacked -->
**Exercise 12.** (a) How many automorphisms does $\mathrm{Dic}_3$ have? (b) How many does $\mathrm{Dic}_n$ have, for $n \ge 3$? (c) Your count in (b), evaluated at $n = 2$, gives $8$, but $Q_8$ has $24$ automorphisms. Which step of the count fails for $n = 2$?

<details>
<summary>Solution</summary>

**Answer.** (a) $12$. (b) $2n\,\varphi(2n)$. (c) For $n = 2$ the subgroup $\langle a \rangle$ is not the only cyclic subgroup of order $2n$, so an automorphism need not send $a$ to a power of $a$.

(b) Let $G = \mathrm{Dic}_n$ with $n \ge 3$ and let $\phi$ be an automorphism. An automorphism is determined by the images of the generators $a$ and $b$, and it preserves orders. The elements outside $\langle a \rangle$ have order $4 < 2n$, so $\phi(a)$, of order $2n$, is $a^k$ with $\gcd(k, 2n) = 1$: there are $\varphi(2n)$ choices. Then $\phi(\langle a \rangle) = \langle a \rangle$, and as $b \notin \langle a \rangle$ and $\phi$ is a bijection, $\phi(b) \notin \langle a \rangle$: so $\phi(b) = a^ib$ for one of the $2n$ values of $i$. Hence there are at most $2n\,\varphi(2n)$ automorphisms.

Each choice occurs. Let $x = a^k$ with $\gcd(k, 2n) = 1$ and $y = a^ib$. Then $|x| = 2n$, $|y| = 4$, and $yxy^{-1} = a^{-k} = x^{-1}$ (conjugation by $a^i$ fixes $a^k$ and conjugation by $b$ inverts it). The subgroup $\langle x, y \rangle$ contains $\langle x \rangle = \langle a \rangle$ and the element $y$ outside it, so its order is greater than $2n$ and divides $4n$: it is $G$. So $(x, y)$ is a standard pair of generators of $G$, and part 4 of [[grp.zoo.dicn-uniqueness]] gives an isomorphism from $G$ to $G$ sending $a$ to $x$ and $b$ to $y$.

(a) $2 \cdot 3 \cdot \varphi(6) = 6 \cdot 2 = 12$.

(c) For $n = 2$ the elements outside $\langle a \rangle$ have order $4 = 2n$, and the step "$\phi(a)$ is a power of $a$" fails. Any of the $6$ elements of order $4$ can be the image of $a$, and then any of the $4$ elements of order $4$ outside the subgroup it generates can be the image of $b$; each such pair $(x, y)$ is a standard pair. Indeed $x$ and $y$ have order $4 = 2n$; $y \notin \langle x \rangle$, so $\langle x, y \rangle$ has more than $4$ elements and is $Q_8$; and $yxy^{-1}$ has order $4$, lies in the normal subgroup $\langle x \rangle$ of index $2$ and is not $x$ (otherwise $x$ would commute with $y$ and $Q_8 = \langle x, y \rangle$ would be abelian), so $yxy^{-1} = x^{-1}$. Part 4 of [[grp.zoo.dicn-uniqueness]] then gives an automorphism for each of the $6 \cdot 4 = 24$ pairs, and different pairs give different automorphisms.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** The automorphisms of a cyclic group are counted in the same way in [[grp.homs.aut-of-cyclic]], and those of a dihedral group $D_m$ ($m \ge 3$) number $m\,\varphi(m)$ by the same argument ([[grp.zoo.dn]]); the set of maps $a \mapsto a^k$, $b \mapsto a^ib$ is a copy of the holomorph of $C_{2n}$ ([[grp.products.holomorph]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find the smallest $m$ such that the symmetric group $S_m$ has a subgroup isomorphic to $\mathrm{Dic}_3$.

<details>
<summary>Solution</summary>

**Answer.** $m = 7$.

*$m \ge 7$.* Suppose $G = \mathrm{Dic}_3$ is a subgroup of $S_m$, so that $G$ acts on the $m$ points and only $e$ fixes every point. Each orbit has size $12/|H|$, where $H$ is the stabiliser of one of its points ([[grp.actions.orbit-stabiliser]]), and the stabilisers of the other points of the orbit are the conjugates of $H$ ([[grp.actions.stabilisers-conjugate]]). So a normal subgroup contained in $H$ fixes every point of the orbit.

The element $a^3$ moves some point; let $O_1$ be its orbit and $H_1$ the stabiliser of a point of $O_1$. If $|H_1|$ were even, $H_1$ would contain an element of order $2$ ([[grp.actions.cauchy]]), which must be $a^3$; then the normal subgroup $\lbrace e, a^3 \rbrace$ would fix every point of $O_1$, which is not so. So $|H_1|$ is odd, hence $1$ or $3$, and $|O_1|$ is $12$ or $4$.

The element $a^2$ moves some point; let $O_2$ be its orbit and $H_2$ the stabiliser of a point of $O_2$. If $3$ divided $|H_2|$, then $H_2$ would contain an element of order $3$, that is, $a^2$ or $a^4$, and so the normal subgroup $\langle a^2 \rangle$, which would then fix every point of $O_2$. So $|H_2|$ is $1$, $2$ or $4$, and $|O_2|$ is $12$, $6$ or $3$.

If $O_1 = O_2$, its size is in both lists, so it is $12$ and $m \ge 12$. Otherwise $m \ge |O_1| + |O_2| \ge 4 + 3 = 7$.

*$m = 7$ works.* In $S_7$ let $x = (1\,2\,3)(4\,6)(5\,7)$ and $y = (1\,2)(4\,5\,6\,7)$. Then $|x| = 6$, $|y| = 4$, $x^3 = (4\,6)(5\,7) = y^2$, and $yxy^{-1}$ is obtained by applying $y$ to the entries of the cycles of $x$: $yxy^{-1} = (2\,1\,3)(5\,7)(6\,4) = (1\,3\,2)(4\,6)(5\,7) = x^{-1}$. By Exercise 9(b), $\langle x, y \rangle$ has at most $12$ elements. It contains the $6$ elements of $\langle x \rangle$ and also $y$, which is not in $\langle x \rangle$ because it does not commute with $x$; so its order is more than $6$ and divisible by $6$, hence $12$. So $\langle x, y \rangle$ is dicyclic of order $12$. It has an orbit of size $3$ and an orbit of size $4$, as the lower bound predicted.

**Techniques.** [[tech.let-the-group-act]]: the question about subgroups of $S_m$ is turned into one about orbits and stabilisers.

**Where else.** The same argument shows that $Q_8$ is not a subgroup of $S_7$: every subgroup other than $\lbrace e \rbrace$ contains $-1$, so a faithful action has an orbit of size $8$ ([[grp.zoo.q8]]). The kernel of the action on the cosets of $H$ is the core of $H$ ([[grp.cosets.core]], [[grp.actions.coset-action]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.14 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 14.** True or false: a finite group that is not cyclic, has a cyclic subgroup of index $2$ and has exactly one element of order $2$ is dicyclic.

<details>
<summary>Solution</summary>

**Answer.** False. A witness is $W = C_3 \times Q_8$, of order $24$.

Let $g$ generate $C_3$. The element $(g, i)$ has order $\operatorname{lcm}(3, 4) = 12$, so it generates a cyclic subgroup of index $2$. An element $(u, v)$ of order $2$ has $u^2 = e$, so $u = e$, and then $v$ has order $2$, so $v = -1$: there is exactly one. $W$ is not abelian, so not cyclic. If $W$ were dicyclic it would be dicyclic of order $4 \cdot 6$, and its centre would have order $2$ by part 4 of [[grp.zoo.dicn-element-orders]]; but the centre of $W$ is $C_3 \times \lbrace \pm 1 \rbrace$, of order $6$.

What fails: in a dicyclic group the elements outside the cyclic subgroup invert it. In $W$ the element $(e, j)$ conjugates $(g, i)$ to $(g, -i) = (g, i)^7$, not to $(g, i)^{-1} = (g, i)^{11}$. For $2$-groups the statement is true, by [[grp.pgroups.unique-subgroup-of-order-p]].

**Techniques.** [[tech.distinguish-by-an-invariant]], the invariant being the order of the centre.

**Where else.** The possible actions of an outside element on a cyclic subgroup of index $2$ are worked through in [[grp.classification.order-4p]] and [[grp.classification.order-8]]; for the groups of order $12$ the centre does not help in the same way, since $\mathrm{Dic}_3$ and $D_6$ both have a centre of order $2$, and the number of elements of order $2$ separates them instead.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** Let $n \ge 1$ and let $K = C_{2n} \rtimes C_4$ be the group of order $8n$ of [[grp.zoo.dicn-existence]], with $a$ of order $2n$, $b$ of order $4$ and $bab^{-1} = a^{-1}$. The elements $a^n$, $b^2$ and $a^nb^2$ are central of order $2$. Identify the three quotients of $K$ by the subgroups they generate. For which $n$ are two of the three quotients isomorphic to each other?

<details>
<summary>Solution</summary>

In each quotient write $\bar a$, $\bar b$ for the images of $a$, $b$. Each quotient has order $4n$, is generated by $\bar a$ and $\bar b$, and satisfies $\bar b \bar a \bar b^{-1} = \bar a^{-1}$. Recall that every element of $K$ is $a^ib^j$ for exactly one pair $0 \le i < 2n$, $0 \le j < 4$.

*$K/\langle a^nb^2 \rangle$* is $\mathrm{Dic}_n$, by [[grp.zoo.dicn-existence]].

*$K/\langle b^2 \rangle$.* Here $\bar a$ has order $2n$ (no power of $a$ other than $e$ lies in $\lbrace e, b^2 \rbrace$) and $\bar b$ has order $2$. A group of order $4n$ generated by an element of order $2n$ and an element of order $2$ inverting it is the dihedral group $D_{2n}$ when $2n \ge 3$ ([[grp.zoo.dn]]); for $n = 1$ it is a group of order $4$ with two different elements of order $2$, the Klein four-group.

*$K/\langle a^n \rangle$.* Here $\bar a$ has order $n$ and $\bar b$ has order $4$, and $\langle \bar a \rangle \cap \langle \bar b \rangle$ is trivial (if $a^ib^{-j} \in \lbrace e, a^n \rbrace$ then $b^j = e$). So this quotient is the semidirect product $M_n = C_n \rtimes C_4$ with $C_4$ acting by inversion.

*Comparisons, by counting elements of order $2$.* $\mathrm{Dic}_n$ has $1$. The dihedral quotient has $2n + 1$: the $2n$ elements outside $\langle \bar a \rangle$ and $\bar a^{\,n}$ (for $n = 1$ this reads $3$, correct for the Klein four-group). In $M_n$, write an element as $\bar a^{\,i}\bar b^{\,j}$. If $j$ is odd its square is $\bar b^{\,2j} = \bar b^{\,2} \ne e$. If $j \in \lbrace 0, 2 \rbrace$ the element commutes with $\bar a$ and its square is $\bar a^{\,2i}$, which is $e$ when $i = 0$ or, for even $n$, $i = n/2$. So $M_n$ has $1$ element of order $2$ if $n$ is odd and $3$ if $n$ is even.

Since $2n + 1 \ge 3 > 1$, the dihedral quotient is never isomorphic to $\mathrm{Dic}_n$. It is never isomorphic to $M_n$ either: the counts $2n + 1$ and $3$ agree only for $n = 1$, where $n$ is odd and $M_1$ has $1$. For even $n$, $M_n$ has $3$ elements of order $2$ and is not $\mathrm{Dic}_n$. For odd $n$, $M_n \cong \mathrm{Dic}_n$ by part 3 of [[grp.zoo.dicn-small-and-odd-cases]].

So: the three quotients are $\mathrm{Dic}_n$, $D_{2n}$ (or $V_4$ when $n = 1$) and $C_n \rtimes C_4$; for even $n$ they are three different groups, and for odd $n$ the first and the third are isomorphic and the second differs from them.

A reader might also find: for odd $n$ the isomorphism of the first and third quotients comes from an automorphism of $K$ that exchanges $a^n$ and $a^nb^2$, namely $a \mapsto ab^2$, $b \mapsto b$; and the quotient of $K$ by its whole centre is $D_n$ for $n \ge 3$.

**Techniques.** [[tech.work-in-a-quotient]], [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** The example [[grp.zoo.eg-three-quotients-of-a-group-of-order-16]] is the case $n = 2$. Dividing the Heisenberg group or $C_4 \times C_4$ by different central subgroups of the same order also gives different quotients ([[grp.pgroups.order-p-cubed]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.dicyclic-groups.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $G = \mathrm{Dic}_n$. For a positive integer $m$ let $\tau(m)$ be the number of positive divisors of $m$ and $\sigma(m)$ their sum.

(a) Show that the subgroups of $G$ not contained in $\langle a \rangle$ are exactly the subgroups $H_{d,i} = \langle a^d, a^ib \rangle$ with $d$ a positive divisor of $n$ and $0 \le i < d$, that these are all different, and that $H_{d,i}$ is dicyclic of order $4n/d$.
(b) Deduce that $G$ has $\tau(2n) + \sigma(n)$ subgroups, and that every subgroup of $G$ is cyclic or dicyclic.
(c) Which subgroups are normal? How many are there?

<details>
<summary>Solution</summary>

Write $A = \langle a \rangle$.

(a) *$H_{d,i}$ is dicyclic of order $4n/d$.* Let $d$ divide $n$. The element $x = a^d$ has order $2n/d = 2 \cdot \tfrac nd$, the element $y = a^ib$ has order $4$, and $yxy^{-1} = x^{-1}$. Let $T$ be the set of the elements $a^{dk}$ and $a^{dk+i}b$ for $0 \le k < 2n/d$; these are $4n/d$ different elements by part 2 of [[grp.zoo.dicn-uniqueness]]. By part 3 of that theorem $T$ is closed under multiplication: $a^{dk} \cdot a^{dl+i}b = a^{d(k+l)+i}b$, $a^{dk+i}b \cdot a^{dl} = a^{d(k-l)+i}b$, and $a^{dk+i}b \cdot a^{dl+i}b = a^{d(k-l)+n}$, where $n$ is a multiple of $d$. So $T$ is a subgroup; it contains $x$ and $y$ and consists of products of their powers, so $T = H_{d,i}$. It has order $4 \cdot \tfrac nd$ and satisfies the definition with standard pair $(x, y)$.

*They are different.* From the description of $T$: $H_{d,i} \cap A = \langle a^d \rangle$, which has order $2n/d$ and so determines $d$; and the elements of $H_{d,i}$ outside $A$ are the $a^mb$ with $m \equiv i$ modulo $d$, which determines $i$ among $0, \dots, d - 1$.

*There are no others.* Let $H$ be a subgroup not contained in $A$ and pick $a^jb \in H$. The subgroup $H \cap A$ of the cyclic group $A$ of order $2n$ is $\langle a^d \rangle$ for a unique positive divisor $d$ of $2n$ ([[grp.foundations.subgroups-of-cyclic]]). It contains $(a^jb)^2 = a^n$, so $d$ divides $n$. The product of two elements outside the index-$2$ subgroup $A$ lies in $A$, so every element of $H$ outside $A$ is $(a^jb)h$ with $h \in H \cap A$; hence $H = \langle a^d \rangle \cup \langle a^d \rangle a^jb$. Let $i$ be the remainder of $j$ modulo $d$. Then $a^ib = a^{i-j}\,a^jb \in H$ since $d$ divides $i - j$, so $H_{d,i} \subseteq H$, and both have $2 \cdot 2n/d$ elements. So $H = H_{d,i}$.

(b) The subgroups inside $A$ are the $\tau(2n)$ subgroups of a cyclic group of order $2n$, all cyclic. The others number $\sum_{d \mid n} d = \sigma(n)$ and are dicyclic by (a); the ones with $d = n$ are dicyclic of order $4$, that is, cyclic of order $4$.

(c) Every subgroup of $A$ is normal in $G$: $a$ centralises it and $b$ inverts its elements. For $H_{d,i}$: conjugation by $a$ sends $a^ib$ to $a^{i+2}b$, which lies in $H_{d,i}$ exactly when $d$ divides $2$. So $d = 1$, giving $G$ itself, or $d = 2$, which requires $n$ even and gives $H_{2,0} = \langle a^2, b \rangle$ and $H_{2,1} = \langle a^2, ab \rangle$. These two are normal because they have index $2$. So $G$ has $\tau(2n) + 1$ normal subgroups if $n$ is odd and $\tau(2n) + 3$ if $n$ is even.

Checks against known cases: $\mathrm{Dic}_3$ has $\tau(6) + \sigma(3) = 4 + 4 = 8$ subgroups, $5$ of them normal, as in [[grp.zoo.dic3-data-sheet]]; $Q_8$ has $\tau(4) + \sigma(2) = 3 + 3 = 6$, all normal; $Q_{16}$ has $\tau(8) + \sigma(4) = 4 + 7 = 11$, of which $7$ are normal.

**Techniques.** [[tech.rewrite-to-a-normal-form]] for the description of $H_{d,i}$. The organising step, intersecting an arbitrary subgroup with the cyclic subgroup of index $2$ and then looking at one element outside, is the move of [[tech.take-an-outside-element-and-find-its-relations]] applied to a subgroup.

**Where else.** The subgroups of a dihedral group are found by the same two steps, and $D_m$ has $\tau(m) + \sigma(m)$ of them ([[grp.zoo.dn]]). Part (b) for $n$ a power of $2$ is the reason the generalised quaternion groups are the exceptions in [[grp.pgroups.unique-subgroup-of-order-p]].

</details>

## Techniques in this lesson

- [[tech.rewrite-to-a-normal-form]]. Push every word into the shape $a^ib^j$ and count the shapes. Used in parts 2 and 3 of the uniqueness proof, in the closure of the matrix set $S$ in the matrix proof, and in Exercises 2, 4, 9(b) and 16. Where else: the normal form $r^is^j$ of a dihedral group ([[grp.zoo.dn]]), the eight elements of [[grp.zoo.q8]], and the order of a group generated by two cyclic subgroups in [[grp.free.metacyclic-by-generators]].
- [[tech.separate-existence-completeness-distinctness]]. The statement "there is exactly one dicyclic group of order $4n$" is split into existence ([[grp.zoo.dicn-existence]], [[grp.zoo.dicn-matrix-model]]) and completeness ([[grp.zoo.dicn-uniqueness]]); distinctness from the neighbours $D_{2n}$ and $C_n \rtimes C_4$ is Exercise 15. Where else: [[grp.classification.order-8]] and [[grp.classification.order-12]].
- [[tech.build-a-semidirect-product]]. To get a group in which $b$ inverts a cyclic group of order $2n$, let $C_4$ act on $C_{2n}$ by inversion. Used in the existence proof. Where else: [[grp.products.semidirect-product]] and the group $C_7 \rtimes C_3$ of [[grp.zoo.c7-c3]].
- [[tech.work-in-a-quotient]]. Dividing by a central subgroup of order $2$ identifies $a^n$ with $b^2$ in the existence proof; dividing by the centre gives $D_n$ in part 4 of [[grp.zoo.dicn-element-orders]]; the example [[grp.zoo.eg-three-quotients-of-a-group-of-order-16]] and Exercise 15 compare three such quotients. Where else: the quotient of [[grp.zoo.d4]] by its centre, and [[grp.cosets.quotient-group]].
- [[tech.detect-in-a-concrete-model]]. The matrices $A$ and $B$ show that the normal form does not collapse, in the matrix proof and in Exercise 9(d). Where else: the matrix model of [[grp.zoo.q8]], and [[grp.free.von-dyck]].
- [[tech.define-on-generators-and-check-relations]]. In Exercise 9(d) a map from the presented group onto the matrix group is defined by checking the two relations on $A$ and $B$. Where else: [[grp.free.von-dyck]] and maps out of [[grp.zoo.dn]].
- [[tech.rule-out-a-complement-by-element-orders]]. A complement would need a second element of order $2$, and there is only one: the proof [[grp.zoo.dicn-small-and-odd-cases.proof-two-involutions-would-be-needed]] and the false statement [[grp.zoo.false-dicyclic-is-always-cn-by-c4]]. Where else: $Q_8$ over its centre in [[grp.zoo.q8]], and [[grp.products.complement]].
- [[tech.count-elements-by-order]]. The table of element orders in part 3 of [[grp.zoo.dicn-element-orders]], the counts for $Q_{2^k}$ in [[grp.zoo.generalised-quaternion-groups]], and Exercises 1, 3 and 15. Where else: [[grp.classification.order-8]] and [[grp.zoo.q8]].
- [[tech.recognise-a-product-from-inside]]. For odd $n$, $\langle a^2 \rangle$ is normal, meets $\langle b \rangle$ in $e$ and the product has $4n$ elements: [[grp.zoo.dicn-small-and-odd-cases.proof-split-off-the-odd-part]]; also Exercises 7, 10 and 11(b). Where else: [[grp.products.internal-semidirect-product]] and [[grp.products.crt]].
- [[tech.check-on-generators]]. The centre of $K$ and of $\mathrm{Dic}_n$ is found by testing commutation with $a$ and with $b$ only: the existence proof, part 4 of [[grp.zoo.dicn-element-orders]], Exercise 5. Where else: the centre of [[grp.zoo.dn]] and of [[grp.zoo.heisenberg-p]].
- [[tech.distinguish-by-an-invariant]]. The number of elements of order $2$ separates $\mathrm{Dic}_3$ from $D_6$ and $A_4$ ([[grp.zoo.dic3-data-sheet]]) and the three quotients of Exercise 15; the order of the centre settles Exercise 14. Where else: $Q_8$ against $D_4$ in [[grp.zoo.q8]], and [[grp.classification.order-12]].
- [[tech.pin-down-a-map-by-generator-images]]. Exercise 12 lists the possible images of $a$ and $b$ under an automorphism and shows each occurs. Where else: [[grp.homs.aut-of-cyclic]] and the automorphisms of [[grp.zoo.q8]].
- [[tech.compare-sizes-to-force-equality]]. Prove an inclusion and let the count finish: $\langle c \rangle\langle b \rangle = G$ in the odd case, $H_{d,i} = H$ in Exercise 16, $\langle x, y \rangle = G$ in Exercise 12. Where else: [[grp.cosets.product-formula]] and [[grp.actions.orbit-stabiliser]].
- [[tech.let-the-group-act]]. Exercise 13 turns "is $\mathrm{Dic}_3$ a subgroup of $S_m$?" into a question about orbits and stabilisers of a faithful action. Where else: [[grp.actions.orbit-stabiliser]] and [[grp.actions.coset-action]].
- [[tech.take-an-outside-element-and-find-its-relations]]. Pick an element outside the cyclic subgroup of index $2$ and see what its square and its conjugation action can be: this is why $b^2 \in \lbrace e, a^n \rbrace$ in [[grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral]], and it organises Exercises 6 and 16. Where else: [[grp.classification.order-8]] and [[grp.classification.order-2p]].
- [[tech.squeeze-by-coprime-divisibility]]. The order of $\langle a^2 \rangle \cap \langle b \rangle$ divides $n$ and $4$, so it is $1$ when $n$ is odd; the same in Exercises 10 and 11(b). Where else: [[grp.products.crt]] and [[grp.foundations.commuting-coprime-orders]].

## Connections

The dicyclic groups sit beside the dihedral groups. Both $D_{2n}$ and $\mathrm{Dic}_n$ have order $4n$, a cyclic subgroup of order $2n$ and an element $b$ outside it that inverts it; in $D_{2n}$ the element $b$ has order $2$, in $\mathrm{Dic}_n$ it squares to the element $a^n$ of order $2$. For $n \ge 2$ the two have the same class sizes and the same central quotient $D_n$ (for $n = 2$ this is $D_2$, the Klein four-group); for $n = 1$ the groups are $C_4$ and $V_4$, both abelian, with trivial central quotients. For every $n$ they are not isomorphic, because one has $2n + 1$ elements of order $2$ and the other has one ([[grp.zoo.dn]], [[grp.zoo.false-same-class-sizes-means-isomorphic]]).

The quaternion group is the case $n = 2$ ([[grp.zoo.q8]]), and the generalised quaternion groups are the cases where $n$ is a power of $2$. These are the non-cyclic $2$-groups with exactly one subgroup of order $2$; the theorem [[grp.pgroups.unique-subgroup-of-order-p]] says there are no others, and the lesson quotes it without using it.

The existence proof uses [[grp.products.semidirect-product]] and [[grp.cosets.quotient-group]]: the dicyclic group is a quotient of $C_{2n} \rtimes C_4$ by a central subgroup of order $2$. Without the relation $a^n = b^2$ the same generators give that semidirect product of order $8n$, which is the count of [[grp.free.metacyclic-by-generators]] for two cyclic groups ([[grp.zoo.false-dropping-a-relation-keeps-the-order]]). The odd case is recognised from inside by [[grp.products.internal-semidirect-product]].

$\mathrm{Dic}_3$ is one of the three non-abelian groups of order $12$, the one with an element of order $4$, and [[grp.classification.order-12]] uses this lesson's data sheet. In the other direction, the Frobenius group of order $20$ in the zoo is $C_5 \rtimes C_4$ with $C_4$ acting faithfully, and it is a different group from $\mathrm{Dic}_5 = C_5 \rtimes C_4$, where $C_4$ acts by inversion: the first has trivial centre and the second a centre of order $2$.

## Check record

### Round 1 (5 December 2026)

**Attack.** One attacker, given only the lesson file, read every unit, so every unit is marked `attacked`. By hand the attacker re-derived every proof and solution: the normal form, the product rule and the map of the uniqueness proof; the centre of $C_{2n} \rtimes C_4$ for $n = 1$ and $n \ge 2$ and the quotient by $\langle a^nb^2 \rangle$, including $n = 1$; the matrix model, including $n = 1$ and the variant with $B^{-1}$; element orders, centre and central quotient; the conjugacy classes; the splitting for odd $n$ and its converse; the non-splitting argument through the unique involution and the clause on generalised quaternion groups; the data sheet of $\mathrm{Dic}_3$; the power formula; the argument on abelian subgroups and the counts for $Q_{2^k}$; and Exercises 1 to 16 in full. By its own script the attacker recomputed, for $n = 1, \dots, 12$, the numbers of elements of each order, the $n + 3$ classes, $|Z| = 2$, the subgroup count $\tau(2n) + \sigma(n)$ and the number of normal subgroups; $|\mathrm{Aut}(\mathrm{Dic}_n)| = 2n\varphi(2n)$ for $n = 3, \dots, 8$, with $24$ for $n = 2$ and $2$ for $n = 1$; for $n = 1, \dots, 8$ the centre of $K$ and the three quotients of $K$ by $\langle a^nb^2 \rangle$, $\langle b^2 \rangle$ and $\langle a^n \rangle$ against $\mathrm{Dic}_n$, $D_{2n}$ and $C_n \rtimes C_4$ (which covers the table of order $16$ and Exercise 15); the matrices of Cases 1 and 2 and the matrix model for $n = 1, \dots, 6$; the power formula for all $12$ elements and $m = 1, \dots, 29$; the witness in $S_7$ of Exercise 13, with an exhaustive search of $S_6$ that finds no copy of $\mathrm{Dic}_3$; and Exercise 14 ($C_3 \times Q_8$). No false computation was found. Fourteen objections were raised: 1 error, 2 gap, 3 unclear, 8 nit. All are resolved; none is open.

1. **grp.zoo.false-unique-involution-means-cyclic-or-two-group**, `error`. *Where the argument fails* said that exactly one involution restricts only a Sylow $2$-subgroup and "the rest of the group is not restricted", which is an overclaim: the involution is always central (the solution of Exercise 11), and Exercise 11 shows $G = M \times C_2$ when the Sylow $2$-subgroup has order $2$. Also "so does $\mathrm{Dic}_n$ for every $n \ge 2$" counted the $2$-groups $\mathrm{Dic}_{2^r}$ as witnesses. *Fixed:* the witness family is now every $\mathrm{Dic}_n$ with $n \ge 2$ not a power of $2$, with a note that powers of $2$ are not witnesses. The paragraph now says that the condition does not force a $2$-group or a cyclic group, but does force the involution to be central (with the one-line reason) and a Sylow $2$-subgroup to be cyclic or generalised quaternion (with the reason, through [[grp.sylow.existence]], [[grp.actions.cauchy]] and [[grp.pgroups.unique-subgroup-of-order-p]]), names the Sylow $2$-subgroups of $\mathrm{Dic}_3$ and $\mathrm{Dic}_6$, and points to Exercise 11 for a further restriction. The script asserts that the involution is central for the listed $n$, that $4n$ is not a power of $2$ for them, and the two Sylow $2$-subgroups.
2. **grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral**, `gap`. The argument did not say that $b^2 \in \langle a \rangle$ (because $\langle a \rangle$ has index $2$), which is why $b$ inverts $b^2$; it used $n$ without defining it; and it did not say that the statement is true when $|a|$ is odd. *Fixed:* the paragraph now gets $b^2 \in \langle a \rangle$ from the index, derives $b^2 = b^{-2}$, writes $|a| = 2n$ for the even case ($b^2 = e$ or $a^n$, giving $D_{2n}$ or $\mathrm{Dic}_n$) and says that for $|a| = m$ odd only $b^2 = e$ is possible and the group is $D_m$. The script asserts both cases on every such pair in $\mathrm{Dic}_n$ and $D_{2n}$ for $n \le 8$ and in $D_m$ for odd $m \le 9$.
3. **grp.zoo.dicn-matrix-model.proof-check-the-relations-on-matrices** (the comparison of the two existence proofs), `unclear`. The sentence "what the matrix proof hides is why there is exactly one involution: in the matrix group it is $-I$, the only matrix of order $2$ in $SL_2(\mathbb{C})$" gave the reason it said was hidden, and the fact about $SL_2(\mathbb{C})$ was not proved. *Fixed:* the paragraph now says that what is hidden is the reason inside the group (every element outside $\langle a \rangle$ squares to $a^n$), that the matrix model has an outside reason instead, and proves it: $M^2 = I$ makes $M$ diagonalisable with eigenvalues $\pm 1$, whose product is $\det M = 1$, so $M = \pm I$. The script asserts that $-I$ is the only involution of the matrix group for $n = 1, \dots, 12$.
4. **grp.zoo.dicn-matrix-model.proof-check-the-relations-on-matrices**, `gap`. "The inverse of an element of finite order is one of its positive powers" did not say why the matrices of $S$ have finite order, which matters in $GL_2(\mathbb{C})$. *Fixed:* the proof cites [[grp.foundations.finite-subgroup-test]] and adds the argument: the positive powers of $x \in S$ lie in the finite set $S$, so two coincide, $x$ has finite order $t$, and $x^{-1}$ is a positive power of $x$. The test is added to `assumes` and to the proof's *Uses*.
5. **grp.zoo.dicn-small-and-odd-cases**, part 4, `unclear`. The statement was restricted to even $n$ though the proof shows it for every $n$, which invites the false inference that it fails for odd $n$. *Fixed:* part 4 now reads "for every $n$, $G$ has no two subgroups $N$ and $H$, both of even order, with $N \cap H = \lbrace e \rbrace$, whether or not $N$ is normal", followed by "in particular, if $n$ is even, $G$ is not $C_n \rtimes C_4$ …". The proof's heading and last sentence were adjusted to match. The script now asserts the statement for all pairs of subgroups and every $n \le 12$.
6. **grp.zoo.dic3**, **grp.zoo.dicn-small-and-odd-cases** (part 3) and **grp.zoo.dic3-power-formula.proof-induct-on-the-exponent**, `nit`. The definition of $\mathrm{Dic}_3$ sets $c = a^2$, but the converse of part 3 used $a = cb^2$, for which $a^2 = c^2 = c^{-1}$ when $n = 3$, so $c = a^{-2}$: the two dictionaries disagreed. *Fixed:* the converse now uses $a = c^{(n+1)/2}b^2$, for which $a^2 = c$ for every odd $n$, so both directions of part 3 use the same $c$; for $n = 3$ the pair is $(c^2b^2, b) = (c^{-1}b^2, b)$. The proof of the converse is rewritten for this $a$ (with $d = c^{(n+1)/2}$, $d^2 = c$, $|d| = n$), and the last paragraph of the power-formula proof now names the pair $(c^2b^2, b)$ and the dictionary $c = a^2$. The definition of $\mathrm{Dic}_3$ was already right and is unchanged. The script asserts $d^2 = c$, that $(db^2, b)$ is a standard pair with $(db^2)^2 = c$ in $C_n \rtimes C_4$ for odd $n \le 11$, and $a = c^2b^2 = c^{-1}b^2$ in $\mathrm{Dic}_3$.
7. **grp.zoo.false-dropping-a-relation-keeps-the-order**, `nit`. "For $n \ge 2$" was needless: for $n = 1$, $K = C_2 \times C_4$ is already a witness. *Fixed:* "for every $n \ge 1$", with the case $n = 1$ written out. As the unit now has a concrete witness, it is marked `script`; the script asserts $n = 1$ and $n = 2, \dots, 12$.
8. **grp.zoo.eg-quaternion-group-is-dicyclic**, `unclear`. The letter $i$ named the quaternion $a$ and, two lines later, the complex unit in $A$; and "in the other direction" suggested a derivation where the matrices only give a model. *Fixed:* the complex unit is now written $\sqrt{-1}$, with a note that it is not the quaternion $i$, and the sentence starts "Conversely, a concrete model:".
9. **Connections** (prose and the matching front-matter connection), `nit`. "The same class sizes and the same central quotient $D_n$" fails for $n = 1$, where both groups are abelian of order $4$ with trivial central quotient. *Fixed:* the claim is now made for $n \ge 2$ (with $D_2$ the Klein four-group, which covers $Q_8$ and $D_4$), and $n = 1$ is described separately; non-isomorphism is kept for every $n$. The script asserts the central quotients and the involution counts $2n + 1$ and $1$ for $n = 1, \dots, 12$.
10. **Front matter `assumes`**, `nit`. Units cited in proofs and solutions were missing, and the reason given for [[grp.foundations.subgroups-of-cyclic]] named the uniqueness proof, which derives what it needs from [[grp.foundations.order-of-element]]. *Fixed:* added [[grp.zoo.v4]] (existence proof), [[grp.zoo.s3]] (data sheet), [[grp.foundations.finite-subgroup-test]] (matrix proof, Exercise 4), [[grp.sylow.existence]] and [[grp.pgroups.order-p-squared]] (Exercise 11(b), and the Sylow step of objection 1), [[grp.zoo.c7-c3]] (Exercise 11), [[grp.actions.orbit-stabiliser]] and [[grp.actions.stabilisers-conjugate]] (Exercise 13), each with its reason; the reason for [[grp.foundations.subgroups-of-cyclic]] now names the proofs that use it (element orders, abelian subgroups, the data sheet, Exercise 16). The data-sheet proof's *Uses* now lists [[grp.zoo.s3]], [[grp.zoo.dn]] and [[grp.zoo.a4]]. *Answered:* [[grp.homs.aut-of-cyclic]] is not added. It appears only under **Where else** in Exercise 12 and in the techniques section, as a pointer to a similar count; the solution of Exercise 12 uses only that the elements of order $2n$ of $\langle a \rangle$ are its generators, which is in [[grp.foundations.order-of-element]] and [[grp.foundations.subgroups-of-cyclic]].
11. **x.grp.zoo.dicyclic-groups.04**, `nit`. "The evenness of $n$ is used exactly once" overlooked that $n/2$ must be an integer in steps 1 and 4. *Fixed:* "Beyond making $\tfrac n2$ an integer in steps 1 and 4, the evenness of $n$ is used once, in step 3, …".
12. **x.grp.zoo.dicyclic-groups.05**, **x.grp.zoo.dicyclic-groups.03** and the false statements, `nit`. These carry `script` but also make claims about every $n$ ("for every $n \ge 2$" in Exercise 5, the general counts of Exercise 3, the witness families and the remark on how the $a^ib$ are conjugated in $\mathrm{Dic}_n$ and $D_{2n}$), while the old record said every specific claim of a `script` unit was asserted. *Fixed and answered:* the marks are kept for the concrete claims, and the **Script** paragraph below now says, as in [[lesson.grp.zoo.klein-four-and-elementary-abelian]], that `script` covers concrete claims only and that a claim about every $n$ is only tested at the instances named.
13. **grp.zoo.dic3-data-sheet.proof-read-off-the-normal-form**, `nit`. "These are parts 2 of …". *Fixed:* "part 2 of".
14. **grp.zoo.dicn-existence.proof-quotient-of-a-semidirect-product**, *Idea*, `nit`. "Makes them equal and does nothing else" was vague. *Fixed:* "makes them equal, and keeps the orders $2n$ of $a$ and $4$ of $b$", which is what the proof then checks.

**Changed in round 1, for round 2.** grp.zoo.dicn-small-and-odd-cases; grp.zoo.dicn-existence.proof-quotient-of-a-semidirect-product; grp.zoo.dicn-matrix-model.proof-check-the-relations-on-matrices; grp.zoo.dicn-small-and-odd-cases.proof-split-off-the-odd-part; grp.zoo.dicn-small-and-odd-cases.proof-two-involutions-would-be-needed; grp.zoo.dic3-data-sheet.proof-read-off-the-normal-form; grp.zoo.dic3-power-formula.proof-induct-on-the-exponent; grp.zoo.eg-quaternion-group-is-dicyclic; grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral; grp.zoo.false-dropping-a-relation-keeps-the-order; grp.zoo.false-unique-involution-means-cyclic-or-two-group; x.grp.zoo.dicyclic-groups.04; the Connections section; the front matter (`assumes`, the connection to [[grp.zoo.dn]]).

**Script.** `checks/dicyclic.py` builds the dicyclic group from the product rule of [[grp.zoo.dicn-uniqueness]], the matrix group of [[grp.zoo.dicn-matrix-model]] with exact arithmetic on powers of $\zeta$ (compared with floating-point products), the semidirect products $C_m \rtimes C_4$, the dihedral groups, $Q_8$ from its multiplication table, $A_4$ and permutations of up to seven points (composed right to left, as in the lesson). It prints one line per unit checked.

What `script` covers here: concrete claims only (numbers, lists, witnesses, finite tables). A claim about every $n$, and every proof, is never covered by the mark; the script only tests it at instances. The units marked `script` are the pair, [[grp.zoo.dic3]] and its data sheet with its proof (orders, classes, centre and central quotient, derived subgroup, all eight subgroups and the five normal ones), the power formula (for every $c^ib^j$ and every exponent $m$ from $1$ to $24$, and the dictionary $a = c^2b^2$), the two examples, the five false statements (their witnesses), and Exercises 1, 2, 3, 5, 8, 13 and 14 (their concrete answers; in Exercise 13 the script also searches $S_6$ and finds no pair $x, y$ with $|x| = 6$, $|y| = 4$, $x^3 = y^2$ and $yxy^{-1} = x^{-1}$). Their general parts are tested only at the instances below.

The instances: the general statements [[grp.zoo.dicn]], [[grp.zoo.dicn-uniqueness]], [[grp.zoo.dicn-existence]], [[grp.zoo.dicn-matrix-model]] (including that $-I$ is its only involution), [[grp.zoo.dicn-element-orders]], [[grp.zoo.dicn-classes]], [[grp.zoo.dicn-small-and-odd-cases]] (including part 4 for all pairs of subgroups and the converse of part 3 with $a^2 = c$), [[grp.zoo.generalised-quaternion-groups]], the general parts of the false statements, the Connections claims, and Exercises 4, 5, 7, 10, 15 and 16 are asserted for $n = 1, \dots, 12$; Exercise 12 for $n \le 10$; the generalised quaternion counts for orders $8$ to $64$; the claim $b^2 \in \lbrace e, a^n \rbrace$ of [[grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral]] on every pair in $\mathrm{Dic}_n$ and $D_{2n}$ for $n \le 8$ and in $D_m$ for odd $m \le 9$. Exercise 11(b) is checked only on the three non-abelian groups of order $18$; Exercise 6 only through the instances of $b^2 = a^n$; Exercise 9 on all pairs in six small groups. The general theorems and Exercises 4, 6, 7, 9, 10, 11, 12, 15 and 16 are therefore not marked `script`.
