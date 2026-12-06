---
id: lesson.grp.linear.unitriangular-and-heisenberg
title: Unitriangular matrices and the Heisenberg group
cluster: grp.linear
state: draft
assumes:
  - id: grp.linear.triangular-and-diagonal-groups
    reason: U_n(F), B_n(F), T_n(F) and the standard flag V_1 < ... < V_(n-1) are defined there, with the flag description that A is unitriangular exactly when (A - I)V_j lies in V_(j-1) for every j; the lemma on levels refines that description and Proof B of the theorem on U_n(F) starts from it.
  - id: grp.linear.unitriangular-normal-in-triangular
    reason: The proof that B_n(F) is solvable uses that B_n(F)/U_n(F) is isomorphic to (F^*)^n, which is abelian; Exercise 3 uses that U_n(F) is the kernel of the map to the diagonal entries.
  - id: grp.linear.elementary-matrix-relations
    reason: Both proofs of the theorem on U_n(F) and the solution of Exercise 9 use the relation [E_ij(a), E_jk(b)] = E_ik(ab) for distinct i, j, k, which is proved in the lesson on transvections; it is a short multiplication and is restated where it is used. The proof that B_n(F) is solvable uses it only through statement 1 of the theorem on U_n(F).
  - id: grp.linear.order-of-gl
    reason: Proof B of the theorem on p-subgroups uses that the largest power of p dividing |GL_n(F_q)| is q^(n(n-1)/2), through Exercise 16 of the lesson on the order of GL_n.
  - id: x.grp.linear.order-of-gl.16
    reason: Proof B of the theorem on p-subgroups uses that U_n(F_q) is a Sylow p-subgroup of GL_n(F_q), which that exercise proves.
  - id: grp.sylow.sylow-of-gl
    reason: A pointer only. Proof B of the theorem on p-subgroups and Connections name it as the case q = p of the exercise just listed, and the section on techniques names it as another place where a flag is stabilised; no argument uses it beyond that exercise.
  - id: x.grp.linear.gl-and-sl.16
    reason: A pointer only, off the default route. Exercise 3(a) mentions, after its witness, that the normaliser of U_n(F_q) is exactly B_n(F_q), which that exercise proves; the verdict of 3(a) does not depend on it. Exercise 14 names it under "Where else".
  - id: x.grp.linear.gl-and-sl.15
    reason: That exercise finds the largest order of an element of U_n(F_p); the theorem on unipotent matrices here extends it to every unipotent matrix over every field of characteristic p, and its table is cited, not repeated.
  - id: grp.sylow.containment
    reason: Proof B of the theorem on p-subgroups puts a p-subgroup of GL_n(F_q) inside some Sylow p-subgroup.
  - id: grp.sylow.conjugacy
    reason: Proof B of the theorem on p-subgroups uses that every Sylow p-subgroup of GL_n(F_q) is conjugate to U_n(F_q).
  - id: grp.actions.fixed-point-congruence
    reason: Proof A of the theorem on p-subgroups applies the congruence |Fix| = |X| (mod p) to a p-group acting on a finite F_p-vector space. Off the default route, Conjecture 3 of Exercise 12 applies it to U_n(F_p) acting by conjugation on the solutions of g^p = I.
  - id: grp.permutations.cayley
    reason: Part 3 of the theorem on p-subgroups embeds a finite p-group of order m in S_m, and then in GL_m(F_p) by permutation matrices.
  - id: grp.homs.first-isomorphism
    reason: The Heisenberg group modulo its centre is identified with R^2, the levels U_(n,k)/U_(n,k+1) with F^(n-k), and in Proof A of the theorem on p-subgroups the image of a p-group in GL_(n-1)(F) is a p-group, each through the first isomorphism theorem. Off the default route, Exercise 11(c) and (d) use it to find the order of Aut(H(F_p)) from the kernel and the image of its map to GL_2(F_p).
  - id: grp.foundations.order-of-element
    reason: The theorems on orders use that g^m = e exactly when the order of g divides m.
  - id: grp.solvable.commutator
    reason: Commutators [x, y] = x y x^(-1) y^(-1) and the subgroups [H, K] are used throughout; the definition is restated in the opening paragraph, since grp.solvable is not among this cluster's dependencies.
  - id: grp.solvable.derived-subgroup
    reason: The derived subgroups of U_n(F), B_n(F) and H(R) are computed; the definition is restated in the opening paragraph.
  - id: grp.solvable.derived-series
    reason: The theorem that B_n(F) is solvable computes the derived series of U_n(F) and its derived length; the definition is restated in the opening paragraph.
  - id: grp.solvable.solvable-group
    reason: The theorem that B_n(F) is solvable; the definition (some term of the derived series is trivial) is restated in the opening paragraph.
  - id: grp.nilpotent.lower-central-series
    reason: The theorem on U_n(F) computes the lower central series; the definition is restated in the opening paragraph, since grp.nilpotent is not among this cluster's dependencies.
  - id: grp.nilpotent.upper-central-series
    reason: The theorem on U_n(F) computes the upper central series using the element criterion (x lies in Z_(k+1) exactly when [x, g] lies in Z_k for every g), restated in the opening paragraph.
  - id: grp.nilpotent.nilpotent-group
    reason: The class of U_n(F) and of H(Z) is found; the definition of class (the least c with gamma_(c+1) = 1, equivalently Z_c = G) is restated in the opening paragraph.
  - id: grp.nilpotent.three-subgroups-lemma
    reason: Proof B of the theorem on U_n(F) applies it inside the group U_(n+1)(F); the statement is restated in that proof.
  - id: grp.free.presentation
    reason: The theorem on H(Z) gives a presentation, and the identifications of H(F_2) with D_4 and of a subgroup of U_4(F_2) with Q_8 use presentations of D_4 and Q_8; the definition is restated in the opening paragraph.
  - id: grp.free.von-dyck
    reason: The same three places define a homomorphism out of a presented group by checking the relations on the images of the generators.
  - id: grp.zoo.d4
    reason: The presentation of D_4 as <r, s | r^4 = s^2 = e, s r s^(-1) = r^(-1)> identifies H(F_2).
  - id: grp.zoo.q8
    reason: Exercise 7 uses Q_8 and its presentation <i, j | i^4 = e, i^2 = j^2, j i j^(-1) = i^(-1)>, and the false statement that H(F_2) is Q_8, Witness 2 of the false statement on nilpotent linear groups, and the paragraph after the theorem on p-subgroups use Q_8 and that it has exactly one element of order 2; the false statement on groups of order p^3 names it as the witness for p = 2.
  - id: grp.pgroups.order-p-cubed
    reason: The false statement on groups of order p^3 and Exercise 15 refer to the list of non-abelian groups of order p^3; no proof on the default route uses it.
  - id: grp.homs.inner-automorphisms
    reason: Exercise 11 uses Inn(G), isomorphic to G/Z(G), to find the kernel of the map from Aut(H(F_p)) to GL_2(F_p).
  - id: grp.cosets.lagrange
    reason: Part 4 of the proof of the lemma on levels (|U_(n,k)| = q^(n-k) |U_(n,k+1)|, from the order of the quotient U_(n,k)/U_(n,k+1)), Proof A of the theorem on powers (part 4, a subgroup of H(F_2) of order greater than 4 has order 8) and Proof A of the theorem on p-subgroups (part 2, the image of P in GL_(n-1)(F) has order dividing |P|) use it on the default route, and so does the example of U_3(F_3) (a subgroup of order 9 meets the centre, of order 3, in 1 or 3 elements). Off the route, Exercise 3(b) bounds the orders of elements of U_n(F_q) by the order of the group, Exercise 7 finds the order of a subgroup of order at most 8 containing one of order 4, Exercise 11(c) and (d) find the order of Aut(H) as the order of the kernel times the order of the image, and Exercise 15(b) uses that a subgroup of a group of order p is trivial or everything.
  - id: grp.cosets.product-formula
    reason: Exercise 15(b) only, which is not on the default route; it uses |SZ| = |S||Z|/|S ∩ Z|. The example of U_3(F_3) proves the same containment of the centre by a different argument and does not use it.
techniques: [tech.expand-one-plus-nilpotent-binomially, tech.compute-with-central-commutators, tech.stabilise-a-flag, tech.rotate-with-three-subgroups-lemma, tech.reduce-to-the-identity-by-generators, tech.check-on-generators, tech.count-fixed-points-mod-p, tech.do-linear-algebra-over-fp, tech.rewrite-to-a-normal-form, tech.detect-in-a-concrete-model, tech.define-on-generators-and-check-relations, tech.realise-inside-a-concrete-group, tech.distinguish-by-an-invariant, tech.lift-from-a-quotient, tech.act-by-conjugation-on-elements, tech.translate-into-commutator-language, tech.transport-structure-along-an-isomorphism, tech.tabulate-and-guess]
connections:
  - from: grp.linear.unitriangular-group
    rel: specialises
    to: grp.nilpotent.nilpotent-group
    reason: U_n(F) is nilpotent of class n - 1, and both its central series are the chain of levels U_(n,k), the matrices whose first k - 1 superdiagonals vanish.
  - from: grp.linear.unitriangular-group
    rel: uses
    to: grp.nilpotent.three-subgroups-lemma
    reason: Proof B treats U_n(F) as the group acting as the identity on the factors of the standard flag and bounds [U_(n,i), U_(n,j)] by the three subgroups lemma applied in U_(n+1)(F) to two levels and a group of translations.
  - from: grp.linear.p-subgroups-fix-a-vector
    rel: uses
    to: grp.actions.fixed-point-congruence
    reason: Proof A lets the p-group act on the finite F_p-span of an orbit, a set of p-power size with the fixed point 0, so there are at least p fixed points.
  - from: grp.linear.p-subgroups-fix-a-vector
    rel: uses
    to: grp.sylow.containment
    reason: Proof B, over F_q only, puts a p-subgroup inside a Sylow p-subgroup, which is conjugate to U_n(F_q), and U_n(F_q) fixes e_1.
  - from: grp.linear.p-subgroups-fix-a-vector
    rel: uses
    to: grp.permutations.cayley
    reason: Part 3 embeds a group of order p^k in S_(p^k) and then, by permutation matrices, in GL_(p^k)(F_p), where part 2 conjugates it into the unitriangular matrices.
  - from: grp.linear.heisenberg-over-prime-fields
    rel: illuminates
    to: grp.zoo.heisenberg-p
    reason: The power formula (a, b, c)^k = (ka, kb, kc + C(k,2) ab) gives the exponent p for odd p and an element of order 4 for p = 2.
  - from: grp.linear.heisenberg-over-prime-fields
    rel: illuminates
    to: grp.pgroups.order-p-cubed
    reason: H(F_p) is the non-abelian group of order p^3 and exponent p for odd p, and D_4 for p = 2.
  - from: grp.linear.triangular-group-solvable
    rel: specialises
    to: grp.solvable.solvable-group
    reason: B_n(F) has the normal series 1 < U_n(F) < B_n(F) with U_n(F) nilpotent and B_n(F)/U_n(F) abelian, and the derived series of U_n(F) is U_(n,1), U_(n,2), U_(n,4), ...
  - from: grp.linear.orders-of-unipotent-matrices
    rel: generalises
    to: x.grp.linear.gl-and-sl.15
    reason: That exercise finds the orders of elements of U_n(F_p); the theorem gives g^(p^k) = I + N^(p^k) for every unipotent matrix over every field of characteristic p, and infinite order in characteristic 0.
  - from: grp.linear.heisenberg-over-the-integers
    rel: uses
    to: grp.free.von-dyck
    reason: The presentation <x, y | [x, [x, y]], [y, [x, y]]> maps onto H(Z) because the relations hold there, and the normal form x^a y^b z^c shows the map is injective.
checks:
  scripts: [checks/unitriangular_and_heisenberg.py]
  attack: {date: 2026-12-05, objections: 31, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 19 changed units, the opening, one section and the front matter"}
---

# Unitriangular matrices and the Heisenberg group

Throughout, $F$ is a field and $p$ a prime; $\mathbb{F}_q$ is the field with $q$ elements, $q$ a power of $p$. Vectors are columns and a matrix acts on them on the left. $e_1, \dots, e_n$ is the standard basis of $F^n$, $e_{ij}$ is the matrix with $1$ in row $i$ and column $j$ and $0$ elsewhere, and $E_{ij}(c) = I + c\, e_{ij}$ for $i \ne j$. $U_n(F)$, $B_n(F)$ and $T_n(F)$ are the upper unitriangular, the invertible upper triangular and the invertible diagonal matrices ([[grp.linear.triangular-and-diagonal-groups]]), and $V_j = \langle e_1, \dots, e_j \rangle$, with $V_j = 0$ for $j \le 0$. A matrix $A$ lies in $U_n(F)$ exactly when $(A - I)V_j \subseteq V_{j-1}$ for every $j$. Linear algebra over a field is taken as known (bases, dimension, quotient spaces, the binomial theorem for commuting matrices, the Cayley–Hamilton theorem); a step that uses one of its facts says which.

Several notions from clusters outside this one's dependencies are used. They are restated here.

- The *commutator* of $x$ and $y$ is $[x, y] = x y x^{-1} y^{-1}$, so $xy = [x, y]\, yx$ and $[x, y]^{-1} = [y, x]$ ([[grp.solvable.commutator]]). For subgroups $H, K$, $[H, K]$ is the subgroup generated by all $[h, k]$ with $h \in H$, $k \in K$; then $[H, K] = [K, H]$, and $[H_1, K] \le [H_2, K]$ when $H_1 \le H_2$.
- The *derived subgroup* is $G' = [G, G]$ ([[grp.solvable.derived-subgroup]]). The *derived series* is $G^{(0)} = G$, $G^{(d+1)} = (G^{(d)})'$; $G$ is *solvable* if $G^{(d)} = \lbrace e \rbrace$ for some $d$, and the least such $d$ is its *derived length* ([[grp.solvable.derived-series]], [[grp.solvable.solvable-group]]).
- The *lower central series* is $\gamma_1(G) = G$, $\gamma_{k+1}(G) = [\gamma_k(G), G]$ ([[grp.nilpotent.lower-central-series]]). The *upper central series* is $Z_0(G) = \lbrace e \rbrace$, with $Z_{k+1}(G)/Z_k(G) = Z(G/Z_k(G))$; equivalently, $x \in Z_{k+1}(G)$ exactly when $[x, g] \in Z_k(G)$ for every $g \in G$, and $Z_1(G) = Z(G)$ ([[grp.nilpotent.upper-central-series]]). $G$ is *nilpotent of class $c$* if $c$ is the least integer with $\gamma_{c+1}(G) = \lbrace e \rbrace$; this is also the least $c$ with $Z_c(G) = G$ ([[grp.nilpotent.nilpotent-group]]).
- The *exponent* of a group, finite or not, is the least $m \ge 1$ with $g^m = e$ for every $g$, when such an $m$ exists; it exists exactly when the orders of the elements are finite and bounded, and then every order divides it ([[grp.foundations.order-of-element]]).
- A *presentation* $\langle X \mid R \rangle$ is the free group on $X$ modulo the normal subgroup generated by the words in $R$ ([[grp.free.presentation]]). By von Dyck's theorem ([[grp.free.von-dyck]]), a map from $X$ to a group $G$ under which every word of $R$ becomes $e$ extends to a unique homomorphism $\langle X \mid R \rangle \to G$, onto exactly when the images generate $G$. We use $D_4 = \langle r, s \mid r^4 = s^2 = e,\ s r s^{-1} = r^{-1} \rangle$ of order $8$ ([[grp.zoo.d4]]) and $Q_8 = \langle i, j \mid i^4 = e,\ i^2 = j^2,\ j i j^{-1} = i^{-1} \rangle$ of order $8$, which has exactly one element of order $2$ ([[grp.zoo.q8]]).

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-heisenberg-over-f2-and-f3 check=attacked,script -->
**Two groups of $3 \times 3$ unitriangular matrices.**

Every element of $U_3(F)$ is $g = I + A$ with

$$A = \begin{pmatrix} 0 & a & c \\ 0 & 0 & b \\ 0 & 0 & 0 \end{pmatrix}, \qquad A^2 = \begin{pmatrix} 0 & 0 & ab \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad A^3 = 0 .$$

Since $I$ and $A$ commute, the binomial theorem gives $g^k = I + kA + \binom{k}{2} A^2$ for every $k \ge 0$.

*Case 1: $U_3(\mathbb{F}_2)$.* There are $2^3 = 8$ elements, one for each choice of $a, b, c$. Here $g^2 = I + 2A + A^2 = I + A^2$, so $g^2 = I$ exactly when $ab = 0$. That happens for $(a, b) = (0, 0), (1, 0), (0, 1)$ and both values of $c$: six elements, the identity and five elements of order $2$. The two elements with $a = b = 1$ have $g^2 = I + e_{13} \ne I$ and $g^4 = (I + e_{13})^2 = I + 2e_{13} = I$, so they have order $4$. The group is not abelian:

$$E_{12}(1)\, E_{23}(1) = \begin{pmatrix} 1 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}, \qquad E_{23}(1)\, E_{12}(1) = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}.$$

*Case 2: $U_3(\mathbb{F}_3)$.* There are $3^3 = 27$ elements. Here $g^3 = I + 3A + 3A^2 = I$ for every $g$, since $3 = 0$ in $\mathbb{F}_3$ and $\binom{3}{2} = 3$. So every element other than $I$ has order $3$. The same two products show that this group is not abelian either.

**Prompt.** Both groups have order $p^3$ and neither is abelian. In each, which matrices commute with everything, and where do the commutators $[g, h]$ lie? Why does an element of order $4$ appear for $p = 2$ while for $p = 3$ the cube of every element is $I$? Predict the orders of the elements of $U_3(\mathbb{F}_5)$ and of $U_4(\mathbb{F}_3)$.

<details>
<summary>What the two cases share</summary>

In both, multiplying out shows that $g h$ and $h g$ differ only in the corner entry, so $gh - hg = d\, e_{13}$ for some $d$, and every commutator has the form

$$[g, h] = gh(hg)^{-1} = I + (gh - hg)(hg)^{-1} = I + d\, e_{13} (hg)^{-1} = I + d\, e_{13} ,$$

the last step because $e_{13} M$ is row $3$ of $M$ placed in row $1$, and row $3$ of a unitriangular $3 \times 3$ matrix $M$ is $(0, 0, 1)$. And the matrices $I + d\, e_{13}$ are exactly those that commute with every element. So in both groups the commutators lie in the centre, the centre has order $p$, and the quotient by the centre is the group of pairs $(a, b)$ under addition. This is the *Heisenberg group* $H(\mathbb{F}_p)$, studied below.

The difference is in one binomial coefficient. The $p$-th power is $I + pA + \binom{p}{2} A^2$. The term $pA$ vanishes for every $p$, but $\binom{p}{2} = p(p-1)/2$ is divisible by $p$ only when $(p-1)/2$ is a whole number, that is when $p$ is odd. For $p = 2$ the coefficient is $1$, and the elements with $A^2 \ne 0$ survive the squaring. So for $U_3(\mathbb{F}_5)$ the prediction is order $5$ for every element other than $I$. For $U_4(\mathbb{F}_3)$ the expansion has a term $\binom{3}{3} A^3 = A^3$, and $A^3$ need not vanish for $4 \times 4$ matrices, so elements of order $9$ appear ([[grp.linear.orders-of-unipotent-matrices]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.linear.superdiagonal-filtration check=attacked -->
**Definition and lemma (the levels of $U_n(F)$).** Let $n \ge 1$. For an integer $k \ge 0$ let $\mathcal{N}_k$ be the set of $n \times n$ matrices $A = (a_{ij})$ over $F$ with $a_{ij} = 0$ whenever $j - i < k$. So $\mathcal{N}_0$ is the set of upper triangular matrices, $\mathcal{N}_1$ the strictly upper triangular ones, and $\mathcal{N}_k = 0$ for $k \ge n$. The entries $a_{i, i+d}$ form the *$d$-th superdiagonal*. For $k \ge 1$ put

$$U_{n,k}(F) = \lbrace I + A : A \in \mathcal{N}_k \rbrace ,$$

the unitriangular matrices whose first $k - 1$ superdiagonals are zero. So $U_{n,1}(F) = U_n(F)$, and $U_{n,k}(F) = \lbrace I \rbrace$ for $k \ge n$. We write $U_{n,k}$ when the field is fixed. (The notation $U^{(k)}$ is avoided, since $G^{(k)}$ is a term of the derived series.)

1. *Levels multiply.* $\mathcal{N}_a \mathcal{N}_b \subseteq \mathcal{N}_{a+b}$ for all $a, b \ge 0$, and each $\mathcal{N}_k$ is closed under addition.
2. *Normal subgroups.* Each $U_{n,k}$ is a normal subgroup of $B_n(F)$, and $U_{n,k} \supseteq U_{n,k+1}$.
3. *Generators.* $U_{n,k}$ is generated by the elementary matrices $E_{ij}(c)$ with $j - i \ge k$ and $c \in F$.
4. *Factors.* For $1 \le k \le n - 1$, sending $I + A \in U_{n,k}$ to its $k$-th superdiagonal $(a_{1, 1+k}, \dots, a_{n-k, n})$ is a surjective homomorphism from $U_{n,k}$ onto $(F^{n-k}, +)$ with kernel $U_{n,k+1}$. Hence $|U_{n,k}(\mathbb{F}_q)| = q^{(n-k)(n-k+1)/2}$.

<!-- unit: kind=theorem id=grp.linear.unitriangular-group check=attacked -->
**Theorem ($U_n(F)$ is nilpotent of class $n - 1$).** Let $n \ge 1$ and $U = U_n(F)$, and read $U_{n,k}$ as $\lbrace I \rbrace$ for $k \ge n$.

1. $[U_{n,i}, U_{n,j}] = U_{n,i+j}$ for all $i, j \ge 1$.
2. The lower central series of $U$ is $\gamma_k(U) = U_{n,k}$ for every $k \ge 1$.
3. The upper central series of $U$ is $Z_k(U) = U_{n,n-k}$ for $0 \le k \le n - 1$.
4. So $U$ is nilpotent of class exactly $n - 1$, its two central series are the same chain, and its derived subgroup is $U' = U_{n,2}$. For $n \ge 2$ its centre is
$$Z(U_n(F)) = U_{n,n-1} = \lbrace I + a\, e_{1n} : a \in F \rbrace .$$

Nothing is assumed about $F$: the statement holds over $\mathbb{F}_2$, over $\mathbb{Q}$ and over every other field.

<!-- unit: kind=definition id=grp.linear.heisenberg-group check=attacked -->
**Definition and proposition (the Heisenberg group).** Let $R$ be a commutative ring with $1$; the cases used are a field $F$, the integers $\mathbb{Z}$, and $\mathbb{Z}/m$. The *Heisenberg group* $H(R)$ is $U_3(R)$, the set of $3 \times 3$ upper unitriangular matrices with entries in $R$, under matrix multiplication. Write $(a, b, c)$ for the matrix with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$. Then:

1. $H(R)$ is a group, with
$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b'), \qquad (a, b, c)^{-1} = (-a,\ -b,\ -c + ab),$$
and identity $(0, 0, 0)$.
2. $[(a, b, c), (a', b', c')] = (0,\ 0,\ ab' - a'b)$. The third entry is the determinant of the $2 \times 2$ matrix with columns $(a, b)$ and $(a', b')$.
3. $Z(H(R)) = H(R)' = \lbrace (0, 0, c) : c \in R \rbrace$, and $(a, b, c) \mapsto (a, b)$ is a surjective homomorphism onto $(R^2, +)$ with kernel $Z(H(R))$. So $H(R)/Z(H(R)) \cong R^2$.

For a field $F$, $H(F) = U_3(F)$: the equalities $Z(H(F)) = H(F)' = \lbrace (0, 0, c) \rbrace$ of part 3 are the case $n = 3$ of [[grp.linear.unitriangular-group]], and $H(F)/Z(H(F)) \cong F^2$ is part 4 of [[grp.linear.superdiagonal-filtration]] with $n = 3$ and $k = 1$.

<!-- unit: kind=theorem id=grp.linear.heisenberg-over-prime-fields check=attacked -->
**Theorem (powers in the Heisenberg group; $H(\mathbb{F}_p)$).** Let $R$ be a commutative ring.

1. *The power formula.* For every integer $k \ge 0$,
$$(a, b, c)^k = \Bigl(ka,\ kb,\ kc + \binom{k}{2} ab\Bigr), \qquad \binom{k}{2} = \frac{k(k-1)}{2} .$$

Now let $p$ be a prime.

2. $H(\mathbb{F}_p)$ has order $p^3$, its centre has order $p$, and it is not abelian.
3. If $p$ is odd, every element of $H(\mathbb{F}_p)$ other than the identity has order $p$: the group has exponent $p$.
4. $H(\mathbb{F}_2)$ has five elements of order $2$ and two of order $4$, and $H(\mathbb{F}_2) \cong D_4$.

The coefficient is written $\binom{k}{2}$, an integer, and not $k(k-1)/2$ computed in $R$: in $\mathbb{F}_2$ or $\mathbb{Z}/4$ one cannot divide by $2$.

<!-- unit: kind=definition id=grp.linear.unipotent-matrix check=attacked -->
**Definition and proposition (unipotent matrices).** A matrix $g \in GL_n(F)$ is *unipotent* if $g - I$ is nilpotent, that is $(g - I)^m = 0$ for some $m \ge 1$.

1. If $g$ is unipotent then $(g - I)^n = 0$.
2. Every element of $U_n(F)$ is unipotent, and every conjugate of a unipotent matrix is unipotent.
3. A matrix whose characteristic polynomial is $(t - 1)^n$ is unipotent, by the Cayley–Hamilton theorem; conversely a unipotent matrix has characteristic polynomial $(t - 1)^n$. So over a field containing all the eigenvalues, the unipotent matrices are those all of whose eigenvalues are $1$.

*Reasons.* (1) Let $N = g - I$ and $K_j = \ker N^j$, so $0 = K_0 \subseteq K_1 \subseteq \cdots$. If $K_j = K_{j+1}$ then $K_{j+1} = K_{j+2}$: if $N^{j+2} v = 0$ then $Nv \in K_{j+1} = K_j$, so $N^{j+1} v = 0$. So the chain grows strictly until it stops, and it stops only at $F^n$, because $N^m = 0$. A strictly growing chain of subspaces of $F^n$ starting at $0$ gains at least one dimension at each step, so $K_n = F^n$, that is $N^n = 0$. (2) For $g \in U_n(F)$, $g - I \in \mathcal{N}_1$, and $(g - I)^n \in \mathcal{N}_n = 0$ by part 1 of [[grp.linear.superdiagonal-filtration]]. If $N^m = 0$ then $(hNh^{-1})^m = hN^mh^{-1} = 0$, and $hgh^{-1} - I = h(g - I)h^{-1}$. (3) If the characteristic polynomial of $g$ is $(t-1)^n$, Cayley–Hamilton gives $(g - I)^n = 0$. Conversely, if $N = g - I$ is nilpotent and $\lambda$ is an eigenvalue of $N$ in an extension field, with $Nv = \lambda v$ and $v \ne 0$, then $0 = N^n v = \lambda^n v$, so $\lambda = 0$; so $N$ has characteristic polynomial $t^n$ and $g = I + N$ has characteristic polynomial $(t - 1)^n$.

<!-- unit: kind=theorem id=grp.linear.orders-of-unipotent-matrices check=attacked -->
**Theorem (orders of unipotent matrices).** Let $g \in GL_n(F)$ be unipotent and $N = g - I$.

1. If $F$ has characteristic $p$, then $g^{p^k} = I + N^{p^k}$ for every $k \ge 0$. The order of $g$ is $p^m$ for the least $m \ge 0$ with $N^{p^m} = 0$, and it divides $p^e$, where $p^e$ is the least power of $p$ with $p^e \ge n$.
2. If $F$ has characteristic $p$, the *Jordan block* $J_n = I + (e_{12} + e_{23} + \cdots + e_{n-1,n})$ has order exactly $p^e$. So $U_n(F)$ has exponent $p^e$, and for $n \ge 2$ it has exponent $p$ exactly when $n \le p$.
3. If $F$ has characteristic $0$ and $g \ne I$, then $g$ has infinite order.

For $F = \mathbb{F}_p$ and $g \in U_n(\mathbb{F}_p)$, parts 1 and 2 are the content of [[x.grp.linear.gl-and-sl.15]]; here $F$ is any field of characteristic $p$, finite or not, and $g$ any unipotent matrix, triangular or not.

<!-- unit: kind=theorem id=grp.linear.p-subgroups-fix-a-vector check=attacked -->
**Theorem (finite $p$-subgroups of $GL_n$ in characteristic $p$).** Let $F$ have characteristic $p$, let $n \ge 1$, and let $P$ be a finite subgroup of $GL_n(F)$ whose order is a power of $p$.

1. Some non-zero $v \in F^n$ has $gv = v$ for every $g \in P$.
2. There is $h \in GL_n(F)$ with $h^{-1} P h \le U_n(F)$. Equivalently, there is a chain of subspaces $0 = W_0 < W_1 < \cdots < W_n = F^n$ with $\dim W_j = j$ such that $(g - I) W_j \subseteq W_{j-1}$ for every $g \in P$ and every $j$.
3. Every finite group of order $p^k$ is isomorphic to a subgroup of $U_{p^k}(\mathbb{F}_p)$.

The hypothesis is that $|P|$ is a power of the characteristic of $F$, and it cannot be weakened in any of three ways. A prime power of the wrong prime is not enough: in characteristic $2$ the cyclic group of order $3$ of Witness 1 of [[grp.linear.false-nilpotent-linear-groups-are-triangularisable]] fixes no non-zero vector. A prime power in characteristic $0$ is not enough: over $\mathbb{C}$ the copy of $Q_8$, of order $8$, in Witness 2 of the same false statement fixes no non-zero vector. And an order divisible by the characteristic is not enough: $GL_2(\mathbb{F}_2)$, of order $6$, contains that cyclic group of order $3$, which moves each of the three non-zero vectors of $\mathbb{F}_2^2$, so $GL_2(\mathbb{F}_2)$ fixes none of them.

<!-- unit: kind=theorem id=grp.linear.triangular-group-solvable check=attacked -->
**Theorem ($B_n(F)$ is solvable).** Let $n \ge 1$.

1. $U_n(F)^{(d)} = U_{n, 2^d}$ for every $d \ge 0$. So $U_n(F)$ is solvable, and its derived length is the least $d \ge 0$ with $2^d \ge n$.
2. $B_n(F)' \le U_n(F)$. So $B_n(F)$ is solvable, and its derived length is at most one more than that of $U_n(F)$.
3. If $F$ has more than two elements, then $B_n(F)' = U_n(F)$, and the derived length of $B_n(F)$ is exactly $1 + d$ for the least $d \ge 0$ with $2^d \ge n$.

Over $\mathbb{F}_2$ part 3 fails for every $n$. For $n \ge 2$, $B_n(\mathbb{F}_2)' \ne U_n(\mathbb{F}_2)$ ([[grp.linear.false-derived-subgroup-of-triangular-always-unitriangular]]). For $n = 1$ only the clause on the derived length fails: $B_1(\mathbb{F}_2) = \lbrace I \rbrace$ has derived length $0$, not $1 + 0$.

<!-- unit: kind=theorem id=grp.linear.heisenberg-over-the-integers check=attacked -->
**Theorem (the Heisenberg group over the integers).** In $H(\mathbb{Z})$ let $x = (1, 0, 0)$, $y = (0, 1, 0)$ and $z = (0, 0, 1)$, so that $z = [x, y]$.

1. Every element of $H(\mathbb{Z})$ can be written as $x^a y^b z^c$ with $a, b, c \in \mathbb{Z}$ in exactly one way; precisely, $x^a y^b z^c = (a,\ b,\ c + ab)$.
2. $H(\mathbb{Z})$ has the presentation $\langle x, y \mid [x, [x, y]] = [y, [x, y]] = e \rangle$: the homomorphism from this presented group to $H(\mathbb{Z})$ that sends each generator to the element of the same name is an isomorphism.
3. $H(\mathbb{Z})$ is nilpotent of class $2$ and has no element of finite order other than the identity.
4. For each $m \ge 2$, reducing all entries modulo $m$ is a surjective homomorphism $H(\mathbb{Z}) \to H(\mathbb{Z}/m)$, whose kernel is the set of $(a, b, c)$ with $m$ dividing each of $a$, $b$ and $c$.

## Proofs

<!-- unit: kind=proof id=grp.linear.superdiagonal-filtration.proof-multiply-levels of=grp.linear.superdiagonal-filtration check=attacked -->
**Proof of the lemma on levels.**

*Idea.* A product of a matrix supported $a$ steps above the diagonal and one supported $b$ steps above it is supported at least $a + b$ steps above it. Everything else follows from that, and the generators are found by clearing one superdiagonal at a time.

*1.* Let $A \in \mathcal{N}_a$ and $B \in \mathcal{N}_b$. The $(i, j)$ entry of $AB$ is $\sum_l a_{il} b_{lj}$. A term is non-zero only if $a_{il} \ne 0$ and $b_{lj} \ne 0$, which needs $l - i \ge a$ and $j - l \ge b$, so $j - i \ge a + b$. So $(AB)_{ij} = 0$ whenever $j - i < a + b$, that is, $AB \in \mathcal{N}_{a+b}$. A sum of two matrices that vanish in a set of places vanishes there too.

*2.* $\mathcal{N}_{k+1} \subseteq \mathcal{N}_k$, so $U_{n,k+1} \subseteq U_{n,k}$. Let $k \ge 1$ and $A, B \in \mathcal{N}_k$. Then $(I + A)(I + B) = I + (A + B + AB)$, and $A + B + AB \in \mathcal{N}_k$ by part 1, since $AB \in \mathcal{N}_{2k} \subseteq \mathcal{N}_k$. Next, $A^n \in \mathcal{N}_{nk} = 0$ by part 1 applied $n - 1$ times, so

$$(I + A)\bigl(I - A + A^2 - \cdots + (-1)^{n-1} A^{n-1}\bigr) = I + (-1)^{n-1} A^n = I ,$$

and the same holds with the factors in the other order, since every term is a polynomial in $A$. The second factor is $I$ plus an element of $\mathcal{N}_k$. So $U_{n,k}$ contains $I$ and is closed under products and inverses: it is a subgroup. For normality, let $b \in B_n(F)$. Both $b$ and $b^{-1}$ are upper triangular, because $B_n(F)$ is a subgroup ([[grp.linear.triangular-and-diagonal-groups]]), so they lie in $\mathcal{N}_0$, and $b (I + A) b^{-1} = I + bAb^{-1}$ with $bAb^{-1} \in \mathcal{N}_0 \mathcal{N}_k \mathcal{N}_0 \subseteq \mathcal{N}_k$ by part 1.

*3.* Each $E_{ij}(c)$ with $j - i \ge k$ is $I + c\, e_{ij}$ with $c\, e_{ij} \in \mathcal{N}_k$, so it lies in $U_{n,k}$. For the converse we show, by descending induction on $m$ from $m = n$ down to $m = k$, that every element of $U_{n,m}$ is a product of matrices $E_{ij}(c)$ with $j - i \ge m$. For $m = n$ the only element is $I$, the empty product. Let $k \le m < n$ and $x = I + A \in U_{n,m}$. Let $D = \sum_{i=1}^{n-m} a_{i,i+m}\, e_{i,i+m}$ be the $m$-th superdiagonal part of $A$, and

$$y = E_{1, 1+m}(a_{1,1+m})\, E_{2, 2+m}(a_{2,2+m}) \cdots E_{n-m, n}(a_{n-m,n}) .$$

Multiplying out, $y = I + D + Y$, where $Y$ is a sum of products of at least two of the matrices $e_{i,i+m}$, so $Y \in \mathcal{N}_{2m} \subseteq \mathcal{N}_{m+1}$ by part 1. Also $A - D \in \mathcal{N}_{m+1}$, since $A - D$ has the entries of $A$ away from the $m$-th superdiagonal. So $x - y = (A - D) - Y \in \mathcal{N}_{m+1}$, and

$$y^{-1} x = I + y^{-1}(x - y) \in I + \mathcal{N}_0 \mathcal{N}_{m+1} \subseteq U_{n,m+1} ,$$

using $y^{-1} \in U_n(F) \subseteq I + \mathcal{N}_1 \subseteq \mathcal{N}_0$ and part 1. By the induction hypothesis $y^{-1} x$ is a product of matrices $E_{ij}(c)$ with $j - i \ge m + 1$, and then so is $x = y \cdot y^{-1} x$, with the factors of $y$ added, which have $j - i = m$.

*4.* Let $x = I + A$ and $x' = I + A'$ lie in $U_{n,k}$. Then $xx' = I + A + A' + AA'$ with $AA' \in \mathcal{N}_{2k} \subseteq \mathcal{N}_{k+1}$ (part 1, $k \ge 1$), which has zero $k$-th superdiagonal. So the $k$-th superdiagonal of $xx' - I$ is the sum of those of $A$ and $A'$: the map is a homomorphism. It is onto, since $I + \sum_i c_i\, e_{i,i+k}$ has $k$-th superdiagonal $(c_1, \dots, c_{n-k})$. Its kernel is the set of elements of $U_{n,k}$ whose $k$-th superdiagonal is also zero, which is $U_{n,k+1}$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $U_{n,k}/U_{n,k+1} \cong F^{n-k}$. Over $\mathbb{F}_q$ the quotient has $q^{n-k}$ elements, and $|U_{n,k}| = |U_{n,k}/U_{n,k+1}| \cdot |U_{n,k+1}|$ by Lagrange's theorem ([[grp.cosets.lagrange]]), so $|U_{n,k}| = q^{n-k}\, |U_{n,k+1}|$; since $U_{n,n} = \lbrace I \rbrace$,

$$|U_{n,k}(\mathbb{F}_q)| = q^{(n-k) + (n-k-1) + \cdots + 1} = q^{(n-k)(n-k+1)/2} . \qquad \blacksquare$$

*Uses.* [[grp.linear.triangular-and-diagonal-groups]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]]; multiplication of matrices.
*Packaging.* Direct, with a descending induction on $m$ in part 3.

<!-- unit: kind=proof id=grp.linear.heisenberg-group.proof-multiply-triples of=grp.linear.heisenberg-group check=attacked -->
**Proof of the proposition on $H(R)$.**

*Idea.* Multiply two matrices once; everything else is read off the product rule.

*1.* Multiplying the matrices with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$ and $(1, a', c')$, $(0, 1, b')$, $(0, 0, 1)$ gives rows $(1,\ a + a',\ c' + ab' + c)$, $(0,\ 1,\ b' + b)$, $(0, 0, 1)$: the product rule. The product is again unitriangular, $(0, 0, 0)$ is $I$, and matrix multiplication is associative. By the product rule, $(a, b, c)(-a, -b, -c + ab) = (0, 0, c - c + ab - ab) = (0, 0, 0)$ and $(-a, -b, -c + ab)(a, b, c) = (0, 0, -c + ab + c - ab) = (0, 0, 0)$. So $H(R)$ is a group with the stated inverse.

*2.* Let $g = (a, b, c)$ and $h = (a', b', c')$. By the product rule $gh = (a + a', b + b', c + c' + ab')$ and $hg = (a + a', b + b', c + c' + a'b)$. An element $(0, 0, d)$ commutes with every $(a, b, c)$: both products are $(a, b, c + d)$, because the cross term $ab'$ has a factor $0$ in either order. So $gh = (0, 0, ab' - a'b)\, hg$, and $[g, h] = gh\,(hg)^{-1} = (0, 0, ab' - a'b)$.

*3.* By part 2, $(a, b, c)$ is central exactly when $ab' - a'b = 0$ for all $a', b' \in R$. Taking $(a', b') = (1, 0)$ gives $b = 0$, and $(a', b') = (0, 1)$ gives $a = 0$; conversely every $(0, 0, c)$ is central. So $Z(H(R)) = \lbrace (0, 0, c) \rbrace$. Every commutator lies in this set by part 2, and every $(0, 0, c)$ is a commutator, namely $[(1, 0, 0), (0, c, 0)]$. The set is a subgroup, so $H(R)' = \lbrace (0, 0, c) \rbrace$. The map $(a, b, c) \mapsto (a, b)$ is a homomorphism by the product rule, it is onto, and its kernel is $\lbrace (0, 0, c) \rbrace$; the first isomorphism theorem ([[grp.homs.first-isomorphism]]) gives $H(R)/Z(H(R)) \cong R^2$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]]; commutativity of $R$, in the product rule.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.unitriangular-group.proof-powers-of-the-strictly-upper-triangular-matrices of=grp.linear.unitriangular-group check=attacked -->
**Proof A of the theorem on $U_n(F)$: the leading term of a commutator.**

*Idea.* Write $x = I + A$ and $y = I + B$. Up to terms of higher level, $[x, y] - I$ is the matrix commutator $AB - BA$. That gives every inclusion, the commutator relation among elementary matrices gives the reverse inclusions, and one well-chosen $AB - BA$ detects the upper central series.

*Step 1: the leading term.* Let $x = I + A \in U_{n,i}$ and $y = I + B \in U_{n,j}$. Then $xy - yx = AB - BA$, which lies in $\mathcal{N}_{i+j}$ by part 1 of [[grp.linear.superdiagonal-filtration]]. Multiplying on the right by $x^{-1} y^{-1}$,

$$(xy - yx)\, x^{-1} y^{-1} = x y x^{-1} y^{-1} - y x x^{-1} y^{-1} = [x, y] - I .$$

Write $x^{-1} y^{-1} = I + C$ with $C \in \mathcal{N}_1$. Then $[x, y] - I = (AB - BA) + (AB - BA)C$, and $(AB - BA)C \in \mathcal{N}_{i+j+1}$ by part 1. So

$$[x, y] \in U_{n,i+j} \qquad \text{and} \qquad [x, y] - I \equiv AB - BA \pmod{\mathcal{N}_{i+j+1}} . \qquad (\ast)$$

*Step 2: statement 1.* By $(\ast)$ every commutator $[x, y]$ with $x \in U_{n,i}$, $y \in U_{n,j}$ lies in the subgroup $U_{n,i+j}$, so $[U_{n,i}, U_{n,j}] \le U_{n,i+j}$. Conversely, if $i + j \ge n$ there is nothing to prove. Otherwise $U_{n,i+j}$ is generated by the $E_{st}(c)$ with $t - s \ge i + j$, by part 3 of the lemma. For such a pair put $l = s + i$, so that $l - s = i$ and $t - l \ge j$; the indices $s, l, t$ are distinct, and by [[grp.linear.elementary-matrix-relations]]

$$E_{st}(c) = [E_{sl}(c),\ E_{lt}(1)], \qquad E_{sl}(c) \in U_{n,i},\quad E_{lt}(1) \in U_{n,j} .$$

(The relation is a short multiplication. A product $e_{ab} e_{a'b'}$ of matrix units is $e_{ab'}$ if $b = a'$ and $0$ otherwise. Expand $(I + c\, e_{sl})(I + e_{lt})(I - c\, e_{sl})(I - e_{lt})$, numbering the four factors $1$ to $4$. The terms of degree $1$ are $c\, e_{sl} + e_{lt} - c\, e_{sl} - e_{lt} = 0$. A product of two or more of the matrices $e_{sl}, e_{lt}$ in some order is non-zero only if each one's column index is the next one's row index; after $e_{sl}$ only $e_{lt}$ can follow, and after $e_{lt}$ nothing can, since $t \ne s$ and $t \ne l$. So the only non-zero such product is $e_{sl} e_{lt} = e_{st}$, and it arises from factors $1$ and $2$, $1$ and $4$, and $3$ and $4$, with coefficients $c$, $-c$ and $c$. The total is $I + c\, e_{st}$.) So every generator of $U_{n,i+j}$ lies in $[U_{n,i}, U_{n,j}]$, and the two subgroups are equal.

*Step 3: statement 2.* By induction on $k$. $\gamma_1(U) = U = U_{n,1}$. If $\gamma_k(U) = U_{n,k}$, then $\gamma_{k+1}(U) = [U_{n,k}, U_{n,1}] = U_{n,k+1}$ by Step 2.

*Step 4: a detecting commutator.* Let $1 \le m \le n - 2$ and $x = I + A \in U_{n,m}$ with $x \notin U_{n,m+1}$. We find $s$ with $[x, E_{s,s+1}(1)] \notin U_{n,m+2}$. Some entry $a_{i,i+m}$ is non-zero.

- If $i + m < n$, let $B = e_{i+m,\, i+m+1}$. The product $AB$ is zero outside column $i + m + 1$, where it holds column $i + m$ of $A$; so $(AB)_{i,\, i+m+1} = a_{i,i+m}$. The product $BA$ is zero outside row $i + m$, and $i \ne i + m$; so $(BA)_{i,\, i+m+1} = 0$.
- If $i + m = n$, then $i = n - m \ge 2$; let $B = e_{i-1,\, i}$. Now $AB$ is zero outside column $i$, and $i \ne i + m$, while $BA$ holds row $i$ of $A$ in row $i - 1$; so $(AB - BA)_{i-1,\, i+m} = -a_{i,i+m}$.

In both cases $E = I + B$ is some $E_{s,s+1}(1)$, and $AB - BA$ has a non-zero entry on the $(m + 1)$-th superdiagonal. By $(\ast)$ with $j = 1$, $[x, E] - I$ agrees with $AB - BA$ on that superdiagonal, so $[x, E] - I \notin \mathcal{N}_{m+2}$ and $[x, E] \notin U_{n,m+2}$.

*Step 5: statement 3.* By induction on $k$, for $0 \le k \le n - 1$. For $k = 0$, $Z_0(U) = \lbrace I \rbrace = U_{n,n}$. Suppose $Z_k(U) = U_{n,n-k}$ with $k \le n - 2$. By the element criterion, $x \in Z_{k+1}(U)$ exactly when $[x, g] \in U_{n,n-k}$ for every $g \in U$. If $x \in U_{n,n-k-1}$, this holds by $(\ast)$ with $j = 1$. Suppose instead that $x \in Z_{k+1}(U)$ but $x \notin U_{n,n-k-1}$. Then $x \ne I$, so $x \in U_{n,m} \setminus U_{n,m+1}$ for some $m$ with $1 \le m < n - k - 1$, so $m \le n - 2$. Step 4 gives $E \in U$ with $[x, E] \notin U_{n,m+2}$. But $m + 2 \le n - k$, so $U_{n,n-k} \subseteq U_{n,m+2}$, and $[x, E] \notin Z_k(U)$, contradicting $x \in Z_{k+1}(U)$. So $Z_{k+1}(U) = U_{n,n-k-1}$.

*Step 6: statement 4.* By Step 3, $\gamma_n(U) = U_{n,n} = \lbrace I \rbrace$, while for $n \ge 2$, $\gamma_{n-1}(U) = U_{n,n-1}$ contains $E_{1n}(1) \ne I$. So the least $c$ with $\gamma_{c+1}(U) = \lbrace I \rbrace$ is $n - 1$ (for $n = 1$ the group is trivial and $c = 0 = n - 1$). Steps 3 and 5 show that $\gamma_k(U) = Z_{n-k}(U)$, so the two series are one chain. $U' = \gamma_2(U) = U_{n,2}$, and $Z(U) = Z_1(U) = U_{n,n-1}$, whose elements are $I + a\, e_{1n}$, since $e_{1n}$ is the only matrix unit $e_{ij}$ with $j - i \ge n - 1$. $\blacksquare$

*Uses.* [[grp.linear.superdiagonal-filtration]], [[grp.linear.elementary-matrix-relations]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.upper-central-series]], [[grp.nilpotent.nilpotent-group]].
*Packaging.* Direct; inductions on $k$ in Steps 3 and 5, and a contradiction inside the induction step of Step 5.

<!-- unit: kind=proof id=grp.linear.unitriangular-group.proof-stabilise-the-standard-flag of=grp.linear.unitriangular-group check=attacked -->
**Proof B of the theorem on $U_n(F)$: matrices that act as the identity on the factors of a flag.**

*Idea.* Do not multiply elements of $U_n(F)$ together at all. Record only how each one moves the subspaces $V_m$, let the vectors themselves become group elements (translations) in a larger group, and use the three subgroups lemma to trade a commutator of two matrices for commutators of a matrix with a translation, which are easy.

*The flag description of the levels.* Column $j$ of $g - I$ is $(g - I)e_j$. It lies in $V_{j-k}$ exactly when the entries of column $j$ in rows $i > j - k$ vanish, that is, when $(g - I)_{ij} = 0$ for $j - i < k$. So

$$g \in U_{n,k} \iff (g - I) V_j \subseteq V_{j-k} \text{ for every } j . \qquad (\dagger)$$

*The larger group.* Let $G$ be the set of $(n+1) \times (n+1)$ matrices in block form

$$\begin{pmatrix} g & v \\ 0 & 1 \end{pmatrix}, \qquad g \in U_n(F),\ v \in F^n .$$

This is $U_{n+1}(F)$, so it is a group; the block product is $\begin{pmatrix} g & v \\ 0 & 1 \end{pmatrix} \begin{pmatrix} h & w \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} gh & gw + v \\ 0 & 1 \end{pmatrix}$. Write $a_g$ for the element with $v = 0$ and $t_v$ for the element with $g = I$ (a *translation*: on vectors $\binom{w}{1}$ it acts as $w \mapsto w + v$). For $k \ge 1$ and an integer $m \le n$ put

$$A_k = \lbrace a_g : g \in U_{n,k} \rbrace, \qquad T_m = \lbrace t_v : v \in V_m \rbrace .$$

By the block product, $g \mapsto a_g$ is an injective homomorphism, so $A_k$ is a subgroup isomorphic to $U_{n,k}$; and $t_v t_w = t_{v+w}$, so $T_m$ is a subgroup isomorphic to $(V_m, +)$, with $T_m = \lbrace I \rbrace$ for $m \le 0$.

*Two computations.* From the block product, $a_g^{-1} = a_{g^{-1}}$, $t_v^{-1} = t_{-v}$, and

$$[t_v, a_g] = t_v\, a_g\, t_{-v}\, a_{g^{-1}} = t_{(I - g)v}, \qquad \begin{pmatrix} h & w \\ 0 & 1 \end{pmatrix} t_v \begin{pmatrix} h & w \\ 0 & 1 \end{pmatrix}^{-1} = t_{hv} .$$

Every $h \in U_n(F)$ carries $V_m$ to itself, so the second computation shows that each $T_m$ is a normal subgroup of $G$. The first, with $(\dagger)$, shows that $[t_v, a_g] \in T_{m-k}$ when $v \in V_m$ and $g \in U_{n,k}$; so $[T_m, A_k] = [A_k, T_m] \le T_{m-k}$.

*The three subgroups lemma.* Restated from [[grp.nilpotent.three-subgroups-lemma]]: if $H$, $K$, $L$ are subgroups of a group $G$ and $N$ is a normal subgroup of $G$ with $[[H, K], L] \le N$ and $[[K, L], H] \le N$, then $[[L, H], K] \le N$. The normality of $N$ is needed.

Fix $i, j \ge 1$ and $m \le n$, and apply it with $H = A_j$, $K = T_m$, $L = A_i$ and $N = T_{m-i-j}$, which is normal in $G$. The two hypotheses hold:

$$[[A_j, T_m], A_i] \le [T_{m-j}, A_i] \le T_{m-j-i}, \qquad [[T_m, A_i], A_j] \le [T_{m-i}, A_j] \le T_{m-i-j} .$$

So $[[A_i, A_j], T_m] \le T_{m-i-j}$. Now let $c \in [A_i, A_j]$. It lies in $A_1$, a subgroup, so $c = a_h$ for some $h \in U_n(F)$, and for $v \in V_m$ we have $[a_h, t_v] = [t_v, a_h]^{-1} = t_{(h - I)v}$, which lies in $T_{m-i-j}$. So $(h - I)V_m \subseteq V_{m-i-j}$ for every $m \le n$, and $h \in U_{n,i+j}$ by $(\dagger)$. Since $g \mapsto a_g$ is an isomorphism onto $A_1$ carrying $U_{n,k}$ to $A_k$, this proves

$$[U_{n,i}, U_{n,j}] \le U_{n,i+j} .$$

*Consequences.* By induction on $k$, $\gamma_k(U) \le U_{n,k}$: it holds for $k = 1$, and $\gamma_{k+1}(U) = [\gamma_k(U), U] \le [U_{n,k}, U_{n,1}] \le U_{n,k+1}$. So $\gamma_n(U) = \lbrace I \rbrace$ and the class is at most $n - 1$. Also $U_{n,n-k} \le Z_k(U)$ for $0 \le k \le n - 1$, by induction on $k$: for $k = 0$ both are $\lbrace I \rbrace$, and if $U_{n,n-k} \le Z_k(U)$ with $k \le n - 2$, then for $x \in U_{n,n-k-1}$ and $g \in U$ the inclusion just proved gives $[x, g] \in [U_{n,n-k-1}, U_{n,1}] \le U_{n,n-k} \le Z_k(U)$, so $x \in Z_{k+1}(U)$ by the element criterion. For the class to be exactly $n - 1$ when $n \ge 2$, one non-trivial element of $\gamma_{n-1}(U)$ is enough (for $n = 1$ the group is trivial and the class is $0$). Define $c_{n-1}, c_{n-2}, \dots, c_1$ by

$$c_{n-1} = E_{n-1,n}(1), \qquad c_s = [E_{s,s+1}(1),\ c_{s+1}] \quad (1 \le s \le n - 2) .$$

By descending induction on $s$, $c_s = E_{sn}(1)$ and $c_s \in \gamma_{n-s}(U)$. For $s = n - 1$ both hold, since $\gamma_1(U) = U$. If they hold for $s + 1 \le n - 1$, then $c_s = [E_{s,s+1}(1), E_{s+1,n}(1)] = E_{sn}(1)$ by the relation $[E_{st}(1), E_{tr}(1)] = E_{sr}(1)$ of [[grp.linear.elementary-matrix-relations]], whose indices $s, s + 1, n$ are distinct; and $c_s \in [U, \gamma_{n-s-1}(U)] = [\gamma_{n-s-1}(U), U] = \gamma_{n-s}(U)$. So $E_{1n}(1) = c_1 \in \gamma_{n-1}(U)$. For $n = 2$ the relation is not used at all: $c_1 = E_{12}(1) \in U = \gamma_1(U)$. The reverse inclusions $U_{n,i+j} \le [U_{n,i}, U_{n,j}]$, $U_{n,k} \le \gamma_k(U)$ and $Z_k(U) \le U_{n,n-k}$ are not reached this way; they are Steps 2, 3 and 5 of Proof A. $\blacksquare$

*Uses.* [[grp.linear.triangular-and-diagonal-groups]] (the flag description), [[grp.nilpotent.three-subgroups-lemma]], [[grp.linear.elementary-matrix-relations]], [[grp.nilpotent.lower-central-series]], [[grp.nilpotent.upper-central-series]].
*Packaging.* Direct: the three subgroups lemma applied in the larger group $U_{n+1}(F)$, then inductions on $k$.

**Comparing the two proofs.** They rest on different ideas. Proof A computes in the ring of matrices: the commutator of two group elements is, to leading order, the commutator $AB - BA$ of two matrices, and $AB - BA$ can be computed and made non-zero on purpose. That gives every equality in the theorem, including the upper central series, which needs a commutator that is provably *not* small. Proof B never multiplies two matrices of $U_n(F)$ against each other; it uses only that each one moves $V_m$ into $V_m$ and acts as the identity on each quotient $V_m / V_{m-1}$. So it gives inclusions and the bound on the class, and for the equalities it borrows Proof A's elementary commutators. In return Proof B generalises where Proof A cannot: replace the vector space $F^n$ by any group $W$ with a chain of subgroups $1 = W_0 \le W_1 \le \cdots \le W_n = W$, each normal in $W$, and $U_n(F)$ by the automorphisms of $W$ that carry each $W_m$ to itself and act as the identity on each $W_m / W_{m-1}$; the same argument, in the semidirect product of $W$ by that group of automorphisms, shows that this group is nilpotent of class at most $n - 1$ (a theorem of Kaloujnine). There is no ring of matrices there to compute in.

<!-- unit: kind=proof id=grp.linear.heisenberg-over-prime-fields.proof-power-formula-by-induction of=grp.linear.heisenberg-over-prime-fields check=attacked -->
**Proof A of the theorem on powers: induction on the exponent.**

*Idea.* Multiply $(a, b, c)^k$ by one more $(a, b, c)$; the corner picks up $ka \cdot b$ each time, and $0 + 1 + \cdots + (k-1) = \binom{k}{2}$.

*1.* By induction on $k$. For $k = 0$ both sides are $(0, 0, 0)$. If the formula holds for $k$, the product rule of [[grp.linear.heisenberg-group]] gives

$$(a, b, c)^{k+1} = \Bigl(ka,\ kb,\ kc + \binom{k}{2} ab\Bigr)(a, b, c) = \Bigl((k+1)a,\ (k+1)b,\ (k+1)c + \Bigl(\binom{k}{2} + k\Bigr) ab\Bigr),$$

and $\binom{k}{2} + k = \binom{k+1}{2}$.

*2.* An element is a triple of elements of $\mathbb{F}_p$, so $|H(\mathbb{F}_p)| = p^3$. The centre is $\lbrace (0, 0, c) \rbrace$, of order $p$, by [[grp.linear.heisenberg-group]]. The group is not abelian, since $[(1, 0, 0), (0, 1, 0)] = (0, 0, 1)$.

*3.* Let $p$ be odd. By part 1, $(a, b, c)^p = (pa, pb, pc + \binom{p}{2} ab)$. In $\mathbb{F}_p$, $pa = pb = pc = 0$, and $\binom{p}{2} = p \cdot \frac{p-1}{2}$ with $\frac{p-1}{2}$ a whole number, so $\binom{p}{2} ab = 0$ too. So $g^p = e$ for every $g$, the order of every element divides $p$ ([[grp.foundations.order-of-element]]), and every element other than $e$ has order $p$.

*4.* Let $p = 2$. By part 1, $(a, b, c)^2 = (0, 0, ab)$. So $g^2 = e$ exactly when $ab = 0$: the six elements with $(a, b) \in \lbrace (0,0), (1,0), (0,1) \rbrace$, which are $e$ and five elements of order $2$. The two elements $(1, 1, c)$ have square $(0, 0, 1) \ne e$ and fourth power $(0, 0, 1)^2 = (0, 0, 0)$, so they have order $4$. Let $r = (1, 1, 0)$ and $s = (1, 0, 0)$. Then $r^4 = s^2 = e$, and by the product rule $sr = (0, 1, 1)$, $srs = (0, 1, 1)(1, 0, 0) = (1, 1, 1)$, while $r^{-1} = (-1, -1, 0 + 1) = (1, 1, 1)$. So $s r s^{-1} = srs = r^{-1}$. By von Dyck's theorem ([[grp.free.von-dyck]]) and the presentation of $D_4$ ([[grp.zoo.d4]]), there is a homomorphism $\varphi : D_4 \to H(\mathbb{F}_2)$ sending the generators $r, s$ of $D_4$ to these $r, s$. Its image contains $\langle r \rangle = \lbrace (0,0,0), (1,1,0), (0,0,1), (1,1,1) \rbrace$, of order $4$, and also $s \notin \langle r \rangle$; so the image is a subgroup of $H(\mathbb{F}_2)$ of order greater than $4$ and, by Lagrange's theorem ([[grp.cosets.lagrange]]), dividing $8$; so it has order $8$ and is all of $H(\mathbb{F}_2)$. A surjection between two sets of $8$ elements is a bijection, so $\varphi$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.linear.heisenberg-group]], [[grp.foundations.order-of-element]], [[grp.free.von-dyck]], [[grp.zoo.d4]], [[grp.cosets.lagrange]].
*Packaging.* Induction on $k$ for part 1; direct for the rest.

<!-- unit: kind=proof id=grp.linear.heisenberg-over-prime-fields.proof-split-off-a-central-commutator of=grp.linear.heisenberg-over-prime-fields check=attacked -->
**Proof B of the power formula: split off a central commutator.**

*Idea.* Write $(a, b, c)$ as a product $uw$ of two elements whose own powers are obvious, and use the rule for $(uw)^k$ that holds whenever the commutator of $u$ and $w$ commutes with both.

*A general rule.* Let $u, w$ be elements of any group such that $d = [w, u]$ commutes with $u$ and with $w$. Then for every $k \ge 0$

$$w^k u = d^k\, u\, w^k \qquad \text{and} \qquad (uw)^k = u^k w^k d^{\binom{k}{2}} .$$

For the first, $wu = [w, u]\, uw = d\, uw$, and by induction $w^{k+1} u = w\, d^k u w^k = d^k (wu) w^k = d^{k+1} u w^{k+1}$, using that $d$ commutes with $w$. For the second, by induction on $k$, with $k = 0$ clear:

$$(uw)^{k+1} = u^k w^k d^{\binom{k}{2}}\, uw = u^k (w^k u)\, w\, d^{\binom{k}{2}} = u^k d^k u w^k w\, d^{\binom{k}{2}} = u^{k+1} w^{k+1} d^{k + \binom{k}{2}} ,$$

using that $d$ commutes with $u$ and $w$, and $k + \binom{k}{2} = \binom{k+1}{2}$.

*The formula.* In $H(R)$ let $u = (a, 0, 0)$ and $w = (0, b, c - ab)$. By the product rule of [[grp.linear.heisenberg-group]], $uw = (a, b, c - ab + ab) = (a, b, c)$. Elements of the form $(a, 0, 0)$ multiply by adding the first coordinate, and elements $(0, b, e)$ by adding the second and third (the cross term has a factor $0$), so $u^k = (ka, 0, 0)$ and $w^k = (0, kb, k(c - ab))$. By part 2 of [[grp.linear.heisenberg-group]], $d = [w, u] = (0, 0, 0 \cdot 0 - a b) = (0, 0, -ab)$, which is central. So

$$(a, b, c)^k = (ka, 0, 0)(0, kb, k(c - ab))\Bigl(0, 0, -\binom{k}{2} ab\Bigr) = \Bigl(ka,\ kb,\ kc - kab + k^2 ab - \binom{k}{2} ab\Bigr) ,$$

and $k^2 - k - \binom{k}{2} = 2\binom{k}{2} - \binom{k}{2} = \binom{k}{2}$. This is part 1. Parts 2 to 4 follow from part 1 exactly as in Proof A. $\blacksquare$

*Uses.* [[grp.linear.heisenberg-group]].
*Packaging.* Direct, after an induction on $k$ for the general rule.

**Comparing the two proofs.** Proof A is a computation in coordinates, short and specific to $H(R)$. Proof B separates what is general from what is special: the rule $(uw)^k = u^k w^k [w, u]^{\binom{k}{2}}$ holds in every group in which the commutator of $u$ and $w$ commutes with both, so it applies in every group of class at most $2$. It explains the role of $p = 2$. In a group of class at most $2$ the commutator is bilinear: $[uv, w] = u[v, w]u^{-1}[u, w] = [v, w][u, w]$, because $[v, w]$ is central, and likewise in the second place. So if the group is generated by elements of order dividing $p$, then $[x, y]^p = [x^p, y] = e$ for generators $x, y$, every commutator is a product of such commutators and their inverses, which commute, and so every commutator has order dividing $p$. For $p$ odd, $p$ divides $\binom{p}{2}$, so the rule gives $(uw)^p = u^p w^p$ for all $u, w$, and by induction on the length of a word in the generators every element has order dividing $p$: the group has exponent $p$ (or is trivial). For $p = 2$ the exponent $\binom{2}{2} = 1$ leaves the commutator behind. Proof A would have to be redone for each new group.

<!-- unit: kind=proof id=grp.linear.orders-of-unipotent-matrices.proof-binomial-theorem-in-characteristic-p of=grp.linear.orders-of-unipotent-matrices check=attacked -->
**Proof of the theorem on orders of unipotent matrices.**

*Idea.* $I$ and $N$ commute, so $(I + N)^k$ is expanded by the binomial theorem. In characteristic $p$ all the middle coefficients of the $p$-th power vanish; in characteristic $0$ the lowest surviving term $kN^r$ cannot vanish.

*1.* Since $I$ and $N$ commute, $(I + N)^p = \sum_{i=0}^{p} \binom{p}{i} N^i$. For $0 < i < p$ the prime $p$ divides $\binom{p}{i}$: it divides $p! = \binom{p}{i}\, i!\, (p - i)!$ but none of the factors of $i!\,(p - i)!$, all of which are less than $p$. In characteristic $p$ those terms vanish, so $(I + N)^p = I + N^p$. Induction on $k$: if $g^{p^k} = I + N^{p^k}$, then, since $N^{p^k}$ is again a matrix commuting with $I$,

$$g^{p^{k+1}} = \bigl(I + N^{p^k}\bigr)^p = I + \bigl(N^{p^k}\bigr)^p = I + N^{p^{k+1}} .$$

So $g^{p^k} = I$ exactly when $N^{p^k} = 0$. By [[grp.linear.unipotent-matrix]], $N^n = 0$, so $N^{p^e} = 0$ and $g^{p^e} = I$. Hence the order of $g$ divides $p^e$ ([[grp.foundations.order-of-element]]); it is $p^m$ for some $m \le e$. Then $g^{p^m} = I$, so $N^{p^m} = 0$; and if $m \ge 1$, $g^{p^{m-1}} \ne I$, so $N^{p^{m-1}} \ne 0$. So $m$ is the least integer with $N^{p^m} = 0$.

*2.* Let $N_0 = e_{12} + e_{23} + \cdots + e_{n-1,n}$, so $J_n = I + N_0$. Then $N_0 e_1 = 0$ and $N_0 e_j = e_{j-1}$ for $j \ge 2$, so $N_0^r e_{r+1} = e_1 \ne 0$ for $r \le n - 1$. So $N_0^r \ne 0$ for $r < n$, while $N_0^n = 0$. By part 1 the order of $J_n$ is the least $p^m$ with $p^m \ge n$, which is $p^e$. Every element of $U_n(F)$ is unipotent ([[grp.linear.unipotent-matrix]]), so by part 1 its order divides $p^e$, and $J_n \in U_n(F)$ has order $p^e$: the exponent of $U_n(F)$ is $p^e$. For $n \ge 2$ we have $e \ge 1$, and $e = 1$ exactly when $n \le p$.

*3.* Let $F$ have characteristic $0$ and $g \ne I$, so $N \ne 0$. Since $N^n = 0$, there is a largest $r$ with $N^r \ne 0$, and $1 \le r \le n - 1$. Suppose $g^k = I$ for some $k \ge 1$. Then

$$0 = (I + N)^k - I = kN + \binom{k}{2} N^2 + \cdots + N^k .$$

Multiply by $N^{r-1}$: every term $\binom{k}{i} N^{i + r - 1}$ with $i \ge 2$ has $i + r - 1 \ge r + 1$, so it vanishes, and what is left is $k N^r = 0$. In characteristic $0$, $k \ne 0$ in $F$, so $N^r = 0$, a contradiction. So no positive power of $g$ is $I$. $\blacksquare$

*Uses.* [[grp.linear.unipotent-matrix]], [[grp.foundations.order-of-element]]; the binomial theorem for commuting matrices.
*Packaging.* Direct, with an induction on $k$ in part 1; part 3 by contradiction.

The argument of part 3 shows more: in any characteristic, if $g^k = I$ for a $k$ that is not zero in $F$, then $g = I$. In characteristic $p$ this is another way to see that the order of a unipotent matrix is a power of $p$.

<!-- unit: kind=proof id=grp.linear.p-subgroups-fix-a-vector.proof-fixed-point-congruence-on-a-finite-invariant-subspace of=grp.linear.p-subgroups-fix-a-vector check=attacked -->
**Proof A of the theorem on $p$-subgroups: count fixed points in a finite invariant set.**

*Idea.* $F^n$ may be infinite, so the fixed-point congruence cannot be applied to it. But the vectors obtained from one vector by the group, and their sums, form a finite set of $p$-power size that the group carries to itself. It has the fixed point $0$, so it has at least $p$ fixed points.

*1.* Let $u \in F^n$ be non-zero. Its orbit $P \cdot u$ is finite, because $P$ is. The prime field of $F$ is $\mathbb{F}_p$ (the multiples of $1$), so $F^n$ is a vector space over $\mathbb{F}_p$; let $W$ be the $\mathbb{F}_p$-span of $P \cdot u$, the set of sums $\sum_{w \in P \cdot u} m_w w$ with each $m_w \in \lbrace 0, 1, \dots, p - 1 \rbrace$. It has at most $p^{|P \cdot u|}$ elements, so it is a finite vector space over $\mathbb{F}_p$, of some dimension $d$, and $|W| = p^d$. Since $u \in W$ and $u \ne 0$, $d \ge 1$. Each $g \in P$ is additive and permutes $P \cdot u$, so it carries $W$ to $W$, and $P$ acts on the finite set $W$. By the fixed-point congruence ([[grp.actions.fixed-point-congruence]]), applied to the group $P$ of order a power of $p$, the number of points of $W$ fixed by every element of $P$ is congruent to $|W| = p^d \equiv 0$ modulo $p$. The vector $0$ is one fixed point, so there are at least $p \ge 2$, and one of them is a non-zero $v$ with $gv = v$ for all $g \in P$.

*2.* By induction on $n$. For $n = 1$, part 1 gives a non-zero scalar $v$ with $gv = v$, so every $g \in P$ is the $1 \times 1$ matrix $1$, and $P = U_1(F)$. Let $n \ge 2$, and let $v_1$ be the vector of part 1. Each $g \in P$ carries the line $\langle v_1 \rangle$ to itself, so it induces a linear map $\bar g$ of the quotient space $Q = F^n / \langle v_1 \rangle$, of dimension $n - 1$, and $g \mapsto \bar g$ is a homomorphism. Its image $\bar P$ is isomorphic to the quotient of $P$ by the kernel $K$ ([[grp.homs.first-isomorphism]]), so its order is $|P|/|K|$ by Lagrange's theorem ([[grp.cosets.lagrange]]), a divisor of $|P|$ and so a power of $p$. Choosing a basis of $Q$ turns $\bar P$ into a subgroup of $GL_{n-1}(F)$, and by the induction hypothesis there is a basis $q_2, \dots, q_n$ of $Q$ with $\bar g q_j \in q_j + \langle q_2, \dots, q_{j-1} \rangle$ for all $g \in P$ and all $j$. Choose $v_j \in F^n$ mapping to $q_j$. Then $v_1, v_2, \dots, v_n$ is a basis of $F^n$ (a basis of a subspace together with lifts of a basis of the quotient), and for every $g \in P$

$$g v_1 = v_1, \qquad g v_j \in v_j + \langle v_1, v_2, \dots, v_{j-1} \rangle \quad (2 \le j \le n) .$$

Let $h$ be the matrix with columns $v_1, \dots, v_n$. Column $j$ of $h^{-1} g h$ holds the coordinates of $g v_j$ in this basis: $1$ in row $j$ and $0$ below. So $h^{-1} g h \in U_n(F)$ for every $g \in P$. The chain $W_j = \langle v_1, \dots, v_j \rangle = h V_j$ has $(g - I) W_j \subseteq W_{j-1}$, and conversely such a chain gives a basis as above, so the two forms of part 2 are equivalent.

*3.* Let $Q$ be a group of order $m = p^k$. By Cayley's theorem ([[grp.permutations.cayley]]), $Q$ is isomorphic to a subgroup of $S_m$. The permutation matrices give a homomorphism $w \mapsto P_w$ from $S_m$ to $GL_m(\mathbb{F}_p)$, with $P_w e_j = e_{w(j)}$ and $P_w P_{w'} = P_{ww'}$; it is injective, since $P_w = I$ forces $w(j) = j$ for every $j$. So $Q$ is isomorphic to a subgroup of $GL_m(\mathbb{F}_p)$ of order $p^k$, which by part 2 is conjugate to a subgroup of $U_m(\mathbb{F}_p)$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.permutations.cayley]]; quotient spaces and bases.
*Packaging.* Part 1 direct (a count modulo $p$); part 2 by induction on $n$.

<!-- unit: kind=proof id=grp.linear.p-subgroups-fix-a-vector.proof-conjugate-into-a-sylow-subgroup of=grp.linear.p-subgroups-fix-a-vector check=attacked -->
**Proof B of the theorem on $p$-subgroups, over a finite field: conjugate into a Sylow subgroup.**

*Idea.* Over $\mathbb{F}_q$ the group $U_n(\mathbb{F}_q)$ is already a Sylow $p$-subgroup, and the Sylow theorems put every $p$-subgroup inside a conjugate of it.

Let $F = \mathbb{F}_q$ with $q$ a power of $p$, and $P \le GL_n(\mathbb{F}_q)$ of order a power of $p$. By [[x.grp.linear.order-of-gl.16]], $U = U_n(\mathbb{F}_q)$ is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_q)$ (for $q = p$ this is [[grp.sylow.sylow-of-gl]]). By [[grp.sylow.containment]], $P$ lies in some Sylow $p$-subgroup $S$, and by [[grp.sylow.conjugacy]], $S = hUh^{-1}$ for some $h \in GL_n(\mathbb{F}_q)$. So $h^{-1} P h \le U$, which is part 2. Every element of $U$ fixes $e_1$, since its first column is $e_1$; so for $g \in P$, $g (h e_1) = h (h^{-1} g h) e_1 = h e_1$, and $h e_1 \ne 0$ is fixed by $P$, which is part 1. Part 3 follows from part 2 with $F = \mathbb{F}_p$ exactly as in Proof A. $\blacksquare$

*Uses.* [[x.grp.linear.order-of-gl.16]], [[grp.sylow.containment]], [[grp.sylow.conjugacy]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof B is shorter, but it proves the theorem only over finite fields: it needs a finite group $GL_n(F)$ in which to take Sylow subgroups, and it borrows the order of $GL_n(\mathbb{F}_q)$ and all of the Sylow theorems. Proof A works over every field of characteristic $p$, finite or not, for instance the field of rational functions $\mathbb{F}_p(t)$. It needs only the fixed-point congruence, and it builds the fixed vector and the flag by hand. Both rest on counting modulo $p$ in the end, since the Sylow theorems are proved by such counts, but Proof A makes the count on the vectors, where it is visible. Proof A also shows that finiteness of $F$ plays no role, while the finiteness of $P$ is used to make $W$ finite. The conclusion survives even for some infinite groups: $U_n(F)$ itself, for an infinite $F$ of characteristic $p$, is an infinite group of unipotent matrices and fixes $e_1$; that every group of unipotent matrices fixes a non-zero vector is a theorem of Kolchin, which needs a different argument.

<!-- unit: kind=proof id=grp.linear.triangular-group-solvable.proof-diagonal-commutators-and-levels of=grp.linear.triangular-group-solvable check=attacked -->
**Proof that $B_n(F)$ is solvable.**

*Idea.* The levels give the derived series of $U_n(F)$ at once, since each derived subgroup doubles the level. For $B_n(F)$, a commutator of a diagonal matrix with $E_{ij}(c)$ is $E_{ij}$ of a multiple of $c$, and the multiple can be made non-zero once $F$ has an element other than $0$ and $1$.

*1.* By induction on $d$. $U_n(F)^{(0)} = U_n(F) = U_{n,1}$. If $U_n(F)^{(d)} = U_{n,2^d}$, then $U_n(F)^{(d+1)} = [U_{n,2^d}, U_{n,2^d}] = U_{n,2^{d+1}}$ by statement 1 of [[grp.linear.unitriangular-group]]. So $U_n(F)^{(d)} = \lbrace I \rbrace$ exactly when $2^d \ge n$, because $U_{n,k} \ne \lbrace I \rbrace$ for $k < n$ (it contains $E_{1n}(1)$).

*2.* By [[grp.linear.unitriangular-normal-in-triangular]], $B_n(F)/U_n(F) \cong (F^\ast)^n$, which is abelian. In the abelian quotient every commutator is trivial, so every commutator of $B_n(F)$ lies in $U_n(F)$, and $B_n(F)' \le U_n(F)$. Then by induction $B_n(F)^{(d+1)} \le U_n(F)^{(d)}$ for all $d$ (each step takes derived subgroups of both sides, and $H \le K$ gives $H' \le K'$), so $B_n(F)^{(d+1)} = \lbrace I \rbrace$ for the least $d$ with $2^d \ge n$.

*3.* Let $F$ have an element $\lambda \notin \lbrace 0, 1 \rbrace$. Let $i < j$, $c \in F$, and let $t$ be the diagonal matrix with $\lambda$ in place $i$ and $1$ elsewhere. Multiplying on the left by $t$ multiplies row $i$ by $\lambda$, and multiplying on the right by $t^{-1}$ multiplies column $i$ by $\lambda^{-1}$. The matrix $e_{ij}$ has its only non-zero entry in row $i$ and column $j \ne i$, so $t e_{ij} t^{-1} = \lambda e_{ij}$, and $t E_{ij}(c) t^{-1} = I + \lambda c\, e_{ij} = E_{ij}(\lambda c)$. So

$$[t, E_{ij}(c)] = t E_{ij}(c) t^{-1} E_{ij}(c)^{-1} = E_{ij}(\lambda c)\, E_{ij}(-c) = E_{ij}\bigl((\lambda - 1)c\bigr) ,$$

using $E_{ij}(a) E_{ij}(b) = E_{ij}(a + b)$ (multiply out; $e_{ij}^2 = 0$ for $i \ne j$). Since $\lambda - 1 \ne 0$, as $c$ runs over $F$ so does $(\lambda - 1)c$. So every $E_{ij}(c)$ with $i < j$ lies in $B_n(F)'$, and these generate $U_n(F)$ by part 3 of [[grp.linear.superdiagonal-filtration]] with $k = 1$. With part 2, $B_n(F)' = U_n(F)$, so $B_n(F)^{(d+1)} = U_n(F)^{(d)}$ for every $d$. If $n \ge 2$, or $n = 1$ and $F^\ast \ne \lbrace 1 \rbrace$ (true here, since $\lambda \in F^\ast$), the group $B_n(F)$ is not trivial, and its derived length is $1$ plus that of $U_n(F)$. $\blacksquare$

*Uses.* [[grp.linear.unitriangular-group]], [[grp.linear.unitriangular-normal-in-triangular]], [[grp.linear.superdiagonal-filtration]].
*Packaging.* Direct, with an induction on $d$.

<!-- unit: kind=proof id=grp.linear.heisenberg-over-the-integers.proof-normal-form-in-the-presented-group of=grp.linear.heisenberg-over-the-integers check=attacked -->
**Proof of the theorem on $H(\mathbb{Z})$: a normal form in the presented group.**

*Idea.* In the presented group every word can be pushed into the shape $x^a y^b z^c$ by moving each $x$ to the left past the $y$'s, paying one power of $z$ each time. In $H(\mathbb{Z})$ the shapes are visibly different, so no two of them are equal in the presented group either.

*1.* By the product rule of [[grp.linear.heisenberg-group]], $x^a = (a, 0, 0)$, $y^b = (0, b, 0)$ and $z^c = (0, 0, c)$ for all integers $a, b, c$ (elements of each of these three forms multiply by adding the one non-zero coordinate, and the inverse of $(a, 0, 0)$ is $(-a, 0, 0)$, and so on). So $x^a y^b z^c = (a, 0, 0)(0, b, 0)(0, 0, c) = (a, b, ab)(0, 0, c) = (a, b, c + ab)$. Given $(a, b, c')$, the only choice is $c = c' - ab$; so each element is $x^a y^b z^c$ for exactly one triple.

*2.* Let $G = \langle x, y \mid [x, [x, y]],\ [y, [x, y]] \rangle$, and in $G$ put $z = [x, y]$, so that $z$ commutes with $x$ and $y$, hence with their inverses and with everything in $G$. In $H(\mathbb{Z})$, $z = [x, y] = (0, 0, 1)$ is central ([[grp.linear.heisenberg-group]]), so both relators have value $e$ there, and by von Dyck's theorem ([[grp.free.von-dyck]]) there is a homomorphism $\varphi : G \to H(\mathbb{Z})$ with $\varphi(x) = x$ and $\varphi(y) = y$; it sends $z$ to $z$.

*Normal form in $G$.* From $z = xyx^{-1}y^{-1}$ we get $xyx^{-1} = zy$, and conjugating by $x^{-1}$, $x^{-1} y x = z^{-1} y$. Since $z$ is central, $x^{\pm 1} y^b x^{\mp 1} = z^{\pm b} y^b$ for every integer $b$, so

$$y^b x = z^{-b}\, x\, y^b, \qquad y^b x^{-1} = z^{b}\, x^{-1} y^b . \qquad (\ddagger)$$

Let $S$ be the set of elements of $G$ of the form $x^a y^b z^c$. It contains $e$. It is closed under multiplication on the right by $y^{\pm 1}$, since $x^a y^b z^c\, y^{\pm 1} = x^a y^{b \pm 1} z^c$, $z$ being central. It is closed under multiplication on the right by $x^{\pm 1}$, since by $(\ddagger)$ $x^a y^b z^c\, x^{\pm 1} = x^a (y^b x^{\pm 1}) z^c = x^{a \pm 1} y^b z^{c \mp b}$. Every element of $G$ is a product of generators and their inverses, so it lies in $S$, by induction on the length of such a product.

*$\varphi$ is an isomorphism.* It is onto, since $H(\mathbb{Z}) = \lbrace x^a y^b z^c \rbrace$ by part 1. If $\varphi(g) = e$, write $g = x^a y^b z^c$; then $\varphi(g) = (a, b, c + ab) = (0, 0, 0)$ gives $a = b = 0$ and $c = 0$, so $g = e$.

*3.* $H(\mathbb{Z})$ is not abelian, since $z \ne e$; its derived subgroup is $\lbrace (0, 0, c) \rbrace$, which is central ([[grp.linear.heisenberg-group]]), so $\gamma_3 = [\gamma_2, H(\mathbb{Z})] = \lbrace e \rbrace$ and the class is $2$. If $(a, b, c)^k = e$ with $k \ge 1$, the power formula ([[grp.linear.heisenberg-over-prime-fields]]) gives $ka = kb = 0$, so $a = b = 0$, and then $kc = 0$, so $c = 0$.

*4.* Reduction modulo $m$, $\mathbb{Z} \to \mathbb{Z}/m$, respects sums and products, so applying it to every entry respects matrix multiplication: it is a homomorphism $H(\mathbb{Z}) \to H(\mathbb{Z}/m)$. It is onto, since $(\bar a, \bar b, \bar c)$ is the image of $(a, b, c)$, and its kernel is the set of triples that reduce to $(0, 0, 0)$. $\blacksquare$

*Uses.* [[grp.linear.heisenberg-group]], [[grp.linear.heisenberg-over-prime-fields]], [[grp.free.von-dyck]], [[grp.free.presentation]].
*Packaging.* Direct; an induction on the length of a word for the normal form.

Two proofs of part 3 are at hand without the presentation: the class from [[grp.linear.unitriangular-group]] with $n = 3$ (whose proof works over $\mathbb{Z}$ unchanged, since it uses only sums and products of entries and the elements $E_{ij}(c)$), and the absence of torsion from part 3 of [[grp.linear.orders-of-unipotent-matrices]] applied over $\mathbb{Q}$, which contains $\mathbb{Z}$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-heisenberg-over-f2-is-d4 check=attacked,script -->
**Example ($H(\mathbb{F}_2) = U_3(\mathbb{F}_2)$ as the symmetries of a square).** A matrix of $U_3(\mathbb{F}_2)$ carries a column with last entry $1$ to another such column, so $H(\mathbb{F}_2)$ permutes the four vectors $(x, y, 1)$ with $x, y \in \mathbb{F}_2$. Write the point $(x, y, 1)$ as $xy$. Multiplying out,

$$(a, b, c) \cdot (x, y, 1) = (x + ay + c,\ y + b,\ 1) .$$

This action is faithful: if $(a, b, c)$ fixes all four points then $y + b = y$ gives $b = 0$, the point $00$ gives $c = 0$, and the point $01$ gives $a = 0$. The element $r = (1, 1, 0)$ sends $(x, y) \mapsto (x + y, y + 1)$, which is the $4$-cycle

$$00 \to 01 \to 10 \to 11 \to 00 .$$

Draw a square with corners $00, 01, 10, 11$ in this cyclic order. Each of the eight elements carries two adjacent corners to two adjacent corners. For $r$ this holds because it moves each corner one step along the cycle. The element $s = (1, 0, 0)$ sends $(x, y) \mapsto (x + y, y)$: it fixes $00$ and $10$ and swaps $01 \leftrightarrow 11$, and the four sides $\lbrace 00, 01 \rbrace$, $\lbrace 01, 10 \rbrace$, $\lbrace 10, 11 \rbrace$, $\lbrace 11, 00 \rbrace$ go to $\lbrace 00, 11 \rbrace$, $\lbrace 11, 10 \rbrace$, $\lbrace 10, 01 \rbrace$, $\lbrace 01, 00 \rbrace$, which are sides again. Every element is a product of $r$ and $s$ (Proof A of [[grp.linear.heisenberg-over-prime-fields]]), and a product of maps that keep adjacent corners adjacent does the same. So each element is a symmetry of the square, and since there are eight symmetries of a square and the action is faithful, $H(\mathbb{F}_2)$ is the whole symmetry group of the square, which is $D_4$. Which matrix is which symmetry:

- *Rotations*, the powers of $r$: $(0, 0, 0)$; $r = (1, 1, 0)$ and $r^3 = (1, 1, 1)$, the two quarter turns, the elements of order $4$; $r^2 = (0, 0, 1)$, the half turn, which sends $(x, y) \mapsto (x + 1, y)$ and so swaps the opposite corners $00 \leftrightarrow 10$ and $01 \leftrightarrow 11$. The half turn is the only non-identity central element: $Z(H(\mathbb{F}_2)) = \lbrace (0, 0, c) \rbrace$.
- *Reflections in diagonals*: $(1, 0, 0)$, which fixes $00$ and $10$ and swaps $01 \leftrightarrow 11$; and $(1, 0, 1)$, which fixes $01$ and $11$ and swaps $00 \leftrightarrow 10$.
- *Reflections in lines through midpoints of sides*: $(0, 1, 0)$, which swaps $00 \leftrightarrow 01$ and $10 \leftrightarrow 11$; and $(0, 1, 1)$, which swaps $00 \leftrightarrow 11$ and $01 \leftrightarrow 10$. Neither fixes a corner.

The five elements of order $2$ of [[grp.linear.heisenberg-over-prime-fields]] are the half turn and the four reflections. The four points are the affine plane over $\mathbb{F}_2$, and $H(\mathbb{F}_2)$ acts on it by affine maps; for the affine group itself see [[grp.linear.affine-group]].

<!-- unit: kind=example id=grp.linear.eg-heisenberg-over-f3 check=attacked,script -->
**Example ($U_3(\mathbb{F}_3)$, the non-abelian group of order $27$ and exponent $3$).** $H(\mathbb{F}_3)$ has $27$ elements, every one other than the identity of order $3$ ([[grp.linear.heisenberg-over-prime-fields]]), and it is not abelian, since $(1, 0, 0)(0, 1, 0) = (1, 1, 1)$ while $(0, 1, 0)(1, 0, 0) = (1, 1, 0)$. These two facts separate it from the other groups of order $27$: the abelian ones, and the non-abelian group $C_9 \rtimes C_3$, which has an element of order $9$ ([[grp.linear.false-heisenberg-is-the-only-non-abelian-group-of-order-p-cubed]]).

Its subgroups of order $9$ are easy to list. Let $S$ be a subgroup of order $9$ and $Z = \lbrace (0, 0, c) \rbrace$ the centre, of order $3$. First, $S$ contains $Z$. Otherwise $S \cap Z$ is a subgroup of $Z$ other than $Z$, so it is trivial by Lagrange's theorem ([[grp.cosets.lagrange]]); then the homomorphism $(a, b, c) \mapsto (a, b)$ of [[grp.linear.heisenberg-group]], restricted to $S$, has trivial kernel, so it is injective and its image has $9$ elements, which is all of $\mathbb{F}_3^2$. So $S$ contains some $s = (1, 0, c)$ and some $s' = (0, 1, c')$, and then also $[s, s'] = (0, 0, 1 \cdot 1 - 0 \cdot 0) = (0, 0, 1)$, which lies in $Z$ and is not $e$: a contradiction. So $Z \le S$, and $S$ is the full preimage of its image in $H(\mathbb{F}_3)/Z \cong \mathbb{F}_3^2$, an additive subgroup of order $3$, that is, a line through $0$. There are four lines, spanned by $(1, 0)$, $(0, 1)$, $(1, 1)$ and $(1, 2)$, so there are exactly four subgroups of order $9$. Each is abelian, because the commutator of $(a, b, c)$ and $(a', b', c')$ is $(0, 0, ab' - a'b)$ and two vectors on one line have determinant $0$; with exponent $3$, each is $C_3 \times C_3$. The check script finds the four subgroups by brute force.

<!-- unit: kind=example id=grp.linear.eg-u4-over-f2 check=attacked,script -->
**Example ($U_4(\mathbb{F}_2)$: order $64$, class $3$, derived length $2$).** By part 4 of [[grp.linear.superdiagonal-filtration]], $|U_4(\mathbb{F}_2)| = 2^6 = 64$, $|U_{4,2}| = 2^3 = 8$ and $|U_{4,3}| = 2^1 = 2$. By [[grp.linear.unitriangular-group]] the three series are:

- *lower central series*: $\gamma_1 = U_4(\mathbb{F}_2) > \gamma_2 = U_{4,2} > \gamma_3 = U_{4,3} > \gamma_4 = \lbrace I \rbrace$, of orders $64, 8, 2, 1$;
- *upper central series*: $Z_0 = \lbrace I \rbrace < Z_1 = U_{4,3} < Z_2 = U_{4,2} < Z_3 = U_4(\mathbb{F}_2)$, the same chain read upwards;
- *derived series*: $U_4(\mathbb{F}_2) > U_{4,2} > [U_{4,2}, U_{4,2}] = U_{4,4} = \lbrace I \rbrace$, of orders $64, 8, 1$ ([[grp.linear.triangular-group-solvable]]).

So the class is $3$ and the derived length is $2$: a group can be far from abelian in the sense of the central series while two steps of the derived series kill it. The subgroup $U_{4,2}$ is $C_2 \times C_2 \times C_2$: it is abelian, and for $x = I + A$ with $A \in \mathcal{N}_2$, $x^2 = I + 2A + A^2 = I + A^2$ with $A^2 \in \mathcal{N}_4 = 0$. The exponent of $U_4(\mathbb{F}_2)$ is $4$, the least power of $2$ that is at least $4$ ([[grp.linear.orders-of-unipotent-matrices]]); it has $27$ elements of order $2$ and $36$ of order $4$ (Exercise 2).

<!-- unit: kind=example id=grp.linear.eg-orders-of-jordan-blocks check=attacked,script -->
**Example (two Jordan blocks).** Over $\mathbb{F}_2$ let $J_3 = I + N$ with $N = e_{12} + e_{23}$. Then $N^2 = e_{13} \ne 0$ and $N^3 = 0$, so by [[grp.linear.orders-of-unipotent-matrices]] $J_3^2 = I + N^2 = I + e_{13} \ne I$ and $J_3^4 = I + N^4 = I$: $J_3$ has order $4$. Over $\mathbb{F}_3$ let $J_5 = I + N$ with $N = e_{12} + e_{23} + e_{34} + e_{45}$. Then $N^3 = e_{14} + e_{25} \ne 0$ and $N^9 = 0$ (already $N^5 = 0$), so $J_5^3 = I + e_{14} + e_{25} \ne I$ and $J_5^9 = I$: $J_5$ has order $9$, the least power of $3$ that is at least $5$.

<!-- unit: kind=example id=grp.linear.eg-heisenberg-over-z check=attacked -->
**Example ($H(\mathbb{Z})$ and its two generators).** In $H(\mathbb{Z})$ let $x = (1, 0, 0)$ and $y = (0, 1, 0)$. Then $xy = (1, 1, 1)$ and $yx = (1, 1, 0)$, so $[x, y] = xy(yx)^{-1} = (0, 0, 1) = z$. More generally $x^m = (m, 0, 0)$ and $y^k = (0, k, 0)$, so by the commutator formula of [[grp.linear.heisenberg-group]] $[x^m, y^k] = (0, 0, mk) = z^{mk}$. The subgroup generated by $x$ and $y$ is all of $H(\mathbb{Z})$, by the normal form $x^a y^b z^c = (a, b, c + ab)$ of [[grp.linear.heisenberg-over-the-integers]]: a non-abelian group generated by two elements, in which every element is determined by three integers. By contrast, $\langle x, z \rangle = \lbrace (a, 0, c) \rbrace$ and $\langle y, z \rangle = \lbrace (0, b, c) \rbrace$ are abelian, each isomorphic to $\mathbb{Z}^2$.

<!-- unit: kind=example id=grp.linear.eg-unitriangular-over-q check=attacked -->
**Non-example (no finite subgroups in $U_n(\mathbb{Q})$).** Over $\mathbb{Q}$, or any field of characteristic $0$, the only element of finite order in $U_n(F)$ is $I$, by part 3 of [[grp.linear.orders-of-unipotent-matrices]]: every element is unipotent ([[grp.linear.unipotent-matrix]]). So $U_n(\mathbb{Q})$ is a nilpotent group of class $n - 1$ with no non-trivial finite subgroup, the opposite extreme from $U_n(\mathbb{F}_p)$, which is a finite $p$-group. The same holds in $H(\mathbb{Z}) \le U_3(\mathbb{Q})$.

<!-- unit: kind=false-statement id=grp.linear.false-heisenberg-over-f2-is-q8 check=attacked,script -->
**False: "the Heisenberg group over $\mathbb{F}_2$ is the quaternion group $Q_8$."**

*Why it is tempting.* $H(\mathbb{F}_2)$ and $Q_8$ are both non-abelian of order $8$, both have a centre of order $2$, and in both the quotient by the centre is $C_2 \times C_2$. For odd $p$, the Heisenberg group is the non-abelian group of order $p^3$ in which every element has order $p$, and $Q_8$ is often met as "the other" small non-abelian $2$-group.

*Witness.* $H(\mathbb{F}_2)$ has five elements of order $2$ ([[grp.linear.heisenberg-over-prime-fields]]); $Q_8$ has exactly one, $-1$ ([[grp.zoo.q8]]). An isomorphism would preserve the number of elements of order $2$. So $H(\mathbb{F}_2) \cong D_4 \not\cong Q_8$.

*Where the argument fails.* The centre and the quotient by it do not determine a group of order $8$. What separates the two is the squaring map: in $H(\mathbb{F}_2)$, $(a, b, c)^2 = (0, 0, ab)$, which is trivial on three of the four cosets of the centre, while in $Q_8$ every element outside the centre squares to $-1$.

<!-- unit: kind=false-statement id=grp.linear.false-unitriangular-has-exponent-p check=attacked -->
**False: "$U_n(\mathbb{F}_p)$ has exponent $p$" (for all $n \ge 2$).**

*Why it is tempting.* It holds for $n = 2$, where $U_2(\mathbb{F}_p) \cong (\mathbb{F}_p, +)$, and for $n = 3$ with $p$ odd, where it is the Heisenberg group. And the binomial theorem in characteristic $p$ seems to settle it: $(I + N)^p = I + N^p$.

*Witness.* $U_3(\mathbb{F}_2)$ contains $(1, 1, 0)$, of order $4$ (the pair at the start of the lesson). In general, for every $n > p$ the Jordan block $J_n$ has order the least power of $p$ that is at least $n$, which is at least $p^2$ ([[grp.linear.orders-of-unipotent-matrices]]); for instance $J_4$ over $\mathbb{F}_3$ has order $9$.

*Where the argument fails.* $(I + N)^p = I + N^p$ is correct, but $N^p = 0$ needs $p \ge n$: a strictly upper triangular $n \times n$ matrix can have $N^{n-1} \ne 0$. Exercise 8 is this argument, written out.

<!-- unit: kind=false-statement id=grp.linear.false-heisenberg-is-the-only-non-abelian-group-of-order-p-cubed check=attacked -->
**False: "every non-abelian group of order $p^3$ is a Heisenberg group $H(\mathbb{F}_p)$."**

*Why it is tempting.* $H(\mathbb{F}_p)$ is the first non-abelian group of order $p^3$ one writes down, and every non-abelian group of order $p^3$ shares its centre of order $p$ and its quotient $C_p \times C_p$ by the centre.

*Witness.* For $p$ odd, let $M$ be the set of maps $\mathbb{Z}/p^2 \to \mathbb{Z}/p^2$ of the form $x \mapsto ux + t$ with $u \equiv 1 \pmod p$. Composing two of them gives $x \mapsto uu'x + (ut' + t)$, and $uu' \equiv 1 \pmod p$, so $M$ is closed under composition; it is a group of order $p \cdot p^2 = p^3$ (there are $p$ choices of $u$ and $p^2$ of $t$, and each such map has an inverse of the same form). It is not abelian: $x \mapsto (1 + p)x$ followed by $x \mapsto x + 1$ is $x \mapsto (1+p)x + 1$, while the other order gives $x \mapsto (1 + p)x + (1 + p)$. And $x \mapsto x + 1$ has order $p^2$. Since every element of $H(\mathbb{F}_p)$ other than $e$ has order $p$, $M \not\cong H(\mathbb{F}_p)$. ($M$ is the semidirect product $C_{p^2} \rtimes C_p$.) For $p = 2$ the witness is $Q_8$, by [[grp.linear.false-heisenberg-over-f2-is-q8]].

*Where the argument fails.* The centre and the central quotient do not determine the group; the exponent does separate the two non-abelian groups of order $p^3$ for odd $p$ ([[grp.pgroups.order-p-cubed]]).

<!-- unit: kind=false-statement id=grp.linear.false-unipotent-matrices-have-finite-order check=attacked,script -->
**False: "a matrix all of whose eigenvalues are $1$ has finite order."**

*Why it is tempting.* Over a finite field it is true, since $GL_n(\mathbb{F}_q)$ is finite. And a diagonalisable matrix whose eigenvalues are roots of unity does have finite order.

*Witness.* Over $\mathbb{Q}$, $E_{12}(1)$ has characteristic polynomial $(t - 1)^2$, and $E_{12}(1)^k = E_{12}(k) \ne I$ for every $k \ge 1$.

*Where the argument fails.* The eigenvalues of $g^k$ are the $k$-th powers of those of $g$, so they are all $1$; but a matrix is not determined by its eigenvalues. Writing $g = I + N$, the part $N$ never dies out in characteristic $0$: part 3 of [[grp.linear.orders-of-unipotent-matrices]].

<!-- unit: kind=false-statement id=grp.linear.false-nilpotent-linear-groups-are-triangularisable check=attacked,script -->
**False: "a nilpotent subgroup of $GL_n(F)$ is conjugate in $GL_n(F)$ to a group of upper triangular matrices."**

*Why it is tempting.* [[grp.linear.p-subgroups-fix-a-vector]] says this for finite $p$-groups in characteristic $p$, and $U_n(F)$, the model nilpotent linear group, is triangular.

*Witness 1, over $F = \mathbb{F}_2$.* Let $g$ be the matrix with rows $(0, 1)$ and $(1, 1)$. Multiplying out, $g^2$ has rows $(1, 1)$, $(1, 0)$ and $g^3 = I$, so $\langle g \rangle$ is cyclic of order $3$, abelian and so nilpotent. A group of upper triangular matrices has $e_1$ as a common eigenvector, so if $h^{-1} \langle g \rangle h$ were upper triangular, $h e_1$ would be an eigenvector of $g$. But $g$ sends $(1, 0) \mapsto (0, 1) \mapsto (1, 1) \mapsto (1, 0)$, moving each of the three non-zero vectors of $\mathbb{F}_2^2$, and over $\mathbb{F}_2$ each line contains one non-zero vector. So $g$ has no eigenvector over $\mathbb{F}_2$. (Over $\mathbb{F}_4$ it has two, the characteristic polynomial $t^2 + t + 1$ having the roots $w$ and $w^2$, so the field matters.)

*Witness 2, over $F = \mathbb{C}$.* Let $i_0$ be the diagonal matrix with entries $i, -i$ and $j_0$ the matrix with rows $(0, 1)$, $(-1, 0)$. They satisfy $i_0^4 = I$, $i_0^2 = j_0^2 = -I$ and $j_0 i_0 j_0^{-1} = i_0^{-1}$, and generate a group of order $8$ with one element of order $2$, a copy of $Q_8$; it is nilpotent, since its centre $\lbrace \pm I \rbrace$ has abelian quotient of order $4$. A common eigenvector would be an eigenvector of $i_0$, whose eigenvalues $i, -i$ are distinct, so a multiple of $e_1$ or of $e_2$; but $j_0 e_1 = -e_2$ and $j_0 e_2 = e_1$.

*Where the argument fails.* In Proof A of [[grp.linear.p-subgroups-fix-a-vector]], the size of the finite set $W$ is a power of the characteristic of $F$, and the fixed-point congruence counts modulo the prime whose power is the order of the group. The two primes must be the same for the count to force a second fixed point. In Witness 1 the group has order $3$ and $|W|$ is a power of $2$; in Witness 2 the characteristic is $0$ and the $\mathbb{Z}$-span of an orbit is infinite.

<!-- unit: kind=false-statement id=grp.linear.false-derived-subgroup-of-triangular-always-unitriangular check=attacked,script -->
**False: "$B_n(F)' = U_n(F)$ for every field $F$" (the hypothesis $|F| > 2$ of part 3 of [[grp.linear.triangular-group-solvable]], dropped).**

*Why it is tempting.* $B_n(F)/U_n(F)$ is abelian, so $B_n(F)' \le U_n(F)$ always, and the commutators with diagonal matrices seem to produce every $E_{ij}(c)$.

*Witness.* Over $\mathbb{F}_2$ every invertible triangular matrix has $1$ on the diagonal, so $B_3(\mathbb{F}_2) = U_3(\mathbb{F}_2) = H(\mathbb{F}_2)$, of order $8$. Its derived subgroup is its centre $\lbrace (0, 0, c) \rbrace$, of order $2$ ([[grp.linear.heisenberg-group]]), not $U_3(\mathbb{F}_2)$. For $n = 2$, $B_2(\mathbb{F}_2) = U_2(\mathbb{F}_2)$ has order $2$ and trivial derived subgroup.

*Where the argument fails.* The proof needs $\lambda \in F$ with $\lambda \ne 0, 1$, to make $[t, E_{ij}(c)] = E_{ij}((\lambda - 1)c)$ non-trivial. In $\mathbb{F}_2$ there is none, and $T_n(\mathbb{F}_2) = \lbrace I \rbrace$: there are no diagonal matrices to commute with.

## Exercises

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $H(\mathbb{F}_5)$ let $x = (1, 2, 3)$ and $y = (4, 0, 1)$, in the notation $(a, b, c)$ for the matrix with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$.

(a) Compute $xy$, $yx$, $x^{-1}$, $[x, y]$, $x y x^{-1}$ and $x^3$, and find the order of $x$.
(b) Compute $x^{-1}$ and $[x, y]$ for the same triples in $H(\mathbb{Z})$.
(c) In $H(\mathbb{F}_3)$ compute $(1, 2, 0)^2$ and $(1, 2, 0)^3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $xy = (0, 2, 4)$, $yx = (0, 2, 2)$, $x^{-1} = (4, 3, 4)$, $[x, y] = (0, 0, 2)$, $xyx^{-1} = (4, 0, 3)$, $x^3 = (3, 1, 0)$; $x$ has order $5$. (b) $x^{-1} = (-1, -2, -1)$ and $[x, y] = (0, 0, -8)$. (c) $(2, 1, 2)$ and $(0, 0, 0)$.

(a) By the product rule of [[grp.linear.heisenberg-group]], $xy = (1 + 4,\ 2 + 0,\ 3 + 1 + 1 \cdot 0) = (0, 2, 4)$ and $yx = (4 + 1,\ 0 + 2,\ 1 + 3 + 4 \cdot 2) = (0, 2, 12) = (0, 2, 2)$. The inverse is $(-1, -2, -3 + 1 \cdot 2) = (4, 3, 4)$; as a check, $(1, 2, 3)(4, 3, 4) = (5, 5, 3 + 4 + 3) = (0, 0, 0)$. The commutator is $(0, 0, ab' - a'b) = (0, 0, 1 \cdot 0 - 4 \cdot 2) = (0, 0, -8) = (0, 0, 2)$, and indeed $(0, 0, 2)\, yx = (0, 2, 4) = xy$. Since $xyx^{-1}y^{-1} = [x, y]$, we get $x y x^{-1} = [x, y]\, y = (0, 0, 2)(4, 0, 1) = (4, 0, 3)$. By the power formula ([[grp.linear.heisenberg-over-prime-fields]]), $x^3 = (3, 6, 9 + 3 \cdot 1 \cdot 2) = (3, 1, 15) = (3, 1, 0)$. Since $5$ is odd, every non-identity element has order $5$.

(b) The same formulas over $\mathbb{Z}$: $x^{-1} = (-1, -2, -3 + 2) = (-1, -2, -1)$, and $[x, y] = (0, 0, -8)$, which reduces modulo $5$ to the answer of (a).

(c) $(1, 2, 0)^2 = (2, 4, 0 + 1 \cdot 1 \cdot 2) = (2, 1, 2)$ and $(1, 2, 0)^3 = (3, 6, 0 + 3 \cdot 2) = (0, 0, 0)$ in $\mathbb{F}_3$.

**Techniques.** None from the registry. Each answer applies the product rule, the inverse, the commutator formula or the power formula to the given triples.

**Where else.** The same formulas, with $c$ replaced by a central element, compute in every group of class $2$; see [[grp.pgroups.order-p-cubed]] and [[grp.zoo.heisenberg-p]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** Find how many elements of each order there are in

(a) $U_3(\mathbb{Z}/4)$, the $3 \times 3$ upper unitriangular matrices with entries in $\mathbb{Z}/4$;
(b) $U_4(\mathbb{F}_2)$.

<details>
<summary>Solution</summary>

**Answer.** (a) Of the $64$ elements: $1$ of order $1$, $7$ of order $2$, $40$ of order $4$ and $16$ of order $8$. (b) Of the $64$ elements: $1$ of order $1$, $27$ of order $2$ and $36$ of order $4$.

(a) $U_3(\mathbb{Z}/4) = H(\mathbb{Z}/4)$, and the power formula of [[grp.linear.heisenberg-over-prime-fields]] holds over any commutative ring. For $g = (a, b, c)$:

$$g^2 = (2a,\ 2b,\ 2c + ab), \qquad g^4 = (0,\ 0,\ 4c + 6ab) = (0, 0, 2ab), \qquad g^8 = (0,\ 0,\ 8c + 28ab) = (0, 0, 0) .$$

So every order divides $8$. The order is $8$ exactly when $g^4 \ne e$, that is $2ab \not\equiv 0 \pmod 4$, that is $a$ and $b$ both odd: $2 \cdot 2 \cdot 4 = 16$ elements. The order divides $2$ exactly when $2a = 2b = 0$ and $2c + ab = 0$: then $a, b \in \lbrace 0, 2 \rbrace$, so $ab \equiv 0 \pmod 4$ and $2c = 0$, so $c \in \lbrace 0, 2 \rbrace$; that is $8$ elements, the identity and $7$ of order $2$. The remaining $64 - 16 - 8 = 40$ have order $4$.

(b) By [[grp.linear.orders-of-unipotent-matrices]], $g = I + N \in U_4(\mathbb{F}_2)$ has order dividing $4$, and order at most $2$ exactly when $N^2 = 0$. Write $n_{ij}$ for the entries of $N$. Then $N^2$ has entries $n_{12}n_{23}$ in place $(1, 3)$, $n_{23}n_{34}$ in place $(2, 4)$ and $n_{12}n_{24} + n_{13}n_{34}$ in place $(1, 4)$, and zeros elsewhere. The entry $n_{14}$ is free (two choices). If $n_{23} = 1$, then $n_{12} = n_{34} = 0$, the third condition holds, and $n_{13}, n_{24}$ are free: $4$ choices. If $n_{23} = 0$, the condition is $n_{12}n_{24} = n_{13}n_{34}$: each product is $0$ for $3$ of the $4$ choices of its two entries and $1$ for one, so there are $3 \cdot 3 + 1 \cdot 1 = 10$ choices. In all, $2 \cdot (4 + 10) = 28$ matrices with $N^2 = 0$: the identity and $27$ elements of order $2$. The other $36$ have order $4$.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** The same expansion gives the orders of transvections ([[grp.linear.transvection]]) and of the units $1 + p\,k$ modulo $p^2$ ([[grp.zoo.units-mod-n]]). Exercise 12 counts the elements of order $p$ in $U_3(\mathbb{F}_p)$ and $U_4(\mathbb{F}_p)$ for $p = 2, 3, 5$, and in general when $n \le p$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.03 form=true-false marking=rule level=2 check=attacked -->
**Exercise 3.** True or false? Give a proof or a witness for each.

(a) For every $n \ge 2$ and every prime power $q$, $U_n(\mathbb{F}_q)$ is a normal subgroup of $GL_n(\mathbb{F}_q)$.
(b) If $q$ is a power of the prime $p$, then $U_n(\mathbb{F}_q)$ is exactly the set of elements of $B_n(\mathbb{F}_q)$ whose order is a power of $p$.
(c) For every field $F$, every element of the derived subgroup of $H(F)$ is a single commutator $[g, h]$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True.

(a) Let $u = E_{12}(1)$ and $l = E_{21}(1)$, both in $GL_n(\mathbb{F}_q)$. For $n = 2$, multiplying out, $l u l^{-1}$ has rows $(0, 1)$ and $(-1, 2)$, which is not upper triangular, although $u \in U_2(\mathbb{F}_q)$. For $n \ge 3$, the same matrices placed in the top left corner, with $1$ on the rest of the diagonal, give the same entry $-1$ in place $(2, 1)$. So $U_n(\mathbb{F}_q)$ is not normal. (Its normaliser is exactly $B_n(\mathbb{F}_q)$, by [[x.grp.linear.gl-and-sl.16]].)

(b) Every element of $U_n(\mathbb{F}_q)$ has order dividing $|U_n(\mathbb{F}_q)| = q^{n(n-1)/2}$, a power of $p$, by Lagrange's theorem. Conversely let $b \in B_n(\mathbb{F}_q)$ have order $p^k$. The map sending a triangular matrix to its diagonal entries is a homomorphism with kernel $U_n(\mathbb{F}_q)$ ([[grp.linear.unitriangular-normal-in-triangular]]), so each diagonal entry $t_i$ of $b$ satisfies $t_i^{p^k} = 1$ in $\mathbb{F}_q^\ast$. The order of $t_i$ divides $p^k$ and also $|\mathbb{F}_q^\ast| = q - 1$, which is prime to $p$. So $t_i = 1$ for every $i$, and $b \in U_n(\mathbb{F}_q)$.

(c) By [[grp.linear.heisenberg-group]] the derived subgroup is $\lbrace (0, 0, c) \rbrace$, and $(0, 0, c) = [(1, 0, 0), (0, c, 0)]$, since $1 \cdot c - 0 \cdot 0 = c$. In a general group the derived subgroup is generated by commutators, and a product of commutators need not be one; here no products are needed.

**Techniques.** None from the registry. Part (a) is settled by one conjugation, part (b) by comparing two orders that are coprime, part (c) by the commutator formula.

**Where else.** Part (b) is the reason $U_n(\mathbb{F}_q)$ is the unique Sylow $p$-subgroup of $B_n(\mathbb{F}_q)$, used for [[grp.linear.borel-subgroup]]. Part (a) and its sharper form in [[x.grp.linear.gl-and-sl.16]] count the Sylow $p$-subgroups of $GL_n(\mathbb{F}_q)$ as complete flags.

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.04 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 4.** Let $q$ be a prime power.

(a) Find the largest order of an abelian subgroup of $U_3(\mathbb{F}_q)$, give an abelian subgroup of that order, and find how many abelian subgroups of that order there are.
(b) Find an abelian subgroup of $U_4(\mathbb{F}_q)$ of order $q^4$.

The rule-marked answers in (a) are the largest order of an abelian subgroup and the number of abelian subgroups of that order. For the subgroups asked for, any correct one is accepted; it is checked by testing that it is a subgroup, that it is abelian and that it has the stated order.

<details>
<summary>Solution</summary>

**Answer.** (a) The largest order is $q^2$, attained for example by $\lbrace (a, 0, c) \rbrace$. There are exactly $q + 1$ abelian subgroups of order $q^2$, the preimages of the $q + 1$ lines through $0$ in $\mathbb{F}_q^2$ under $(a, b, c) \mapsto (a, b)$, and none of larger order. (b) The matrices $\begin{pmatrix} I_2 & X \\ 0 & I_2 \end{pmatrix}$ with $X$ any $2 \times 2$ matrix over $\mathbb{F}_q$.

(a) Write $\pi(a, b, c) = (a, b)$ and $Z = \lbrace (0, 0, c) \rbrace$, the kernel of $\pi$ and the centre ([[grp.linear.heisenberg-group]]). The commutator of $g$ and $h$ is $(0, 0, \det(\pi g, \pi h))$, where $\det(v, w)$ is the determinant of the matrix with columns $v, w$. So $g$ and $h$ commute exactly when $\pi g$ and $\pi h$ are linearly dependent.

Let $S$ be an abelian subgroup. Then $SZ$ is an abelian subgroup too, since $Z$ is central, and it contains the kernel $Z$ of $\pi$, so it is the full preimage of $L = \pi(SZ)$, and $|SZ| = q\, |L|$. Any two vectors of $L$ are linearly dependent. If $L \ne 0$, fix $u \ne 0$ in $L$; every $w \in L$ is a multiple of $u$, so $L$ lies in the line $\mathbb{F}_q u$ and $|L| \le q$. So $|S| \le |SZ| \le q^2$. If $|S| = q^2$, then $S = SZ$ is the preimage of a line. Conversely the preimage of a line through $0$ is a subgroup of order $q \cdot q = q^2$, and it is abelian since any two of its elements have dependent images. Different lines have different preimages. The lines through $0$ in $\mathbb{F}_q^2$ are the $(q^2 - 1)/(q - 1) = q + 1$ points of the projective line. Taking the line spanned by $(1, 0)$ gives $\lbrace (a, 0, c) \rbrace$.

(b) In block form, $\begin{pmatrix} I & X \\ 0 & I \end{pmatrix}\begin{pmatrix} I & Y \\ 0 & I \end{pmatrix} = \begin{pmatrix} I & X + Y \\ 0 & I \end{pmatrix}$, so these matrices form an abelian subgroup isomorphic to the additive group of $2 \times 2$ matrices, of order $q^4$. They are the elements of $U_4(\mathbb{F}_q)$ with zero entries in places $(1, 2)$ and $(3, 4)$.

**Techniques.** [[tech.lift-from-a-quotient]].

**Where else.** The same bound by a pairing on the quotient by the centre classifies the maximal abelian subgroups of extraspecial groups ([[grp.extensions.central-extension]]). The $q + 1$ lines are the points of the projective line, on which $GL_2(\mathbb{F}_q)$ acts in [[grp.linear.projective-line-action]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.05 form=compute marking=rule level=1 check=attacked -->
**Exercise 5.** Write down the derived series of $B_2(\mathbb{F}_q)$ and of $B_3(\mathbb{F}_q)$ for $q > 2$, with the order of each term, and the derived series of $B_3(\mathbb{F}_2)$. What is the derived length in each case?

<details>
<summary>Solution</summary>

**Answer.** $B_2(\mathbb{F}_q) > U_2(\mathbb{F}_q) > \lbrace I \rbrace$, of orders $q(q-1)^2, q, 1$: derived length $2$. $B_3(\mathbb{F}_q) > U_3(\mathbb{F}_q) > U_{3,2} > \lbrace I \rbrace$, of orders $q^3(q-1)^3, q^3, q, 1$: derived length $3$. $B_3(\mathbb{F}_2) > U_{3,2} > \lbrace I \rbrace$, of orders $8, 2, 1$: derived length $2$.

For $q > 2$, $B_n(\mathbb{F}_q)' = U_n(\mathbb{F}_q)$ and $U_n(\mathbb{F}_q)^{(d)} = U_{n,2^d}$ by [[grp.linear.triangular-group-solvable]]. For $n = 2$: $U_2(\mathbb{F}_q)' = U_{2,2} = \lbrace I \rbrace$. For $n = 3$: $U_3(\mathbb{F}_q)' = U_{3,2}$, the centre $\lbrace I + c\, e_{13} \rbrace$, and $U_{3,4} = \lbrace I \rbrace$. The orders: $|B_n(\mathbb{F}_q)| = (q-1)^n q^{n(n-1)/2}$ ($n$ non-zero diagonal entries, any entries above), and $|U_{n,k}(\mathbb{F}_q)|$ from part 4 of [[grp.linear.superdiagonal-filtration]]. Over $\mathbb{F}_2$, $B_3(\mathbb{F}_2) = U_3(\mathbb{F}_2)$, whose derived subgroup is $U_{3,2}$, of order $2$ ([[grp.linear.false-derived-subgroup-of-triangular-always-unitriangular]]).

**Techniques.** None from the registry. The answers are read off the theorem on $B_n(F)$ and the orders of the levels.

**Where else.** The derived series of a Borel subgroup reappears in [[grp.linear.borel-subgroup]], and $B_2(\mathbb{F}_q)$ is the stabiliser of a point of the projective line in [[grp.linear.stabilisers-on-the-line]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** How many conjugacy classes does $U_3(\mathbb{F}_q)$ have? Give the size of each.

<details>
<summary>Solution</summary>

**Answer.** $q^2 + q - 1$ classes: $q$ of size $1$ and $q^2 - 1$ of size $q$.

Let $x = (a, b, c)$ and $g = (a', b', c')$. Since $[g, x] = g x g^{-1} x^{-1}$, the conjugate $g x g^{-1}$ is $[g, x]\, x = (0, 0, a'b - ab')(a, b, c) = (a, b, c + a'b - ab')$, by [[grp.linear.heisenberg-group]]. If $(a, b) = (0, 0)$ the class of $x$ is $\lbrace x \rbrace$: these are the $q$ central elements. If $(a, b) \ne (0, 0)$, the value $d = a'b - ab'$ runs over all of $\mathbb{F}_q$ as $g$ varies (if $b \ne 0$ take $b' = 0$ and $a' = d/b$; if $a \ne 0$ take $a' = 0$ and $b' = -d/a$), so the class of $x$ is $\lbrace (a, b, c + d) : d \in \mathbb{F}_q \rbrace$, of size $q$. The $q^3 - q$ non-central elements fall into $(q^3 - q)/q = q^2 - 1$ classes. In total $q + q^2 - 1$. As a check, $q \cdot 1 + (q^2 - 1)\, q = q^3$.

**Techniques.** [[tech.act-by-conjugation-on-elements]].

**Where else.** The classes of a group are counted the same way in [[grp.actions.class-equation]]; for $q = 2$ this gives the $5$ classes of $D_4$ ([[grp.zoo.d4]]). The conjugacy classes of $GL_2(\mathbb{F}_q)$ are counted in [[grp.linear.conjugacy-classes-of-gl2]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.07 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 7.** Find the least $n$ such that $U_n(\mathbb{F}_2)$ has a subgroup isomorphic to $C_4$, and the least $n$ such that it has a subgroup isomorphic to $Q_8$. In each case give explicit matrices.

The rule-marked answers are the two values of $n$. For the matrices, any correct choice is accepted; it is checked by whether the subgroup they generate is isomorphic to $C_4$ or to $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** $C_4$: $n = 3$, generated by $(1, 1, 0)$, the matrix with rows $(1, 1, 0)$, $(0, 1, 1)$, $(0, 0, 1)$. $Q_8$: $n = 4$, generated by

$$i = I + e_{13} + e_{34}, \qquad j = I + e_{12} + e_{24} + e_{34} .$$

*$C_4$.* $U_1(\mathbb{F}_2)$ and $U_2(\mathbb{F}_2)$ have orders $1$ and $2$, too small. In $U_3(\mathbb{F}_2)$ the element $(1, 1, 0)$ has order $4$ ([[grp.linear.heisenberg-over-prime-fields]]).

*$Q_8$ is not in $U_3(\mathbb{F}_2)$.* $U_3(\mathbb{F}_2)$ has order $8$, so its only subgroup of order $8$ is itself, and it has five elements of order $2$ while $Q_8$ has one.

*$Q_8$ in $U_4(\mathbb{F}_2)$.* Write $i = I + N$, $j = I + M$ with $N = e_{13} + e_{34}$ and $M = e_{12} + e_{24} + e_{34}$, and $z = I + e_{14}$, which is central in $U_4(\mathbb{F}_2)$ by [[grp.linear.unitriangular-group]] and has $z^2 = I$. Using $e_{ab}e_{bc} = e_{ac}$ and $e_{ab}e_{cd} = 0$ for $b \ne c$: $N^2 = e_{14}$ and $M^2 = e_{14}$, so over $\mathbb{F}_2$, $i^2 = I + N^2 = z$ and $j^2 = z$. Next $NM = e_{14}$ and $MN = 0$, so

$$ij = I + N + M + NM = I + e_{12} + e_{13} + e_{24} + e_{14}, \qquad ji = I + e_{12} + e_{13} + e_{24}$$

(the two copies of $e_{34}$ cancel), and $ij = z\, ji$. Hence $ji = z\, ij$ (as $z^2 = I$ and $z$ is central), and $j i j^{-1} = z\, i = i^3 = i^{-1}$, using $i^2 = z$ and $i^4 = z^2 = I$. So $i^4 = I$, $i^2 = j^2$ and $jij^{-1} = i^{-1}$: the relations of $Q_8$ hold. By von Dyck's theorem ([[grp.free.von-dyck]]) there is a homomorphism from $Q_8$ onto $\langle i, j \rangle$. The subgroup $\langle i \rangle = \lbrace I, i, z, zi \rbrace$ has order $4$ (as $z \ne I$), and $j \notin \langle i \rangle$, because $j$ has entry $1$ in place $(1, 2)$ and the four elements of $\langle i \rangle$ have $0$ there. So $\langle i, j \rangle$ has order greater than $4$, since it contains $\langle i \rangle$ and $j$; it has order at most $8$, since it is the image of $Q_8$; and its order is divisible by $4$, by Lagrange's theorem ([[grp.cosets.lagrange]]) applied to its subgroup $\langle i \rangle$. The only such order is $8$, so the homomorphism from $Q_8$ onto $\langle i, j \rangle$ is a surjection between two sets of $8$ elements, hence a bijection.

*How the matrices can be found.* An element of order $4$ in $U_4(\mathbb{F}_2)$ is $I + N$ with $N^2 \ne 0$. Look for two of them with the same square $z = I + e_{14}$ whose leading parts $N, M$ satisfy $NM - MN = e_{14}$, so that they commute only up to $z$.

**Techniques.** [[tech.realise-inside-a-concrete-group]], [[tech.define-on-generators-and-check-relations]], [[tech.distinguish-by-an-invariant]].

**Where else.** By [[grp.linear.p-subgroups-fix-a-vector]] every group of order $8$ lies in $U_8(\mathbb{F}_2)$, so $n \le 8$ was known in advance; the regular representation is rarely the smallest. $Q_8$ inside $SL_2(\mathbb{F}_3)$ is in [[grp.zoo.sl2-f3]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims to prove that $U_n(\mathbb{F}_p)$ has exponent $p$ for every $n \ge 2$. Exactly one step is wrong. Which, and why?

> (1) Let $g \in U_n(\mathbb{F}_p)$ and $N = g - I$, a strictly upper triangular matrix.
> (2) The matrices $I$ and $N$ commute, so $(I + N)^p = \sum_{i=0}^{p} \binom{p}{i} N^i$.
> (3) For $0 < i < p$ the prime $p$ divides $\binom{p}{i}$, so in characteristic $p$ these terms vanish and $g^p = I + N^p$.
> (4) A strictly upper triangular matrix is nilpotent, so $N^p = 0$.
> (5) Hence $g^p = I$ for every $g$, and $U_n(\mathbb{F}_p)$ has exponent $p$, since $E_{12}(1)$ has order exactly $p$.

<details>
<summary>Solution</summary>

**Answer.** Step (4).

A strictly upper triangular $n \times n$ matrix is nilpotent with $N^n = 0$, but $N^p$ need not vanish when $p < n$. For $p = 2$ and $n = 3$, $N = e_{12} + e_{23}$ has $N^2 = e_{13} \ne 0$, so by step (3) $g^2 = I + e_{13} \ne I$, and $g = I + N$ is a witness: it has order $4$, since $g^4 = I + N^4 = I$ by step (3) applied to $g^2$. Steps (2) and (3) are correct ([[grp.linear.orders-of-unipotent-matrices]]), and step (5) follows from (4). The argument does prove the statement when $n \le p$, because then $N^p$ is a product of at least $n$ factors from $\mathcal{N}_1$ and lies in $\mathcal{N}_n = 0$.

**Techniques.** None from the registry. The flawed step is found by testing the smallest case where $n > p$. The binomial expansion is made in steps (2) and (3) of the argument, which are correct; the solution makes no expansion of its own, and takes $g^2 = I + N^2$ in the witness from step (3).

**Where else.** The same confusion between "nilpotent" and "nilpotent of a given index" is behind [[grp.linear.false-unitriangular-has-exponent-p]]; the correct exponent is in [[x.grp.linear.gl-and-sl.15]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.09 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $x = I + A \in U_{n,i}$ and $y = I + B \in U_{n,j}$. The lines below, once put in order, prove that $[x, y] \in U_{n,i+j}$ and that $[x, y] - I$ agrees with $AB - BA$ up to a matrix in $\mathcal{N}_{i+j+1}$. Two lines do not belong. Give the order of the lines that do.

> (A) Substituting, $[x, y] - I = (AB - BA)(I + C) = (AB - BA) + (AB - BA)C$.
> (B) In the product of line (D), write $x^{-1}y^{-1} = I + C$; here $C$ is strictly upper triangular, since $x^{-1}y^{-1} \in U_n(F)$.
> (C) Expanding, $xy - yx = (I + A)(I + B) - (I + B)(I + A) = AB - BA$.
> (D) Multiplying the difference of line (C) on the right by $x^{-1}y^{-1}$ gives $xyx^{-1}y^{-1} - yxx^{-1}y^{-1} = [x, y] - I$.
> (E) Since levels multiply, the first term of line (A) lies in $\mathcal{N}_{i+j}$ and the second in $\mathcal{N}_{i+j+1}$.
> (F) From line (E), $[x, y] - I \in \mathcal{N}_{i+j}$, so $[x, y] \in U_{n,i+j}$, and $[x, y] - I \equiv AB - BA$ modulo $\mathcal{N}_{i+j+1}$.
> (G) Since $A$ and $B$ are both strictly upper triangular, they commute, so $AB - BA = 0$.
> (H) Therefore $[x, y] = I + (AB - BA)$ exactly.

<details>
<summary>Solution</summary>

**Answer.** C, D, B, A, E, F. Lines G and H do not belong.

Line C computes the difference that line D refers to; line B names the product that appears in line D; line A substitutes B into D; line E applies part 1 of [[grp.linear.superdiagonal-filtration]] to the two terms of A (with $C \in \mathcal{N}_1$); line F draws the conclusion. Line G is false: $e_{12}$ and $e_{23}$ are strictly upper triangular, and $e_{12}e_{23} = e_{13} \ne 0 = e_{23}e_{12}$. Line H is false in general: for $n = 4$, $x = E_{12}(1)$ and $y = E_{23}(1)E_{34}(1)$ we have $A = e_{12}$, $B = e_{23} + e_{34} + e_{24}$ and $AB - BA = e_{13} + e_{14}$, but $[x, y] = E_{13}(1)$, since $x$ commutes with $E_{34}(1)$ and $[E_{12}(1), E_{23}(1)] = E_{13}(1)$; the term $(AB - BA)C = -e_{14}$ is not zero. This is Step 1 of Proof A of [[grp.linear.unitriangular-group]].

**Techniques.** None from the registry. The lines are ordered by following which line each one refers to.

**Where else.** The leading term of a commutator is the bracket $AB - BA$ in every group of the form $I + (\text{nilpotent})$; the same computation for $GL_n$ close to $I$ over the real numbers relates commutators of matrices to brackets of matrices. Within this library the computation is used again, through statement 1 of [[grp.linear.unitriangular-group]], in [[grp.linear.triangular-group-solvable]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.10 form=compute marking=rule level=3 check=attacked -->
**Exercise 10.** In $H(\mathbb{Z})$ let $x = (1, 0, 0)$ and $y = (0, 1, 0)$, and fix an integer $m \ge 2$. Let $K$ be the subgroup generated by $x^m$ and $y^m$, and $L$ the kernel of reduction modulo $m$, $H(\mathbb{Z}) \to H(\mathbb{Z}/m)$.

(a) Describe the elements of $K$.
(b) Is $K = L$? If not, how many left cosets of $K$ does $L$ contain?
(c) Is $K$ normal in $H(\mathbb{Z})$?

<details>
<summary>Solution</summary>

**Answer.** (a) $K = \lbrace (ma, mb, c) : a, b \in \mathbb{Z},\ m^2 \mid c \rbrace$. (b) No; $K \le L$ and $L$ is the union of $m$ left cosets of $K$. (c) No.

(a) Put $X = x^m = (m, 0, 0)$ and $Y = y^m = (0, m, 0)$. By the commutator formula of [[grp.linear.heisenberg-group]], $W = [X, Y] = (0, 0, m^2)$, which is central. The argument for the normal form in [[grp.linear.heisenberg-over-the-integers]] used only that $[x, y]$ is central, so it applies to $X, Y, W$: the set of products $X^a Y^b W^c$ contains the identity and is closed under multiplication on the right by $X^{\pm 1}$ and $Y^{\pm 1}$, so it is all of $K$. By the product rule,

$$X^a Y^b W^c = (ma, 0, 0)(0, mb, 0)(0, 0, m^2 c) = (ma,\ mb,\ m^2(ab + c)) .$$

As $c$ runs over $\mathbb{Z}$, so does $ab + c$. So $K$ is the set of $(ma, mb, c)$ with $m^2 \mid c$.

(b) $L = \lbrace (ma, mb, mc) \rbrace$, by part 4 of [[grp.linear.heisenberg-over-the-integers]]. So $K \le L$, and $(0, 0, m) \in L \setminus K$. For $t \in \mathbb{Z}$ the element $(0, 0, mt)$ is central, and $(0, 0, mt) K = \lbrace (ma, mb, mt + m^2 e) \rbrace$. These cosets depend only on $t$ modulo $m$, are different for different $t$ modulo $m$, and together cover $L$. So there are $m$ of them.

(c) $y X y^{-1} = [y, X]\, X = (0, 0, 0 \cdot 0 - m \cdot 1)(m, 0, 0) = (m, 0, -m)$, whose third entry is not divisible by $m^2$. So $yXy^{-1} \notin K$.

So the subgroup generated by the $m$-th powers of the generators is smaller than the kernel of reduction modulo $m$, and is not even normal: in a non-abelian group, "take $m$-th powers of the generators" and "reduce modulo $m$" are different operations.

**Techniques.** [[tech.rewrite-to-a-normal-form]], [[tech.compute-with-central-commutators]].

**Where else.** The kernels of reduction maps are the congruence subgroups that also appear for $SL_2(\mathbb{Z})$ in [[grp.linear.sl2-over-the-integers]]. Rewriting to a normal form to identify a subgroup is the method of [[grp.free.presentation]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.11 form=prove marking=judged level=4 check=attacked -->
**Exercise 11.** Let $p$ be a prime, $H = H(\mathbb{F}_p)$ and $Z = Z(H)$.

(a) Show that every automorphism $\varphi$ of $H$ induces an invertible linear map $\bar\varphi$ of $H/Z \cong \mathbb{F}_p^2$, and that $\varphi \mapsto \bar\varphi$ is a homomorphism $\mathrm{Aut}(H) \to GL_2(\mathbb{F}_p)$.
(b) Show that its kernel is the group of inner automorphisms, of order $p^2$.
(c) For $p$ odd, show that the homomorphism is onto, and find $|\mathrm{Aut}(H(\mathbb{F}_p))|$.
(d) For $p = 2$, show that it is not onto, and find $|\mathrm{Aut}(H(\mathbb{F}_2))|$.

<details>
<summary>Solution</summary>

Let $x = (1, 0, 0)$, $y = (0, 1, 0)$, $z = (0, 0, 1) = [x, y]$. By the product rule, $x^a = (a, 0, 0)$, $y^b = (0, b, 0)$, $z^c = (0, 0, c)$, and $(a, b, c) = x^a y^b z^{c - ab}$; so $x$ and $y$ generate $H$.

(a) An automorphism carries elements that commute with everything to elements that commute with everything, so $\varphi(Z) = Z$, and $\bar\varphi(gZ) = \varphi(g)Z$ is a well-defined automorphism of $H/Z$, with inverse $\overline{\varphi^{-1}}$. By [[grp.linear.heisenberg-group]], $(a, b, c)Z \mapsto (a, b)$ identifies $H/Z$ with $(\mathbb{F}_p^2, +)$. An additive bijection $f$ of $\mathbb{F}_p^2$ is linear over $\mathbb{F}_p$: every scalar is $k \cdot 1$ for an integer $k \ge 0$, and $f(kv) = f(v + \cdots + v) = kf(v)$. So $\bar\varphi \in GL_2(\mathbb{F}_p)$, and $\overline{\varphi\psi} = \bar\varphi\bar\psi$ because both send $gZ$ to $\varphi(\psi(g))Z$.

(b) For $h \in H$, conjugation by $h$ sends $g$ to $hgh^{-1} = [h, g]\, g \in Zg = gZ$, so every inner automorphism is in the kernel. By [[grp.homs.inner-automorphisms]] the inner automorphisms form a group isomorphic to $H/Z$, of order $p^2$. Conversely, an automorphism $\varphi$ in the kernel has $\varphi(x) \in xZ$ and $\varphi(y) \in yZ$, so there are at most $p \cdot p$ choices for the pair $(\varphi(x), \varphi(y))$; and $\varphi$ is determined by this pair, since $x$ and $y$ generate $H$. So the kernel has at most $p^2$ elements, and it is the group of inner automorphisms.

(c) Let $p$ be odd, so $2$ is invertible in $\mathbb{F}_p$. Give each element new coordinates $(v, s)$ with $v = (a, b)$ and $s = c - \tfrac{1}{2}ab$. By the product rule the new coordinates of $(a, b, c)(a', b', c')$ are $v + v'$ and

$$c + c' + ab' - \tfrac{1}{2}(a + a')(b + b') = s + s' + \tfrac{1}{2}(ab' - a'b) = s + s' + \tfrac{1}{2}\det(v, v') .$$

For $M \in GL_2(\mathbb{F}_p)$ define $\varphi_M(v, s) = (Mv,\ (\det M)\, s)$. Since $\det(Mv, Mv') = \det M \cdot \det(v, v')$ (the matrix with columns $Mv, Mv'$ is $M$ times the matrix with columns $v, v'$), both $\varphi_M$ of a product and the product of the $\varphi_M$'s have coordinates $M(v + v')$ and $\det M\,(s + s' + \tfrac{1}{2}\det(v, v'))$. So $\varphi_M$ is a homomorphism; it is a bijection with inverse $\varphi_{M^{-1}}$; and $\bar\varphi_M = M$. So the homomorphism of (a) is onto. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) its image is isomorphic to $\mathrm{Aut}(H)$ modulo its kernel, and by Lagrange's theorem ([[grp.cosets.lagrange]]) the order of $\mathrm{Aut}(H)$ is the order of the kernel times the order of the image:

$$|\mathrm{Aut}(H(\mathbb{F}_p))| = p^2 \cdot |GL_2(\mathbb{F}_p)| = p^2 (p^2 - 1)(p^2 - p) = p^3 (p - 1)^2 (p + 1) .$$

For $p = 3$ this is $432$.

(d) Let $p = 2$. The elements of order $4$ are $(1, 1, 0)$ and $(1, 1, 1)$ ([[grp.linear.heisenberg-over-prime-fields]]), both with image $(1, 1)$ in $\mathbb{F}_2^2$. An automorphism permutes the elements of order $4$, so $\bar\varphi$ fixes $(1, 1)$. The matrix with rows $(1, 1)$, $(0, 1)$ sends $(1, 1)$ to $(0, 1)$, so it is not in the image. The elements of $GL_2(\mathbb{F}_2)$ fixing $(1, 1)$ are the identity and the swap of coordinates, and the swap is reached: $\psi(a, b, c) = (b, a, c + ab)$ is a homomorphism, since the third coordinates of $\psi(gh)$ and $\psi(g)\psi(h)$ differ by $2ab' = 0$, and it is a bijection inducing the swap. So the image has order $2$, and, as in (c), $|\mathrm{Aut}(H(\mathbb{F}_2))|$ is the order $4$ of the kernel times the order $2$ of the image: $4 \cdot 2 = 8$. The construction of (c) breaks down because it divides by $2$.

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.check-on-generators]].

**Where else.** Automorphisms of a group act on its quotient by the centre, here a vector space; the same reduction to linear algebra gives $\mathrm{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$ in [[grp.linear.aut-of-elementary-abelian]]. For $p$ odd, the coordinates $(v, s)$ make the product depend on $\det$ alone, which is why $SL_2(\mathbb{F}_p)$ acts on $H(\mathbb{F}_p)$ fixing the centre pointwise; for $p = 2$ these coordinates do not exist, and by (d) only a subgroup of order $2$ of $SL_2(\mathbb{F}_2) = GL_2(\mathbb{F}_2)$ is induced.

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.12 form=explore marking=judged level=3 check=attacked -->
**Exercise 12.** Count the elements of order $p$ in $U_3(\mathbb{F}_p)$ and in $U_4(\mathbb{F}_p)$ for $p = 2, 3, 5$, and compare each count with the order of the group. State conjectures about what you find, and prove them.

<details>
<summary>Solution</summary>

*Data.* By [[grp.linear.orders-of-unipotent-matrices]], $g = I + N$ has order dividing $p$ exactly when $N^p = 0$. For $n \le p$ this holds for every $g$, by part 2 of that theorem; in the table that covers every entry except $U_3(\mathbb{F}_2)$, $U_4(\mathbb{F}_2)$ and $U_4(\mathbb{F}_3)$, which are found below. The counts of elements of order $p$, with the order of the group:

| | $p = 2$ | $p = 3$ | $p = 5$ |
|---|---|---|---|
| $U_3(\mathbb{F}_p)$, order $p^3$ | $5$ of $8$ | $26$ of $27$ | $124$ of $125$ |
| $U_4(\mathbb{F}_p)$, order $p^6$ | $27$ of $64$ | $512$ of $729$ | $15624$ of $15625$ |

The entries for $U_3(\mathbb{F}_2)$ and $U_4(\mathbb{F}_2)$ are found in the pair at the start of the lesson and in Exercise 2. For $U_4(\mathbb{F}_3)$: $N^3$ is a product of three matrices in $\mathcal{N}_1$, so it is zero outside place $(1, 4)$, where its entry is $n_{12}n_{23}n_{34}$. So $N^3 \ne 0$ exactly when all three superdiagonal entries are non-zero: $2^3 \cdot 3^3 = 216$ matrices, of order $9$. The other $729 - 216 = 513$ satisfy $g^3 = I$, and $512$ of them have order $3$.

*Conjecture 1.* If $n \le p$, all $p^{n(n-1)/2} - 1$ non-identity elements have order $p$. This is part 2 of [[grp.linear.orders-of-unipotent-matrices]].

*Conjecture 2.* For $n = p + 1$ the elements of order $p^2$ are those with every superdiagonal entry non-zero, so there are $(p - 1)^p\, p^{(p+1)p/2 - p}$ of them. *Proof.* $N^p$ is a product of $p = n - 1$ matrices in $\mathcal{N}_1$, so it lies in $\mathcal{N}_{n-1}$ and is zero outside place $(1, n)$. Its entry there is a sum over chains $1 = l_0 < l_1 < \cdots < l_p = n$ of products of entries of $N$; with $p$ steps from $1$ to $p + 1$, every step is $1$, so the entry is $n_{12} n_{23} \cdots n_{p,p+1}$. It is non-zero exactly when all superdiagonal entries are; the other $(p+1)p/2 - p$ entries are free. For $p = 2$ this gives $2$, the elements of order $4$ in $U_3(\mathbb{F}_2)$ ($8$ elements less the $6$ with $g^2 = I$, as found in the pair), and for $p = 3$ it gives $216$, as found for $U_4(\mathbb{F}_3)$ under the table.

*Conjecture 3.* The number of $g$ with $g^p = I$ (the identity included) is divisible by $p$: $6$, $27$, $125$, $28$, $513$, $15625$. *Proof.* Let $X$ be the set of such $g$ in $U = U_n(\mathbb{F}_p)$, $n \ge 2$. If $g^p = I$ then $(hgh^{-1})^p = hg^ph^{-1} = I$, so $U$ acts on $X$ by conjugation. $U$ has order $p^{n(n-1)/2}$, a power of $p$, so by the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) $|X|$ is congruent modulo $p$ to the number of elements of $X$ fixed by every conjugation, that is, to the number of elements of $X$ that commute with all of $U$, the central elements of $U$ in $X$. The centre is $\lbrace I + a\, e_{1n} \rbrace$ ([[grp.linear.unitriangular-group]]), and each of its $p$ elements satisfies $(I + a\, e_{1n})^p = I + pa\, e_{1n} = I$, since $e_{1n}^2 = 0$. So $|X| \equiv p \equiv 0 \pmod p$.

*What else a reader might find.* Conjecture 3 is a case of a theorem of Frobenius: in a finite group $G$, the number of solutions of $g^m = e$ is divisible by $\gcd(m, |G|)$. The proportion of elements of order $p^2$ in $U_{p+1}(\mathbb{F}_p)$ is $((p-1)/p)^p$, which tends to $1/e$ as $p$ grows. And $513 = 27 \cdot 19$ is divisible by $27$, not only by $3$, which the argument above does not explain.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.count-fixed-points-mod-p]], [[tech.act-by-conjugation-on-elements]].

**Where else.** Counting a set closed under conjugation modulo $p$ by its central elements is how [[grp.actions.class-equation]] gives [[grp.pgroups.centre-nontrivial]], and how [[grp.actions.cauchy]] is proved.

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.13 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 13.** The following proof that two elements of $H(F)$ commute exactly when their images in $F^2$ are linearly dependent has one step missing. Supply it.

> (1) Let $g = (a, b, c)$ and $h = (a', b', c')$. By the product rule, $gh = (a + a',\ b + b',\ c + c' + ab')$ and $hg = (a + a',\ b + b',\ c + c' + a'b)$.
> (2) ...
> (3) The number $ab' - a'b$ is the determinant of the $2 \times 2$ matrix with columns $(a, b)$ and $(a', b')$, and a $2 \times 2$ determinant is zero exactly when its columns are linearly dependent.
> (4) So $g$ and $h$ commute exactly when $(a, b)$ and $(a', b')$ are linearly dependent.

<details>
<summary>Solution</summary>

**Answer.** (2) The first two entries of $gh$ and $hg$ agree, so $gh = hg$ exactly when the third entries agree, that is, when $ab' = a'b$, or $ab' - a'b = 0$.

With step (2), step (3) applies to the condition $ab' - a'b = 0$, and step (4) follows. The same computation shows that $[g, h] = (0, 0, ab' - a'b)$ depends only on the images of $g$ and $h$ in $F^2$, and is linear in each and changes sign when they are swapped: the commutator, read on $H(F)/Z \cong F^2$, is the determinant.

**Techniques.** None from the registry. The missing step compares two triples entry by entry.

**Where else.** That the commutator pairing on the quotient by the centre is a non-degenerate alternating form is the starting point of Exercise 4 and Exercise 11, and of the study of extraspecial groups through [[grp.extensions.central-extension]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $q$ be a power of the prime $p$, let $G$ be a subgroup of $GL_n(\mathbb{F}_q)$, and let $O$ be a normal subgroup of $G$ whose order is a power of $p$. Let $V^O$ be the set of vectors of $\mathbb{F}_q^n$ fixed by every element of $O$.

(a) Show that $V^O$ is a subspace other than $0$ and that every element of $G$ carries $V^O$ to itself.
(b) Deduce that if the only subspaces of $\mathbb{F}_q^n$ carried to themselves by every element of $G$ are $0$ and $\mathbb{F}_q^n$, then $G$ has no normal subgroup of order $p^k$ with $k \ge 1$.
(c) Find $V^O$ when $G = B_n(\mathbb{F}_q)$ and $O = U_n(\mathbb{F}_q)$.

<details>
<summary>Solution</summary>

(a) $V^O$ is the intersection of the kernels of the linear maps $g - I$ for $g \in O$, so it is a subspace. By part 1 of [[grp.linear.p-subgroups-fix-a-vector]], applied to the finite group $O$ of order a power of $p$ in characteristic $p$, it contains a non-zero vector. Let $g \in G$. Carry the definition of $V^O$ across conjugation by $g$: if $v$ is fixed by every element of $O$, then $gv$ is fixed by every element of $gOg^{-1}$, since $(gog^{-1})(gv) = g(ov) = gv$. So $g V^O \subseteq V^{gOg^{-1}}$. Since $O$ is normal in $G$, $gOg^{-1} = O$, so $gV^O \subseteq V^O$.

(b) If $O$ is a normal subgroup of $G$ of order a power of $p$, then $V^O$ is a non-zero subspace carried to itself by $G$, so by hypothesis $V^O = \mathbb{F}_q^n$: every element of $O$ fixes every vector, and $O = \lbrace I \rbrace$. So $|O| = p^0$.

(c) $V^O = \langle e_1 \rangle$. Every element of $U_n(\mathbb{F}_q)$ has first column $e_1$, so it fixes $e_1$. Conversely, if $v$ is fixed by every $E_{i,i+1}(1)$, then $E_{i,i+1}(1) v - v = v_{i+1}\, e_i = 0$, so $v_{i+1} = 0$ for $1 \le i \le n - 1$, and $v \in \langle e_1 \rangle$. Consistently with (a), $B_n(\mathbb{F}_q)$ carries $\langle e_1 \rangle$ to itself, and so for $n \ge 2$ does not satisfy the hypothesis of (b).

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The same move (a subspace or subgroup defined from a normal subgroup is carried to itself by the whole group) is in [[x.grp.linear.gl-and-sl.16]] and in [[grp.actions.stabilisers-conjugate]]. Part (b) applied to $GL_n(\mathbb{F}_q)$, which carries no proper non-zero subspace to itself, shows that its only normal $p$-subgroup is trivial, a first step towards [[grp.linear.psl-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.15 form=true-false marking=rule level=2 check=attacked -->
**Exercise 15.** True or false? Give a proof or a witness for each.

(a) For every odd prime $p$, the groups $U_3(\mathbb{F}_p)$ and $C_p \times C_p \times C_p$ have the same number of elements of each order.
(b) For every prime $p$, every subgroup of order $p^2$ of $H(\mathbb{F}_p)$ contains the centre and is normal.
(c) For every prime $p$, $H(\mathbb{F}_p)$ has an element of order $p^2$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False.

(a) Both have the identity and $p^3 - 1$ elements of order $p$: for $U_3(\mathbb{F}_p)$ by [[grp.linear.heisenberg-over-prime-fields]], and in $C_p^3$ every non-identity element has order $p$. The groups are not isomorphic, since one is abelian and the other is not; the numbers of elements of each order do not determine a group.

(b) Let $S \le H = H(\mathbb{F}_p)$ have order $p^2$, and $Z = Z(H) = H'$, of order $p$ ([[grp.linear.heisenberg-group]]). Suppose $Z \not\le S$. Then $S \cap Z$ is a proper subgroup of $Z$, so it is trivial, and $|SZ| = |S|\,|Z| / |S \cap Z| = p^3$, so $SZ = H$. Since $Z$ is central, $[sz, s'z'] = [s, s']$ for $s, s' \in S$ and $z, z' \in Z$, so every commutator of $H$ is a commutator of $S$ and lies in $S$; so $Z = H' \le S$, a contradiction. So $Z \le S$. Then for $g \in H$ and $s \in S$, $gsg^{-1} = [g, s]\, s \in Z S = S$, so $S$ is normal.

(c) For $p = 3$ every element other than the identity has order $3$ ([[grp.linear.heisenberg-over-prime-fields]]). (For $p = 2$ the statement holds: $(1, 1, 0)$ has order $4$.)

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.translate-into-commutator-language]].

**Where else.** The normality in part (b) holds in every group of order $p^3$, abelian or not, since a subgroup of index $p$ in a $p$-group is maximal and hence normal ([[grp.pgroups.maximal-subgroups]]); the argument here uses only that $H' = Z$ has order $p$. The two non-abelian groups of order $p^3$ are compared in [[grp.pgroups.order-p-cubed]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.unitriangular-and-heisenberg.16 form=compute marking=rule level=1 check=attacked -->
**Exercise 16.** (a) Find the orders of the Jordan blocks $J_4$, $J_5$ and $J_9$ over $\mathbb{F}_2$, and $J_4$ and $J_{10}$ over $\mathbb{F}_3$.
(b) For a prime $p$, find the least $n$ for which $U_n(\mathbb{F}_p)$ has exponent $p^2$, and the least $n$ for which it has exponent $p^3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $4$, $8$, $16$; $9$, $27$. (b) $n = p + 1$ and $n = p^2 + 1$.

(a) By part 2 of [[grp.linear.orders-of-unipotent-matrices]], $J_n$ over a field of characteristic $p$ has order the least power of $p$ that is at least $n$: over $\mathbb{F}_2$, $4 \ge 4$, $8 \ge 5$, $16 \ge 9$; over $\mathbb{F}_3$, $9 \ge 4$, $27 \ge 10$.

(b) The exponent of $U_n(\mathbb{F}_p)$ is $p^e$ with $p^e$ the least power of $p$ that is at least $n$. It is $p^2$ exactly when $p < n \le p^2$, so the least such $n$ is $p + 1$; it is $p^3$ exactly when $p^2 < n \le p^3$, so the least such $n$ is $p^2 + 1$.

**Techniques.** None from the registry. Both parts read the order off the theorem.

**Where else.** The table of largest orders in [[x.grp.linear.gl-and-sl.15]] is the case $n \le 5$; Exercise 12 counts how many elements reach the largest order when $n = p + 1$.

</details>

## Techniques in this lesson

Five of the six techniques the blueprint names for this lesson are not in the registry (`tech.filter-by-superdiagonals`, `tech.bilinear-commutator`, `tech.normal-form-for-words`, `tech.binomial-theorem-in-characteristic-p`, `tech.embed-in-a-known-group`). The nearest registered ids are used below; the first two moves have no registered counterpart and are described in words at the end.

**[[tech.expand-one-plus-nilpotent-binomially]]: write $g = I + N$ and expand $(I + N)^k$.** Used in the pair, in the proof of [[grp.linear.orders-of-unipotent-matrices]], and in Exercise 2. Where else: [[x.grp.linear.gl-and-sl.15]]; the order of a transvection, [[grp.linear.transvection]]; the units $1 + pk$ modulo $p^2$, [[grp.zoo.units-mod-n]].

**[[tech.compute-with-central-commutators]]: when commutators are central, $(uw)^k = u^k w^k [w, u]^{\binom{k}{2}}$.** Used in Proof B of [[grp.linear.heisenberg-over-prime-fields]] and in Exercise 10. Where else: [[grp.pgroups.order-p-cubed]]; [[grp.zoo.heisenberg-p]]; [[grp.extensions.central-extension]].

**[[tech.stabilise-a-flag]]: read unitriangular matrices as the maps that act as the identity on the factors of a flag.** Used in Proof B of [[grp.linear.unitriangular-group]] (the description $(\dagger)$ of the levels) and in part 2 of [[grp.linear.p-subgroups-fix-a-vector]], where the flag $W_j$ is built. Where else: [[x.grp.linear.gl-and-sl.16]]; [[grp.sylow.sylow-of-gl]]; [[grp.linear.bruhat]].

**[[tech.rotate-with-three-subgroups-lemma]]: trade a hard triple commutator for two easy ones.** Used in Proof B of [[grp.linear.unitriangular-group]], where $[[A_i, A_j], T_m]$ is bounded through $[[A_j, T_m], A_i]$ and $[[T_m, A_i], A_j]$. Where else: [[grp.nilpotent.three-subgroups-lemma]]; [[grp.nilpotent.central-series]].

**[[tech.reduce-to-the-identity-by-generators]] and [[tech.check-on-generators]].** The generators of $U_{n,k}$ are found by clearing one superdiagonal at a time (part 3 of [[grp.linear.superdiagonal-filtration]]), and a subgroup is shown to contain $U_{n,k}$ by checking that it contains those generators (Step 2 of Proof A of [[grp.linear.unitriangular-group]], part 3 of the proof of [[grp.linear.triangular-group-solvable]]); in Exercise 11 an automorphism is pinned down by its values on two generators. Where else: [[grp.linear.transvections-generate]]; [[grp.permutations.generators-of-sn]].

**[[tech.count-fixed-points-mod-p]]: a $p$-group acting on a finite set has as many fixed points as the set has elements, modulo $p$.** Used in Proof A of [[grp.linear.p-subgroups-fix-a-vector]], where the set is the $\mathbb{F}_p$-span of an orbit, and in Exercise 12, where it is the set of solutions of $g^p = I$ under conjugation. Where else: [[grp.actions.fixed-point-congruence]]; [[grp.pgroups.centre-nontrivial]]; [[grp.actions.cauchy]].

**[[tech.do-linear-algebra-over-fp]]: treat an elementary abelian $p$-group as a vector space.** Used in Proof A of [[grp.linear.p-subgroups-fix-a-vector]] (the finite set $W$ has $p^d$ elements) and in Exercise 11 ($H/Z$ as $\mathbb{F}_p^2$, on which automorphisms act linearly). Where else: [[grp.linear.aut-of-elementary-abelian]]; [[grp.pgroups.elementary-abelian]].

**[[tech.rewrite-to-a-normal-form]], [[tech.detect-in-a-concrete-model]] and [[tech.define-on-generators-and-check-relations]].** In [[grp.linear.heisenberg-over-the-integers]] the words of the presented group are pushed into the form $x^a y^b z^c$ (an upper bound), a homomorphism to $H(\mathbb{Z})$ is defined by checking the relations, and the matrices show that the forms are distinct (a lower bound). The third is used again to identify $H(\mathbb{F}_2)$ with $D_4$ and, in Exercise 7, a subgroup of $U_4(\mathbb{F}_2)$ with $Q_8$; the second is not, since there the order of the presented group is already known to be $8$, and the matrices are used only to show that the image has $8$ elements. The first is used again in Exercise 10. Where else: [[grp.free.von-dyck]]; [[grp.zoo.q8]]; [[grp.classification.order-8]].

**[[tech.realise-inside-a-concrete-group]]: model a group by matrices.** Used in part 3 of [[grp.linear.p-subgroups-fix-a-vector]] (every $p$-group inside some $U_m(\mathbb{F}_p)$) and in Exercise 7. Where else: [[grp.permutations.cayley]]; [[grp.zoo.heisenberg-p]].

**[[tech.distinguish-by-an-invariant]].** The number of elements of order $2$ separates $H(\mathbb{F}_2)$ from $Q_8$ (the false statement and Exercise 7), and the exponent separates $H(\mathbb{F}_p)$ from $C_{p^2} \rtimes C_p$; in Exercise 15 the numbers of elements of each order fail to separate $U_3(\mathbb{F}_p)$ from $C_p^3$. Where else: [[grp.classification.order-8]]; [[grp.pgroups.order-p-cubed]].

**[[tech.lift-from-a-quotient]].** In Exercise 4 the abelian subgroups of $H(\mathbb{F}_q)$ containing the centre are found as preimages of lines in $H/Z \cong \mathbb{F}_q^2$. Where else: [[grp.pgroups.subgroups-of-every-order]].

**[[tech.act-by-conjugation-on-elements]].** Exercises 6 and 12. Where else: [[grp.actions.class-equation]].

**[[tech.translate-into-commutator-language]].** Exercise 15(b): $gsg^{-1} = [g, s]\, s$, so a subgroup containing the derived subgroup is normal. Where else: [[grp.solvable.derived-subgroup]].

**[[tech.transport-structure-along-an-isomorphism]].** Exercise 14: the definition of the fixed space is carried across conjugation by $g$, so $g$ carries the space fixed by $O$ to the space fixed by $gOg^{-1}$, which is $O$ again when $O$ is normal; so the whole group carries the fixed space to itself. Where else: [[x.grp.linear.gl-and-sl.16]]; [[grp.actions.stabilisers-conjugate]].

**[[tech.tabulate-and-guess]].** Exercise 12. Where else: [[x.grp.linear.gl-and-sl.15]].

**Two moves without a registered id.** *Filter by superdiagonals*: measure a unitriangular matrix by its first non-zero superdiagonal, and use that levels add under products and commutators (the lemma on levels; both proofs of the theorem on $U_n(F)$; the theorem on $B_n(F)$; Exercises 9 and 12). *The commutator pairing*: on a group whose commutators are central, $(gZ, hZ) \mapsto [g, h]$ is bilinear and alternating on the quotient by the centre, here the determinant (the proposition on $H(R)$; Exercises 4, 11 and 13).

Exercises 1, 3, 5, 8, 9, 13 and 16 use no registered technique; each says so in its solution, with what it uses instead. Of these, Exercise 9 makes the unregistered move "filter by superdiagonals" and Exercise 13 the move "the commutator pairing", both described in the paragraph above.

## Connections

- **What the results use.** The lemma on levels uses only the multiplication of matrices. The theorem on $U_n(F)$ uses the commutator relation among elementary matrices ([[grp.linear.elementary-matrix-relations]]), proved in the lesson on transvections, and, for Proof B, the three subgroups lemma ([[grp.nilpotent.three-subgroups-lemma]]). The theorem on $p$-subgroups uses the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) in Proof A and the Sylow theorems ([[grp.sylow.containment]], [[grp.sylow.conjugacy]]) with the order of $GL_n(\mathbb{F}_q)$ in Proof B, and Cayley's theorem ([[grp.permutations.cayley]]) for its last part. The presentation of $H(\mathbb{Z})$ uses von Dyck's theorem ([[grp.free.von-dyck]]).
- **What they specialise.** $U_n(F)$ is the standard example of a nilpotent group ([[grp.nilpotent.nilpotent-group]]): its two central series coincide and are given by superdiagonals. $B_n(F)$ is a standard example of a solvable group ([[grp.solvable.solvable-group]]) that is not nilpotent when $|F| > 2$ and $n \ge 2$ (its lower central series stops at $U_n(F)$, since $[B_n(F), U_n(F)] = U_n(F)$ by the same diagonal commutators). $H(\mathbb{F}_p)$ is the non-abelian group of order $p^3$ and exponent $p$ for odd $p$ and is $D_4$ for $p = 2$, which places it in the classification of groups of order $p^3$ ([[grp.pgroups.order-p-cubed]], [[grp.zoo.heisenberg-p]]).
- **What they generalise.** The theorem on unipotent matrices extends [[x.grp.linear.gl-and-sl.15]] from $U_n(\mathbb{F}_p)$ to every unipotent matrix over every field of characteristic $p$, and adds characteristic $0$. The theorem on $p$-subgroups extends the statement that $U_n(\mathbb{F}_q)$ is a Sylow $p$-subgroup ([[x.grp.linear.order-of-gl.16]], [[grp.sylow.sylow-of-gl]]) to infinite fields of characteristic $p$, where there are no Sylow subgroups to speak of.
- **What uses them.** The Borel subgroup and its normaliser ([[grp.linear.borel-subgroup]], [[grp.linear.borel-self-normalising]]) and the Bruhat decomposition ([[grp.linear.bruhat]]) use $U_n$ and its normality in $B_n$; the affine group of the plane over $\mathbb{F}_2$ contains $H(\mathbb{F}_2)$ ([[grp.linear.affine-group]]). Every finite $p$-group sits in some $U_m(\mathbb{F}_p)$, so statements about $p$-groups can be tested on unitriangular matrices.
- **What they are easily confused with.** "Unipotent" is not "of finite order" outside characteristic $p$; "exponent $p$" holds for $U_n(\mathbb{F}_p)$ only when $n \le p$; a nilpotent linear group need not be triangularisable; $H(\mathbb{F}_2)$ is $D_4$, not $Q_8$; and $B_n(\mathbb{F}_2)' \ne U_n(\mathbb{F}_2)$. Each is a false statement above with a witness.
- **Contrast with the projective groups.** Dividing $GL_n(F)$ by its centre leaves a group with trivial centre ([[grp.linear.projective-groups-centreless]]); dividing $H(F)$ by its centre leaves $F^2$, which is abelian and so is its own centre.

## Check record

**Attack.** There were two rounds of attack, 31 objections in all: 4 errors, 1 gap, 8 unclear, 18 nits. Round 1 read the whole lesson and raised 24; round 2 read the units changed in round 1, the opening paragraph, the section "Techniques in this lesson" and the front matter, and raised 7. None is open and no unit is disputed.

**Round 1.** On 5 December 2026 one attacker, given only this file and not the script, read the whole lesson: the front matter, the opening paragraph, the pair, every statement, every proof with its comparing paragraph, the examples, the false statements, Exercises 1 to 16, the section "Techniques in this lesson", Connections and this record. It recomputed every concrete number in the lesson with its own brute-force scripts and found all of them correct; its objections are about warrants, the front matter and the posing of exercises. It raised 24 objections: 4 errors, 1 gap, 6 unclear, 13 nits. Twenty-three were accepted and fixed; one (11) was answered without a change. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[grp.linear.p-subgroups-fix-a-vector]], error. The last paragraph said that Witness 2 of the false statement shows the order of the group must be a prime power, but $Q_8$ has order $8$; both witnesses have prime-power order, and neither shows that the order hypothesis is needed. Accepted. The paragraph now says the hypothesis is that $|P|$ is a power of the characteristic, and gives one witness for each way of weakening it: a power of the wrong prime (Witness 1, order $3$ in characteristic $2$), a prime power in characteristic $0$ (Witness 2), and an order divisible by the characteristic but not a power of it ($GL_2(\mathbb{F}_2)$, of order $6$, which contains the element of Witness 1 and so fixes no non-zero vector). $GL_2(\mathbb{F}_2)$ is not nilpotent, so it is placed in the theorem and not in the false statement about nilpotent groups. The script asserts it.
2. Front matter, the `assumes` entry for [[grp.cosets.lagrange]], error. It said only Exercise 3 uses Lagrange's theorem, but part 4 of Proof A of [[grp.linear.heisenberg-over-prime-fields]], part 2 of Proof A of [[grp.linear.p-subgroups-fix-a-vector]], Exercise 7 and Exercise 15(b) use it too. Accepted. The reason lists every use, including the new one in [[grp.linear.eg-heisenberg-over-f3]] (objection 22); the two proofs cite it in the text and in *Uses*.
3. Front matter, the `assumes` entry for [[grp.linear.elementary-matrix-relations]], error. It said that the proof that $B_n(F)$ is solvable and Exercise 7 use the relation $[E_{ij}(a), E_{jk}(b)] = E_{ik}(ab)$; neither does, while Exercise 9 does. Accepted. The reason now names both proofs of the theorem on $U_n(F)$ and Exercise 9, and says that the proof on $B_n(F)$ uses the relation only through statement 1 of that theorem.
4. [[grp.linear.triangular-group-solvable.proof-diagonal-commutators-and-levels]], error. Part 3 said that conjugating $E_{ij}(c)$ by $t$ "multiplies row $i$ by $\lambda$ and column $j$ by $1$"; in fact right multiplication by $t^{-1}$ scales column $i$ by $\lambda^{-1}$. The conclusion was right. Accepted. The sentence now says what left and right multiplication do, and that $t e_{ij} t^{-1} = \lambda e_{ij}$ because the one non-zero entry of $e_{ij}$ is in row $i$ and column $j \ne i$.
5. [[x.grp.linear.unitriangular-and-heisenberg.07]], gap. "Order greater than $4$ and at most $8$, hence $8$" did not exclude $5$, $6$ and $7$. Accepted. The solution now applies Lagrange's theorem to the subgroup $\langle i \rangle$ of order $4$, so the order is a multiple of $4$ greater than $4$ and at most $8$. The script asserts that $4$ divides it.
6. [[grp.linear.orders-of-unipotent-matrices]], unclear. Part 2 speaks of the exponent of $U_n(F)$ for infinite $F$, while the opening paragraph defined the exponent only for finite groups. Accepted. The opening paragraph now defines the exponent of any group whose element orders are bounded.
7. [[grp.linear.heisenberg-group]], unclear. The last sentence called all of part 3 a case of [[grp.linear.unitriangular-group]], but $H/Z \cong F^2$ is part 4 of the lemma on levels. Accepted, and reworded as the attacker proposed.
8. The section "Techniques in this lesson" and Exercise 8, unclear. The section said that Exercises 9 and 13 use none of the techniques, just after naming the unregistered moves they make; and Exercise 8 is untagged although the argument it examines is a binomial expansion. The first point is accepted: the section now says "no registered technique" and names the unregistered move each of Exercises 9 and 13 makes. The second is answered: the expansion is made in steps (2) and (3) of the argument given, which the solution accepts, and the solution's own move is to test the smallest case $n > p$. The solution now says so, and takes $g^2 = I + N^2$ for its witness from step (3), so the tag stays "None from the registry".
9. [[x.grp.linear.unitriangular-and-heisenberg.04]] and [[x.grp.linear.unitriangular-and-heisenberg.07]], unclear. They are marked by rule but ask for a subgroup or for matrices, of which there are many correct choices. Accepted. Each statement now names its rule-marked answers without their values (in Exercise 4 the largest order of an abelian subgroup and the number of such subgroups of that order; in Exercise 7 the two values of $n$) and says that any subgroup or matrices with the stated properties are accepted, and how they are checked. No claim is made that the subgroup of 4(b) is unique.
10. This record, unclear. It said every concrete claim of the `script` units is asserted, but its own list omitted some claims of [[grp.linear.eg-heisenberg-over-f3]], [[grp.linear.false-heisenberg-over-f2-is-q8]] and the pair. Accepted. All fourteen `script` units were audited against the script, and assertions were added wherever a claim was missing: in those three units, and also in [[grp.linear.eg-heisenberg-over-f2-is-d4]] (the swaps and maps named, the centre, the elements of orders $2$ and $4$), [[grp.linear.eg-orders-of-jordan-blocks]] ($N^2$, $N^3$, $N^5$), [[grp.linear.false-nilpotent-linear-groups-are-triangularisable]] ($g^2$, the images of the three vectors, the centre $\lbrace \pm I \rbrace$ and the abelian quotient of order $4$), [[grp.linear.false-derived-subgroup-of-triangular-always-unitriangular]] ($B_2(\mathbb{F}_2)$ and $T_n(\mathbb{F}_2) = \lbrace I \rbrace$), and Exercises 2 and 7. The list below is rewritten to match.
11. [[grp.linear.unitriangular-group.proof-powers-of-the-strictly-upper-triangular-matrices]], unclear. The slug speaks of powers, while the proof is about the leading term $AB - BA$ of a commutator. Answered, not changed: the slug is a poor description, but unit ids are stable once written and are not renamed. The heading of the proof names its idea, "the leading term of a commutator".
12. [[grp.linear.triangular-group-solvable]], nit. "Over $\mathbb{F}_2$ part 3 fails for $n \ge 2$" left out $n = 1$, where the clause on the derived length fails. Accepted; the closing paragraph now treats $n \ge 2$ and $n = 1$ separately. The script asserts $B_1(\mathbb{F}_2) = \lbrace I \rbrace$.
13. [[grp.linear.unitriangular-group.proof-stabilise-the-standard-flag]], nit. The formula for $E_{1n}(1)$ needs $n \ge 2$; the induction for $U_{n,n-k} \le Z_k(U)$ omitted its one working line; and $V_m$, $T_m$ were used for every integer $m$ though $V_m$ is defined only for $m \le n$. Accepted: all three are fixed.
14. Front matter, the `assumes` entry for [[grp.cosets.product-formula]], nit. The example of $U_3(\mathbb{F}_3)$ relied on Exercise 15(b), which uses the product formula. Accepted, together with objection 22: the example now proves the containment itself, without the product formula, and the reason says so.
15. Front matter, `assumes`, nit. [[grp.sylow.sylow-of-gl]] and [[x.grp.linear.gl-and-sl.16]] are cited and were not listed. Accepted: both are added, each with a reason that says it is a pointer and where it is cited.
16. [[x.grp.linear.unitriangular-and-heisenberg.14]] and the section "Techniques in this lesson", nit. The tag [[tech.transport-structure-along-an-isomorphism]] did not describe the move as the solution made it. Accepted in part. The registry's move covers carrying a statement across conjugation by an element, and that is the move: $g$ carries the space fixed by $O$ to the space fixed by $gOg^{-1}$, which is $O$. The solution and the section are reworded to make this move explicitly, and the tag is kept.
17. [[x.grp.linear.unitriangular-and-heisenberg.02]], nit. "Where else" said that Exercise 12 counts the elements of order $p$ in general. Accepted; it now says what Exercise 12 counts.
18. [[x.grp.linear.unitriangular-and-heisenberg.09]], nit. The proof that $B_n(F)$ is solvable uses this computation only through statement 1 of the theorem on $U_n(F)$. Accepted; "Where else" says so.
19. [[x.grp.linear.unitriangular-and-heisenberg.11]], nit. The remark that $SL_2(\mathbb{F}_p)$ acts on $H(\mathbb{F}_p)$ fixing the centre holds for $p$ odd only. Accepted; the remark now says "for $p$ odd" and what happens for $p = 2$.
20. [[grp.linear.heisenberg-over-prime-fields.proof-split-off-a-central-commutator]], the comparing paragraph, nit. The step from the rule for two elements to the exponent of the whole group needed an induction on words and the order of every commutator. Accepted. The paragraph now proves that the commutator is bilinear in class $2$, deduces that every commutator has order dividing $p$, and then inducts on the length of a word; the separate clause on commutators is dropped, being a consequence.
21. [[grp.linear.pair-heisenberg-over-f2-and-f3]], nit. The step from "$gh$ and $hg$ differ only in the corner" to "$[g, h] = I + d\, e_{13}$" was hidden. Accepted; the computation is now displayed with its reason. The script asserts both facts it uses.
22. [[grp.linear.eg-heisenberg-over-f3]], nit. An example on the default route leaned on Exercise 15(b). Accepted. The example now proves that a subgroup of order $9$ contains the centre: otherwise it meets the centre only in $e$ (Lagrange), maps injectively onto $\mathbb{F}_3^2$, and so contains elements over $(1, 0)$ and $(0, 1)$, whose commutator is $(0, 0, 1)$. The script asserts the containment and the commutator.
23. [[grp.linear.unitriangular-group.proof-powers-of-the-strictly-upper-triangular-matrices]], nit. The parenthesis in Step 2 covered products of two matrix units only, while the expansion has products of three and four. Accepted; it now covers every product of two or more, with the reason.
24. [[x.grp.linear.unitriangular-and-heisenberg.12]], nit. "For $n \le p$ this holds for every $g$" stood before a table whose rows include $n > p$. Accepted; the sentence now names the three entries it does not cover.

**Changed after the attack.** The text of nineteen units changed: the pair, [[grp.linear.heisenberg-group]], [[grp.linear.p-subgroups-fix-a-vector]], [[grp.linear.triangular-group-solvable]], both proofs of [[grp.linear.unitriangular-group]], both proofs of [[grp.linear.heisenberg-over-prime-fields]] (Proof B in its comparing paragraph only), Proof A of [[grp.linear.p-subgroups-fix-a-vector]], the proof on $B_n(F)$, [[grp.linear.eg-heisenberg-over-f3]], and Exercises 2, 4, 7, 8, 9, 11, 12 and 14; so did the front matter, the opening paragraph and the section "Techniques in this lesson". Connections did not change. These changes were examined in round 2.

**Round 2.** On 5 December 2026 a second attacker, given only this file and not the script, read the nineteen units changed in round 1, the opening paragraph, the section "Techniques in this lesson", the front matter and the account of round 1 above. It re-derived every proof among them step by step and recomputed their concrete claims with its own scripts, and found them correct; it found that the round-1 fixes do what the list above says (except objection 10, which concerns the script it was not given) and did not break the units that refer to them. It raised 7 objections: no errors, no gaps, 2 unclear, 5 nits. All 7 were accepted and fixed. None is open and no unit is disputed.

1. [[grp.linear.unitriangular-group.proof-stabilise-the-standard-flag]], nit. The displayed nested commutator for $E_{1n}(1)$ makes no sense for $n = 2$ (it names $E_{0,1}(1)$) and repeats $E_{12}(1)$ for $n = 3$. Accepted. The elements $c_s$ are now defined by recursion, $c_{n-1} = E_{n-1,n}(1)$ and $c_s = [E_{s,s+1}(1), c_{s+1}]$, and a descending induction shows $c_s = E_{sn}(1) \in \gamma_{n-s}(U)$; for $n = 2$ the relation is not used and $c_1 = E_{12}(1) \in \gamma_1(U)$.
2. [[grp.linear.unitriangular-group.proof-powers-of-the-strictly-upper-triangular-matrices]], unclear. The parenthesis in Step 2 said a factor "ends in the row where the next begins", which is muddled, listed $e_{st}$ among the factors, and did not show where the coefficient $c$ comes from. Accepted. The parenthesis now states the rule $e_{ab} e_{a'b'} = e_{ab'}$ if $b = a'$ and $0$ otherwise, shows that the terms of degree $1$ cancel and that the only non-zero longer product is $e_{sl} e_{lt}$, and adds up its coefficients $c - c + c$ from factors $1$ and $2$, $1$ and $4$, $3$ and $4$.
3. The section "Techniques in this lesson" and [[x.grp.linear.unitriangular-and-heisenberg.07]], unclear. The section said [[tech.detect-in-a-concrete-model]] is used again in Exercise 7, whose tags do not include it. Accepted, and settled in favour of the tags: the registry's move gives a lower bound on a presented group, and in Exercise 7 and in the identification of $H(\mathbb{F}_2)$ with $D_4$ the presented group is already known to have order $8$. The section now says that only [[tech.define-on-generators-and-check-relations]] is used again in those two places, and why the other is not. Exercise 7 is unchanged.
4. [[x.grp.linear.unitriangular-and-heisenberg.12]], nit. In Conjecture 3, "every orbit has size a power of $p$" rested on orbit–stabiliser or the fixed-point congruence, neither cited. Accepted. The proof now applies the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) directly to $U$ acting on $X$ by conjugation, and the front-matter reason for that unit names Exercise 12.
5. [[x.grp.linear.unitriangular-and-heisenberg.12]], nit. Conjecture 2 said its values $2$ and $216$ were "as in the table", but the table lists elements of order $p$. Accepted. The sentence now says where each value was found: $2 = 8 - 6$ from the pair, and $216$ from the paragraph under the table.
6. Front matter, nit. The reason for [[grp.cosets.lagrange]] did not list the step $|U_{n,k}| = q^{n-k}|U_{n,k+1}|$ in part 4 of the lemma on levels or the orders found in Exercise 11(c) and (d), and those steps did not cite it; the reasons for [[grp.homs.first-isomorphism]], [[grp.sylow.sylow-of-gl]] and [[grp.zoo.q8]] also left out uses. Accepted. The proof of the lemma on levels (text and *Uses*) and Exercise 11(c) and (d) now cite Lagrange's theorem at those steps, and Exercise 11(c) cites the first isomorphism theorem by id; the four reasons are extended (Exercise 11 for the first two, the section on techniques for [[grp.sylow.sylow-of-gl]], and for [[grp.zoo.q8]] the false statement on $H(\mathbb{F}_2)$, Witness 2 of the false statement on nilpotent linear groups, the paragraph after the theorem on $p$-subgroups and the false statement on groups of order $p^3$). The remaining Lagrange claim of the attacker, in Conjecture 3 of Exercise 12, is removed by the fix of objection 4. The text was swept again for the same kind of step; the count $|SZ| = q|L|$ in Exercise 4 and the order $3$ of the image of $S$ in $H/Z$ in [[grp.linear.eg-heisenberg-over-f3]] count the elements of cosets of the centre, and are not counted as uses of Lagrange's theorem.
7. [[x.grp.linear.unitriangular-and-heisenberg.04]], nit. Part (a) stated the value $q^2$ that the statement then named as a rule-marked answer. Accepted. Part (a) now asks for the largest order of an abelian subgroup without giving it, and the answer line states it; the two rule-marked answers are unchanged.

**Changed in round 2.** The text of six units changed: both proofs of [[grp.linear.unitriangular-group]], [[grp.linear.superdiagonal-filtration.proof-multiply-levels]] (part 4 and *Uses*), and Exercises 4, 11 and 12; so did the front matter, the section "Techniques in this lesson" and this record. The script gained one assertion, that Conjecture 2 gives $2 = 8 - 6$ for $p = 2$ and $216$ for $p = 3$. These changes have not been examined a third time.

**Script.** `checks/unitriangular_and_heisenberg.py` runs in about ten seconds and prints one line per unit it checks. Fourteen units are marked `script`. After objection 10 each of them was checked against the script claim by claim, and every concrete claim in them is asserted:

- [[grp.linear.pair-heisenberg-over-f2-and-f3]]: the orders and element counts in $U_3(\mathbb{F}_2)$ and $U_3(\mathbb{F}_3)$, $A^2$ and $A^3$, the formula for $g^2$ over $\mathbb{F}_2$, the two products, that $gh - hg$ is a multiple of $e_{13}$ and $e_{13}M = e_{13}$ for unitriangular $M$, that the commutators fill out the centre, of order $p$, that $(a, b, c) \mapsto (a, b)$ is a homomorphism onto $(\mathbb{F}_p^2, +)$ with kernel the centre, and the two predictions ($U_3(\mathbb{F}_5)$ of exponent $5$; an element of order $9$ in $U_4(\mathbb{F}_3)$).
- [[grp.linear.eg-heisenberg-over-f2-is-d4]]: the formula for the action on the four points, faithfulness, the $4$-cycle of $r$, the maps of $s$ and of the half turn, the images of the four sides under $s$, that every element keeps the square's sides, the fixed points and swaps of every rotation and reflection named, the powers of $r$, the centre, and the elements of orders $2$ and $4$.
- [[grp.linear.eg-heisenberg-over-f3]]: order, exponent, the two products, the four subgroups of order $9$ found by brute force and matched to the four lines, that each contains the centre, is abelian and has exponent $3$, the commutator of $(1, 0, c)$ and $(0, 1, c')$, and an element of order $9$ in $C_9 \rtimes C_3$, built as the maps $x \mapsto ux + t$ of $\mathbb{Z}/9$.
- [[grp.linear.eg-u4-over-f2]]: the orders of the levels, the lower and upper central series and the derived series computed as subgroups, the centre, that $U_{4,2}$ is elementary abelian, and the counts $27$ and $36$.
- [[grp.linear.eg-orders-of-jordan-blocks]]: the orders $4$ and $9$; over $\mathbb{F}_2$, $N^2 = e_{13}$, $N^3 = 0$ and $J_3^2$; over $\mathbb{F}_3$, $N^3$, $N^5 = 0$, $N^9 = 0$ and $J_5^3$.
- [[grp.linear.false-heisenberg-over-f2-is-q8]]: $Q_8$, built from quaternion matrices, has one element of order $2$ and $H(\mathbb{F}_2)$ has five; both are non-abelian with a centre of order $2$ and a quotient of order $4$ in which every square is trivial; every element of $Q_8$ outside the centre squares to $-1$; and squaring in $H(\mathbb{F}_2)$ is $(a, b, c) \mapsto (0, 0, ab)$, trivial exactly on the three cosets with $(a, b) \ne (1, 1)$.
- [[grp.linear.false-unipotent-matrices-have-finite-order]]: the characteristic polynomial, and $E_{12}(1)^k = E_{12}(k)$ symbolically in $k$.
- [[grp.linear.false-nilpotent-linear-groups-are-triangularisable]]: $g^2$, the order of $g$, its images of the three non-zero vectors of $\mathbb{F}_2^2$, and that it moves each; the roots of $t^2 + t + 1$ in $\mathbb{F}_4$; the relations, order and single involution of the copy of $Q_8$ in $GL_2(\mathbb{C})$, its centre $\lbrace \pm I \rbrace$ and abelian quotient of order $4$, and the images of $e_1, e_2$ under $j_0$.
- [[grp.linear.false-derived-subgroup-of-triangular-always-unitriangular]]: $B_3(\mathbb{F}_2) = U_3(\mathbb{F}_2)$ and its derived subgroup of order $2$; $B_2(\mathbb{F}_2) = U_2(\mathbb{F}_2)$, of order $2$, with trivial derived subgroup; and $T_n(\mathbb{F}_2) = \lbrace I \rbrace$ for $n = 1, 2, 3$.
- Exercises 1, 2, 7, 8 and 9: every answer; in Exercise 2 the powers $g^2$, $g^4$, $g^8$ in $H(\mathbb{Z}/4)$ and the count $28 = 2 \cdot (4 + 10)$ of matrices with $N^2 = 0$; in Exercise 7 the orders of $U_1(\mathbb{F}_2)$ and $U_2(\mathbb{F}_2)$, the element $(1, 1, 0)$ of order $4$, the products $N^2$, $M^2$, $NM$, $MN$, $ij$, $ji$, the relations, the subgroup $\langle i \rangle$, the order of $\langle i, j \rangle$ and that $4$ divides it; in Exercise 8 the witness, $N^2 = e_{13}$, $g^2 = I + e_{13}$, $g^4 = I$ and its order $4$; in Exercise 9 the witnesses against lines G and H, over $\mathbb{F}_2$, $\mathbb{F}_3$ and $\mathbb{F}_5$.

The script also checks instances, which do not earn the mark `script`, of these units: the lemma on levels ($n \le 4$ over $\mathbb{F}_2$ and $\mathbb{F}_3$: subgroups, normality in $B_n$ on a sample, generators, orders of the factors); the theorem on $U_n(F)$ ($n \le 4$ over $\mathbb{F}_2$ and $\mathbb{F}_3$: statement 1 for most pairs $i, j$, both central series, the centre) and Step 4 of Proof A on every element of those groups; the proposition on $H(R)$ (product, inverse and commutator symbolically over $\mathbb{Z}$; centre and derived subgroup over $\mathbb{Z}/m$ for $m = 2, \dots, 6$); the power formula symbolically over $\mathbb{Z}$ for every integer exponent, and over $\mathbb{Z}/m$; the general rule of Proof B of the power formula; the theorem on unipotent matrices (Jordan blocks of size up to $7$ over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$, and every element of $U_n(\mathbb{F}_p)$ for nine pairs $(n, p)$); the theorem on $p$-subgroups (many $p$-subgroups of $GL_2(\mathbb{F}_2)$, $GL_2(\mathbb{F}_3)$, $GL_3(\mathbb{F}_2)$ fix a non-zero vector, and $GL_2(\mathbb{F}_2)$, of order $6$, fixes none); the theorem on $B_n(F)$ ($B_n'$ for three groups with $|F| > 2$, the case $\mathbb{F}_2$, derived lengths of $U_n$ for seven pairs); the normal form in $H(\mathbb{Z})$ (symbolically) and $[x^m, y^k] = z^{mk}$ for small $m, k$; the witness $C_{p^2} \rtimes C_p$ for $p = 3, 5$; Exercise 3 for small $n$ and $q$; Exercises 4 and 6 for $q = 2, 3$ (and $5$ for Exercise 6); Exercise 5 for $B_2(\mathbb{F}_3)$, $B_3(\mathbb{F}_3)$, $B_2(\mathbb{F}_5)$, $B_3(\mathbb{F}_2)$; Exercise 10 for $m = 2, 3, 4$ on a box of exponents; Exercise 11 by counting all automorphisms of $H(\mathbb{F}_3)$ ($432$, inducing all $48$ elements of $GL_2(\mathbb{F}_3)$, $9$ each) and of $H(\mathbb{F}_2)$ ($8$, inducing $2$ elements); Exercise 12's table, $513 = 27 \cdot 19$, and Conjecture 2 for $p = 2, 3$; Exercise 16 for $p = 2, 3, 5$.

Where the script computes a commutator subgroup of two large groups, or the upper central series of a large group, it uses two standard facts, stated in its comments: $[\langle X \rangle, \langle Y \rangle]$ is the normal closure of the commutators of the generators in $\langle X, Y \rangle$, and for a normal subgroup $Z$ an element is central modulo $Z$ as soon as it is central modulo $Z$ against a generating set.

Nothing in this lesson is marked reviewed, proved or machine-checked.
