---
id: lesson.grp.zoo.small-nonabelian-semidirect-products
title: "Three small semidirect products: orders 21, 20 and p^3"
cluster: grp.zoo
state: draft
assumes:
  - id: grp.products.semidirect-product
    reason: All three groups are presented as semidirect products N ⋊ H; the pair, the definitions and the false statement on semidirect products with the same factors use the description of such a product by an action of H on N.
  - id: grp.products.internal-semidirect-product
    reason: The proof of the theorem on the affine group recognises each group G_U from inside as the translations by a group of multiplications; the definitions of F_20 and of the Heisenberg group, the proof comparing F_20 with Dic_5 and the false statement on faithful actions do the same.
  - id: grp.products.holomorph
    reason: The definition of F_20 says that it is the holomorph of C_5, and Exercise 7 finds the holomorph of C_7 inside S_7; no proof depends on the word.
  - id: grp.products.semidirect-isomorphism-criterion
    reason: The false statement on semidirect products with the same factors, and the solution of Exercise 10, discuss which actions of C_4 on C_5 the criterion can carry to one another.
  - id: grp.homs.aut-of-cyclic
    reason: The possible actions on C_7 and on C_5 are the multiplications x -> cx of Z/7 and Z/5 by units; the pair, the definitions and Exercise 10 use this. The false statement on groups of odd order uses that Aut(C_7) has order 6, the false statement on normal subgroups of prime order that Aut(N) has order p - 1, the false statement on semidirect products with the same factors that Aut(C_q) is (Z/q)^x and that the automorphisms of Z/8 are the multiplications by 1, 3, 5, 7, and the solution of Exercise 5 that Aut(C_q) is (Z/q)^x, cyclic of order q - 1.
  - id: grp.homs.kernel-normal
    reason: The proof of the theorem on the affine group shows that the translations are normal by exhibiting them as the kernel of the multiplier map, and the definition of the Heisenberg group shows that N = {U(0, b, c)} is normal as the kernel of U(a, b, c) -> a.
  - id: grp.homs.first-isomorphism
    reason: The affine group modulo the translations is identified with the units of F_p, and the Heisenberg group modulo its centre with F_p^2.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: Part 4 of the theorem on the affine group uses that the units of F_p form a cyclic group, so that there is exactly one subgroup of each order dividing p - 1.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Part 4 of the theorem on the affine group uses that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.cosets.lagrange
    reason: Proof A of the data sheet of order 21 and the proof of the data sheet of F_20 list subgroups by their possible orders; Proof A of the sheet of order 21 bounds the orders of the elements of a subgroup by its order, and Proof B bounds element orders by 21; the solution of Exercise 5 shows that a group of prime order is cyclic.
  - id: grp.cosets.normal-union-of-classes
    reason: Both data sheets decide which subgroups are normal by asking which are unions of conjugacy classes.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Proof B of the data sheet of order 21 and the solution of Exercise 16 rule out a large centre because the central quotient would be cyclic.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the data sheet of order 21 computes class sizes as indices of centralisers; the proof of the data sheet of F_20 finds the order of a point stabiliser; Exercises 12 and 14 count with the theorem.
  - id: grp.sylow.counting
    reason: Proof B of the data sheet of order 21 uses that the number of subgroups of order 7 is 1 modulo 7 and divides 3.
  - id: grp.sylow.order-pq
    reason: The definition of C_7 ⋊ C_3 quotes that every non-abelian group of order 21 is isomorphic to it, and the solution of Exercise 5 quotes that a group of order 15 is cyclic.
  - id: grp.solvable.commutator
    reason: The data sheets (for the derived subgroups, and part 1 of the sheet of H_p), Proof B of the power formula in the Heisenberg group, the false statement on exponent p, and Exercises 3 and 16 use the commutator [x, y] = x y x^-1 y^-1; Proof A of the power formula does not.
  - id: grp.products.unique-nontrivial-action-of-prime
    reason: The false statement on semidirect products with the same factors quotes, under Why it is tempting, that all non-trivial actions of C_p, with p prime, on a group of prime order q give isomorphic products, because Aut(C_q) is cyclic; the Where else of Exercise 11 points to it.
  - id: grp.products.semidirect-cyclic-acting-group
    reason: The false statement on semidirect products with the same factors quotes it as what is true (two actions of a finite cyclic group with the same or conjugate images give isomorphic products), and so does the Where else of Exercise 10; no proof depends on it.
  - id: grp.solvable.derived-subgroup
    reason: Each data sheet finds the derived subgroup, using that it is the smallest normal subgroup with abelian quotient and that it contains every commutator.
  - id: grp.solvable.central-commutator-powers
    reason: The solution of Exercise 16 uses [x^a, y^b] = [x, y]^(ab) when [x, y] commutes with x and y, and the comparison after the proofs of the power formula uses its case [v^p, u] = [v, u]^p.
  - id: grp.pgroups.centre-nontrivial
    reason: The solution of Exercise 16 starts from the fact that a group of order p^3 has a non-trivial centre.
  - id: grp.pgroups.order-p-squared
    reason: The solutions of Exercises 5 and 16 use that a group of order p^2 is abelian.
  - id: grp.pgroups.order-p-cubed
    reason: The Heisenberg group is one of the two non-abelian groups of order p^3; the connection to the data sheet and Exercise 16 place it there.
  - id: grp.sylow.sylow-of-gl
    reason: The definition of the Heisenberg group says that it is a Sylow p-subgroup of GL_3(F_p); no proof uses this.
  - id: grp.actions.smallest-prime-index
    reason: The solution of Exercise 13 uses that a subgroup of index 3 in a group of order 27 is normal.
  - id: grp.pgroups.normal-meets-centre
    reason: The solution of Exercise 13 uses that a non-trivial normal subgroup of a p-group meets the centre in more than the identity.
  - id: grp.homs.correspondence
    reason: The solution of Exercise 13 matches the subgroups of order 9 of H_3 with the subgroups of order 3 of its central quotient.
  - id: grp.cosets.product-formula
    reason: The solution of Exercise 11 finds the order of G = <a><b> as 7 x 3 / 1.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The solution of Exercise 14 uses that any two 5-cycles are conjugate in S_5.
  - id: grp.permutations.conjugation-relabels
    reason: The solution of Exercise 7 conjugates the 7-cycle a by applying the conjugating permutation to its entries.
  - id: grp.zoo.dicn
    reason: The dicyclic group Dic_5 of order 20 is the group compared with F_20.
  - id: grp.zoo.dicn-small-and-odd-cases
    reason: Part 3 of that theorem presents Dic_5 as C_5 ⋊ C_4 with a generator of C_4 inverting C_5, which the comparison with F_20 and Exercise 10 use.
  - id: grp.zoo.dn-vertex-labelling
    reason: The example of the dihedral group inside the affine group, and Exercise 6, identify the maps x -> ±x + k of Z/p with D_p through that theorem.
  - id: grp.zoo.d4-realisations
    reason: The theorem on powers in the Heisenberg group identifies the case p = 2 with D_4 through part 3 of that theorem.
techniques: [tech.build-a-semidirect-product, tech.realise-inside-a-concrete-group, tech.expand-one-plus-nilpotent-binomially, tech.compute-with-central-commutators, tech.rewrite-to-a-normal-form, tech.count-elements-by-order, tech.distinguish-by-an-invariant, tech.interpret-the-fixed-points, tech.act-by-conjugation-on-elements, tech.act-by-conjugation-on-subgroups, tech.conjugate-by-relabelling, tech.compare-sizes-to-force-equality, tech.compute-order-by-orbit-and-stabiliser, tech.tabulate-and-guess]
connections:
  - from: grp.zoo.c7-c3
    rel: specialises
    to: grp.products.order-pq-inside-affine-group
    reason: The group of order 21 is the group of maps x -> cx + k of F_7 with c^3 = 1, the case p = 3, q = 7 of that theorem; its class equation 21 = 1 + 3 + 3 + 7 + 7 is the formula 1 + ((q - 1)/p) p + (p - 1) q there.
  - from: grp.zoo.f20
    rel: specialises
    to: grp.products.holomorph-of-cyclic
    reason: F_20 is the group of all maps x -> cx + k of Z/5 with c a unit, which is the holomorph of C_5 described there, for n = 5.
  - from: grp.zoo.heisenberg-p
    rel: specialises
    to: grp.sylow.sylow-of-gl
    reason: The Heisenberg group is the group of upper unitriangular 3 x 3 matrices over F_p, which is a Sylow p-subgroup of GL_3(F_p), the case n = 3 of that theorem.
  - from: grp.zoo.heisenberg-p-exponent.proof-induct-with-a-central-commutator
    rel: same-idea-as
    to: grp.solvable.power-of-product-with-central-commutator
    reason: Step 1 of the proof is that identity, (uv)^n = u^n v^n [v, u]^(n(n-1)/2) when [v, u] commutes with u and v, proved inline by the same induction.
  - from: grp.zoo.f20-not-dicyclic
    rel: contrasts-with
    to: grp.products.semidirect-cyclic-acting-group
    reason: The two faithful actions of C_4 on C_5 have the same image in Aut(C_5) and give the same group F_20, as that theorem predicts; the action by inversion has an image of order 2 and gives Dic_5, which has a centre of order 2 where F_20 has a trivial one.
  - from: grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic
    rel: contrasts-with
    to: grp.products.unique-nontrivial-action-of-prime
    reason: That theorem gives, for N = C_q and primes p and q, that all non-trivial actions of C_p on N give one group; the witness here keeps N = C_5 of prime order but takes H = C_4, not of prime order, and gets two groups, F_20 and Dic_5.
  - from: grp.zoo.eg-dihedral-inside-affine-group
    rel: uses
    to: grp.zoo.dn-vertex-labelling
    reason: The maps x -> ±x + k of Z/p are the image of D_p acting on the labels of the vertices of a regular p-gon, which is how the example identifies the subgroup with multipliers ±1 as D_p.
  - from: grp.zoo.false-normal-subgroup-of-prime-order-is-central
    rel: contrasts-with
    to: grp.actions.normal-of-smallest-prime-order-is-central
    reason: A normal subgroup of order p is central when p is the smallest prime dividing the order; the subgroup of order 7 in the group of order 21 shows that the hypothesis on p cannot be dropped.
  - from: grp.zoo.false-exponent-p-means-abelian
    rel: same-idea-as
    to: grp.zoo.false-exponent-p-implies-abelian
    reason: The same false statement with the same witness; there the witness is checked by the binomial theorem, here the power formula explains why p = 2 behaves differently through the factor n(n - 1)/2.
  - from: grp.zoo.heisenberg-p-data-sheet
    rel: illuminates
    to: grp.pgroups.order-p-cubed
    reason: Centre equal to the derived subgroup, of order p, with quotient C_p x C_p, is what every non-abelian group of order p^3 has; Exercise 16 shows that together with exponent p it determines the Heisenberg group.
checks:
  scripts: [checks/semidirect_small.py]
  attack: {date: 2026-12-05, objections: 19, open: 0, note: "two rounds: round 1 read the whole lesson (3 error, 1 gap, 2 unclear, 7 nit); round 2 the units changed in round 1 (6 nit); all fixed"}
---

# Three small semidirect products: orders 21, 20 and $p^3$

Three groups are built here from the same recipe: a normal subgroup $N$, a second subgroup $H$ meeting it only in $e$, and $H$ acting on $N$ by conjugation through automorphisms. The first two are groups of maps $x \mapsto cx + k$ of the integers modulo a prime; the third is a group of matrices.

Conventions. Permutations and maps compose right to left: $(fg)(x) = f(g(x))$, so $fg$ means "first $g$, then $f$". For a prime $p$, $\mathbb{F}_p = \mathbb{Z}/p$, and $\mathbb{F}_p^\times$ is its group of non-zero elements under multiplication. For $c \in \mathbb{F}_p^\times$ and $k \in \mathbb{F}_p$ write

$$f_{c,k}(x) = cx + k, \qquad t_k = f_{1,k}\ (\text{a translation}), \qquad m_c = f_{c,0}\ (\text{a multiplication}).$$

$c$ is the *multiplier* of $f_{c,k}$. Composing two such maps gives $f_{c,k}(f_{c',k'}(x)) = c(c'x + k') + k$, so

$$f_{c,k}\, f_{c',k'} = f_{cc',\ ck' + k} . \qquad \text{(F1)}$$

The commutator of $x$ and $y$ is $[x, y] = x y x^{-1} y^{-1}$ ([[grp.solvable.commutator]]), so that $xy = [x, y]\, yx$.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-affine-maps-mod-7-and-mod-5 check=attacked,script -->
**Two groups of maps $x \mapsto cx + k$.**

*Case 1: two maps of $\mathbb{Z}/7$.* Let $t(x) = x + 1$ and $m(x) = 2x$, maps of $\mathbb{Z}/7$ to itself. The inverse of $m$ is $x \mapsto 4x$, because $2 \cdot 4 = 8 \equiv 1$. Conjugate $t$ by $m$:

$$m\, t\, m^{-1}(x) = 2(4x + 1) = 8x + 2 = x + 2 .$$

So $m t m^{-1} = t^2$. Which maps do $t$ and $m$ generate? By (F1), composing maps $x \mapsto cx + k$ multiplies the multipliers, and the powers of $2$ modulo $7$ are $1, 2, 4$ (then $2^3 = 8 \equiv 1$). So every composite of $t$, $m$ and their inverses has the form $x \mapsto cx + k$ with $c \in \lbrace 1, 2, 4 \rbrace$. Conversely each such map is $t^k m^j$ with $2^j = c$, because $t^k m^j(x) = 2^j x + k$. A map $x \mapsto cx + k$ is determined by $c$ and $k$ (its value at $0$ is $k$, and its value at $1$ minus its value at $0$ is $c$). So $t$ and $m$ generate exactly $3 \times 7 = 21$ maps.

*Case 2: all the maps $x \mapsto cx + k$ of $\mathbb{Z}/5$ with $c \ne 0$.* There are $4 \times 5 = 20$ of them, and by (F1) they are closed under composition. Conjugate the translation $t_s(x) = x + s$ by the multiplication $m_c(x) = cx$, whose inverse is $m_{c^{-1}}$:

$$m_c\, t_s\, m_c^{-1}(x) = c(c^{-1}x + s) = x + cs .$$

So conjugating a translation by a multiplication gives another translation, $t_{cs}$. For $c = 2$ the translation $t_1$ goes to $t_2$, then $t_4$, then $t_8 = t_3$, then back to $t_1$: conjugation by $m_2$ moves the four non-identity translations round a cycle of length $4$.

**Prompt.** In each case, which maps form a subgroup that conjugation carries to itself? Which maps form a second subgroup meeting it only in the identity? How does the order of the group factor? And what does conjugation by an element of the second subgroup do to the first?

<details>
<summary>What the two cases share</summary>

In both cases the translations $x \mapsto x + k$ form a subgroup $T$ of order $p$ ($p = 7$, $p = 5$), and conjugation carries it to itself: conjugating a translation gives a translation. The multiplications $x \mapsto cx$ form a second subgroup $M$ ($c \in \lbrace 1, 2, 4 \rbrace$ in Case 1, all four non-zero $c$ in Case 2), and the only map that is both is the identity. Every map is a translation times a multiplication in exactly one way, $f_{c,k} = t_k m_c$, so the order is $|T| \cdot |M|$: $7 \times 3$ and $5 \times 4$.

Conjugation by $m_c$ acts on $T \cong \mathbb{Z}/p$ as multiplication by $c$, an automorphism of $\mathbb{Z}/p$. So each group is the semidirect product $T \rtimes M$ for an action of $M$ on $T$ by automorphisms ([[grp.products.semidirect-product]]). The action is not trivial, and that is why neither group is abelian: $m_c t_1 = t_c m_c \ne t_1 m_c$ when $c \ne 1$. In Case 1 the acting group has order $3$, and the automorphism $x \mapsto 2x$ has order $3$; in Case 2 it has order $4$, and the action is faithful.

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.c7-c3 check=attacked,script -->
**Definition (the non-abelian group of order $21$, $C_7 \rtimes C_3$).** In the symmetric group on $\lbrace 0, 1, \dots, 6 \rbrace$ let

$$a = (0\,1\,2\,3\,4\,5\,6), \qquad b = (1\,2\,4)(3\,6\,5) .$$

As maps of $\mathbb{Z}/7$, $a$ is $x \mapsto x + 1$ and $b$ is $x \mapsto 2x$ (which fixes $0$ and sends $1 \mapsto 2 \mapsto 4 \mapsto 1$ and $3 \mapsto 6 \mapsto 5 \mapsto 3$). The group $C_7 \rtimes C_3$ is the subgroup of $S_7$ generated by $a$ and $b$. By Case 1 of the pair it consists of the $21$ maps

$$a^i b^j = f_{2^j,\, i} : x \mapsto 2^j x + i, \qquad 0 \le i \le 6,\ 0 \le j \le 2,$$

and $a$ has order $7$, $b$ has order $3$, and $b a b^{-1} = a^2$. It is the semidirect product of $\langle a \rangle \cong C_7$ by $\langle b \rangle \cong C_3$, with $b$ acting on $\langle a \rangle$ as the automorphism $a^i \mapsto a^{2i}$, of order $3$. By [[grp.sylow.order-pq]], every non-abelian group of order $21$ is isomorphic to it; this lesson uses that only to justify the name.

<!-- unit: kind=definition id=grp.zoo.f20 check=attacked,script -->
**Definition (the Frobenius group of order $20$, $F_{20}$).** $F_{20}$ is the group of all $20$ maps $f_{c,k}$ of $\mathbb{F}_5$, $c \in \mathbb{F}_5^\times$, $k \in \mathbb{F}_5$, under composition. It is the affine group of $\mathbb{F}_5$, and also the holomorph of $C_5$ ([[grp.products.holomorph]]). With $t = t_1$ and $m = m_2$ it is the semidirect product of the translations $T = \langle t \rangle \cong C_5$ by $\langle m \rangle \cong C_4$, where $m$ acts on $T$ as $t_s \mapsto t_{2s}$, an automorphism of order $4$; so $C_4$ acts faithfully. As permutations of $\lbrace 0, \dots, 4 \rbrace$, $t = (0\,1\,2\,3\,4)$ and $m = (1\,2\,4\,3)$.

<!-- unit: kind=definition id=grp.zoo.heisenberg-p check=attacked -->
**Definition (the Heisenberg group $H_p$).** Let $p$ be a prime. For $a, b, c \in \mathbb{F}_p$ let

$$U(a, b, c) = \begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix} .$$

Multiplying out gives

$$U(a, b, c)\, U(a', b', c') = U(a + a',\ b + b',\ c + c' + ab'), \qquad \text{(H1)}$$

so these $p^3$ matrices form a group $H_p$ under multiplication, with identity $U(0, 0, 0) = I$ and $U(a, b, c)^{-1} = U(-a, -b, -c + ab)$. It is the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$, which is a Sylow $p$-subgroup of $GL_3(\mathbb{F}_p)$ ([[grp.sylow.sylow-of-gl]]). It is a semidirect product. By (H1), $U(a, b, c) \mapsto a$ is a homomorphism from $H_p$ onto the additive group $\mathbb{F}_p$, and its kernel is $N = \lbrace U(0, b, c) : b, c \in \mathbb{F}_p \rbrace$, which is therefore normal ([[grp.homs.kernel-normal]]); by (H1) again, $U(0, b, c)\, U(0, b', c') = U(0, b + b', c + c')$, so $N \cong C_p \times C_p$. By (H1), $U(1, 0, 0)^a = U(a, 0, 0)$, so $\langle U(1, 0, 0) \rangle = \lbrace U(a, 0, 0) : a \in \mathbb{F}_p \rbrace \cong C_p$; it meets $N$ only in $I$, and $U(a, b, c) = U(0, b, c)\, U(a, 0, 0)$ by (H1), so $N \langle U(1, 0, 0) \rangle = H_p$. By (H1) and the formula for the inverse

$$U(1, 0, 0)\, U(0, b, c)\, U(1, 0, 0)^{-1} = U(0,\ b,\ c + b),$$

a shear of $\mathbb{F}_p^2$, of order $p$. For $p = 2$ this is the group of Case 2 of [[grp.zoo.pair-matrices-and-unitriangular]], which is $D_4$.

<!-- unit: kind=theorem id=grp.zoo.affine-group-of-fp check=attacked -->
**Theorem (the affine group of $\mathbb{F}_p$ and its subgroups $G_U$).** Let $p$ be a prime.

1. The maps $f_{c,k}$ ($c \in \mathbb{F}_p^\times$, $k \in \mathbb{F}_p$) are $p(p-1)$ distinct permutations of $\mathbb{F}_p$, and they form a group $\mathrm{Aff}(\mathbb{F}_p)$ under composition, with product (F1) and $f_{c,k}^{-1} = f_{c^{-1},\, -c^{-1}k}$.
2. The *multiplier map* $\lambda(f_{c,k}) = c$ is a surjective homomorphism $\mathrm{Aff}(\mathbb{F}_p) \to \mathbb{F}_p^\times$ whose kernel is the group $T$ of translations, cyclic of order $p$. So $T$ is normal and $\mathrm{Aff}(\mathbb{F}_p)/T \cong \mathbb{F}_p^\times$. Conjugation acts on $T$ by
$$f_{c,k}\, t_s\, f_{c,k}^{-1} = t_{cs}, \qquad \text{(F3)}$$
and conjugating by a translation moves the constant term:
$$t_s\, f_{c,k}\, t_s^{-1} = f_{c,\ k + (1 - c)s} . \qquad \text{(F4)}$$
3. Let $U \le \mathbb{F}_p^\times$ be a subgroup of order $d$. Then $G_U = \lbrace f_{c,k} : c \in U \rbrace$ is a subgroup of order $pd$. It is the internal semidirect product of $T$ by $M_U = \lbrace m_c : c \in U \rbrace \cong U$, with $m_c$ acting on $T \cong \mathbb{Z}/p$ as multiplication by $c$. It is non-abelian exactly when $d > 1$.
4. $\mathbb{F}_p^\times$ is cyclic of order $p - 1$, so for each $d$ dividing $p - 1$ there is exactly one subgroup $U$ of order $d$, and one group $G_U$ of order $pd$.
5. Each $f_{c,k}$ with $c \ne 1$ fixes exactly one point of $\mathbb{F}_p$, namely $x_0 = k(1 - c)^{-1}$; it equals $t_{x_0}\, m_c\, t_{x_0}^{-1}$, and its order is the order of $c$ in $\mathbb{F}_p^\times$.

The case $U = \lbrace 1, 2, 4 \rbrace \le \mathbb{F}_7^\times$ is $C_7 \rtimes C_3$, with $a = t_1$ and $b = m_2$; the case $U = \mathbb{F}_5^\times$ is $F_{20}$.

<!-- unit: kind=theorem id=grp.zoo.c7-c3-data-sheet check=attacked,script -->
**Theorem (data sheet of $C_7 \rtimes C_3$).** Let $G = C_7 \rtimes C_3$ with $a$ and $b$ as in [[grp.zoo.c7-c3]], so $a$ has order $7$, $b$ has order $3$, $bab^{-1} = a^2$ and $ba = a^2 b$.

| | |
|---|---|
| Elements | $a^i b^j$ for $0 \le i \le 6$, $0 \le j \le 2$; as a map, $a^i b^j$ is $x \mapsto 2^j x + i$ |
| Orders | $e$: $1$; the six $a^i$ with $i \ne 0$: $7$; the fourteen $a^i b$ and $a^i b^2$: $3$ |
| Number of elements of order $1, 3, 7$ | $1, 14, 6$ |
| Classes | $\lbrace e \rbrace$, $\lbrace a, a^2, a^4 \rbrace$, $\lbrace a^3, a^5, a^6 \rbrace$, $\lbrace a^i b : 0 \le i \le 6 \rbrace$, $\lbrace a^i b^2 : 0 \le i \le 6 \rbrace$ |
| Class equation | $21 = 1 + 3 + 3 + 7 + 7$ |
| Centre | $\lbrace e \rbrace$ |
| Derived subgroup | $\langle a \rangle$, with quotient cyclic of order $3$ |
| Subgroups (ten) | $\lbrace e \rbrace$; seven of order $3$, the $\langle a^i b \rangle$ for $0 \le i \le 6$, which are the stabilisers of the seven points of $\mathbb{Z}/7$; $\langle a \rangle$; $G$ |
| Normal subgroups (three) | $\lbrace e \rbrace$, $\langle a \rangle$, $G$ |

<!-- unit: kind=theorem id=grp.zoo.f20-data-sheet check=attacked,script -->
**Theorem (data sheet of $F_{20}$).** In $F_{20}$, the maps $f_{c,k}$ of $\mathbb{F}_5$, let $T = \lbrace t_k \rbrace$ be the translations and $D = \lbrace f_{1,k}, f_{4,k} : k \in \mathbb{F}_5 \rbrace$ the maps $x \mapsto \pm x + k$.

| | |
|---|---|
| Elements | $f_{c,k}$ with $c \in \lbrace 1, 2, 3, 4 \rbrace$, $k \in \mathbb{F}_5$; with $t = t_1$ and $m = m_2$, $f_{2^j, k} = t^k m^j$ |
| Orders | $e$: $1$; $t_k$ with $k \ne 0$: $5$; $f_{4,k}$: $2$; $f_{2,k}$ and $f_{3,k}$: $4$ |
| Number of elements of order $1, 2, 4, 5$ | $1, 5, 10, 4$ |
| Classes | $\lbrace e \rbrace$; $\lbrace t_1, t_2, t_3, t_4 \rbrace$; for each $c \in \lbrace 2, 3, 4 \rbrace$ the five maps $f_{c,k}$ |
| Class equation | $20 = 1 + 4 + 5 + 5 + 5$ |
| Centre | $\lbrace e \rbrace$ |
| Derived subgroup | $T$, with quotient cyclic of order $4$ |
| Subgroups (fourteen) | $\lbrace e \rbrace$; five of order $2$, the $\lbrace e, f_{4,k} \rbrace$; five of order $4$, all cyclic, which are the stabilisers of the five points; $T$; $D$, of order $10$ and isomorphic to $D_5$; $F_{20}$ |
| Normal subgroups (four) | $\lbrace e \rbrace$, $T$, $D$, $F_{20}$ |

<!-- unit: kind=theorem id=grp.zoo.f20-not-dicyclic check=attacked,script -->
**Theorem ($F_{20}$ and $\mathrm{Dic}_5$: two groups $C_5 \rtimes C_4$).** Let $\mathrm{Dic}_5$ be the dicyclic group of order $20$ ([[grp.zoo.dicn]]). By part 3 of [[grp.zoo.dicn-small-and-odd-cases]], $\mathrm{Dic}_5 = \langle \gamma \rangle \rtimes \langle \beta \rangle$ with $\gamma$ of order $5$, $\beta$ of order $4$ and $\beta \gamma \beta^{-1} = \gamma^{-1}$: $C_4$ acts on $C_5$ by inversion, an automorphism of order $2$. (That theorem calls these elements $c$ and $b$; they are renamed here because $c$ is a multiplier and $b$ a generator of $C_7 \rtimes C_3$ in this lesson.) And $F_{20} = T \rtimes \langle m \rangle$ with $m$ acting by multiplication by $2$, an automorphism of order $4$. Both actions are non-trivial, and the two groups are not isomorphic:

1. $Z(F_{20}) = \lbrace e \rbrace$, while $Z(\mathrm{Dic}_5) = \lbrace e, \beta^2 \rbrace$ has order $2$;
2. $F_{20}$ has five elements of order $2$, while $\mathrm{Dic}_5$ has one, $\beta^2$.

<!-- unit: kind=theorem id=grp.zoo.heisenberg-p-data-sheet check=attacked -->
**Theorem (data sheet of $H_p$).** Let $p$ be a prime and let $Z_0 = \lbrace U(0, 0, z) : z \in \mathbb{F}_p \rbrace$, the matrices whose only free entry is the corner.

1. *Commutators.* $[U(a, b, c),\, U(a', b', c')] = U(0,\ 0,\ ab' - a'b)$. Every commutator lies in $Z_0$.
2. *Centre.* $Z(H_p) = Z_0$, cyclic of order $p$.
3. *Derived subgroup.* $H_p' = Z_0$. So the centre and the derived subgroup coincide.
4. *Central quotient.* $U(a, b, c) \mapsto (a, b)$ induces an isomorphism $H_p / Z_0 \cong \mathbb{F}_p^2 \cong C_p \times C_p$.
5. *Classes.* The $p$ elements of $Z_0$ are classes of size $1$. The class of an element $x \notin Z_0$ is the coset $x Z_0$, of size $p$. So $H_p$ has $p + (p^3 - p)/p = p^2 + p - 1$ conjugacy classes.

<!-- unit: kind=theorem id=grp.zoo.heisenberg-p-exponent check=attacked -->
**Theorem (powers in $H_p$).** For every $U(a, b, c) \in H_p$ and every integer $n \ge 0$,

$$U(a, b, c)^n = U\!\left(na,\ nb,\ nc + \binom{n}{2} ab\right), \qquad \binom{n}{2} = \frac{n(n-1)}{2} .$$

Consequently:

1. If $p$ is odd, every element of $H_p$ other than $I$ has order $p$. So $H_p$ is a non-abelian group of order $p^3$ in which every non-identity element has order $p$.
2. If $p = 2$, then $U(a, b, c)^2 = U(0, 0, ab)$: the two elements $U(1, 1, 0)$ and $U(1, 1, 1)$ have order $4$ and the other five non-identity elements have order $2$. The group $H_2$ is isomorphic to $D_4$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.affine-group-of-fp.proof-compose-affine-maps of=grp.zoo.affine-group-of-fp check=attacked -->
**Proof of the theorem on the affine group.**

*Idea.* Composing two maps $x \mapsto cx + k$ gives another, and the multiplier of the composite is the product of the multipliers. Everything follows from that one formula, (F1).

*Part 1.* For $c \ne 0$ the map $f_{c^{-1}, -c^{-1}k}$ undoes $f_{c,k}$: by (F1), $f_{c,k} f_{c^{-1}, -c^{-1}k} = f_{1,\ c(-c^{-1}k) + k} = f_{1,0}$, and $f_{c^{-1}, -c^{-1}k} f_{c,k} = f_{1,\ c^{-1}k - c^{-1}k} = f_{1,0}$, the identity map. So each $f_{c,k}$ is a permutation of $\mathbb{F}_p$. Different pairs give different maps, because $f_{c,k}(0) = k$ and $f_{c,k}(1) - f_{c,k}(0) = c$ recover the pair from the map. There are $p - 1$ choices of $c$ and $p$ of $k$, so $p(p-1)$ maps. By (F1) the composite of two of them is $f_{cc', ck' + k}$, and $cc' \ne 0$ because $\mathbb{F}_p$ is a field. So the set contains the identity $f_{1,0}$ and is closed under composition and inverses; composition of maps is associative. It is a subgroup of the group of permutations of $\mathbb{F}_p$.

*Part 2.* (F1) gives $\lambda(fg) = \lambda(f)\lambda(g)$, so $\lambda$ is a homomorphism, and $\lambda(m_c) = c$ shows it is surjective. Its kernel is the set of maps with multiplier $1$, the translations $T$, so $T$ is normal ([[grp.homs.kernel-normal]]) and $\mathrm{Aff}(\mathbb{F}_p)/T \cong \mathbb{F}_p^\times$ ([[grp.homs.first-isomorphism]]). By (F1), $t_s t_{s'} = t_{s + s'}$, so $t_s \mapsto s$ is an isomorphism $T \cong \mathbb{Z}/p$, and $T$ is cyclic of order $p$. For (F3), apply (F1) twice: $f_{c,k}\, t_s = f_{c,\ cs + k}$, and then $f_{c,\, cs + k}\, f_{c^{-1}, -c^{-1}k} = f_{1,\ -k + cs + k} = t_{cs}$. For (F4): $t_s f_{c,k} = f_{c,\ k + s}$ and $f_{c,\, k + s}\, t_{-s} = f_{c,\ -cs + k + s} = f_{c,\ k + (1 - c)s}$.

*Part 3.* $G_U = \lambda^{-1}(U)$ is the preimage of a subgroup under a homomorphism, so it is a subgroup; it has $p$ elements for each $c \in U$, so $pd$ elements. It contains $T$, which is normal in it because it is normal in $\mathrm{Aff}(\mathbb{F}_p)$. By (F1), $m_c m_{c'} = m_{cc'}$, so $M_U$ is a subgroup and $m_c \mapsto c$ is an isomorphism $M_U \cong U$. A map in $T \cap M_U$ has multiplier $1$ and constant term $0$, so $T \cap M_U = \lbrace e \rbrace$. By (F1), $t_k m_c = f_{c,k}$, so $T M_U = G_U$. Hence $G_U$ is the internal semidirect product $T \rtimes M_U$ ([[grp.products.internal-semidirect-product]]), and by (F3) $m_c$ acts on $T$ by $t_s \mapsto t_{cs}$. If $d = 1$ then $G_U = T$ is abelian. If $d > 1$ choose $c \in U$ with $c \ne 1$; by (F1), $m_c t_1 = f_{c,c}$ and $t_1 m_c = f_{c,1}$, and these differ because $c \ne 1$. So $G_U$ is not abelian.

*Part 4.* The non-zero elements of a field form a group under multiplication whose finite subgroups are cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]), so $\mathbb{F}_p^\times$ is cyclic of order $p - 1$. A cyclic group of order $p - 1$ has exactly one subgroup of each order $d$ dividing $p - 1$ ([[grp.foundations.subgroups-of-cyclic]]).

*Part 5.* Let $c \ne 1$. Then $f_{c,k}(x) = x$ means $(1 - c)x = k$, and $1 - c$ is a non-zero element of the field $\mathbb{F}_p$, so there is exactly one solution, $x_0 = k(1 - c)^{-1}$. Next, $t_{x_0} m_c t_{x_0}^{-1}(x) = c(x - x_0) + x_0 = cx + (1 - c)x_0 = cx + k$, so $f_{c,k} = t_{x_0} m_c t_{x_0}^{-1}$. Conjugate elements have the same order, and $m_c^n = m_{c^n}$ by (F1), which is the identity exactly when $c^n = 1$. So the order of $f_{c,k}$ is the order of $c$ in $\mathbb{F}_p^\times$. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]], [[grp.products.internal-semidirect-product]], [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.foundations.subgroups-of-cyclic]].
*Packaging.* Direct.

The same computation can be done with the matrices $\begin{pmatrix} c & k \\ 0 & 1 \end{pmatrix}$ acting on columns with entries $x, 1$: the product of two such matrices is the matrix of the composite. That is the same idea in other packaging, not a second proof.

<!-- unit: kind=proof id=grp.zoo.c7-c3-data-sheet.proof-conjugate-the-translation of=grp.zoo.c7-c3-data-sheet check=attacked,script -->
**Proof A of the data sheet of $C_7 \rtimes C_3$: conjugate in the model.**

*Idea.* In the model by maps of $\mathbb{Z}/7$, two conjugation formulas give every class: a multiplication scales a translation, (F3), and a translation moves the constant term of any other map through all of $\mathbb{Z}/7$, (F4).

$G$ is the group $G_U$ of [[grp.zoo.affine-group-of-fp]] for $p = 7$ and $U = \lbrace 1, 2, 4 \rbrace$, the subgroup of order $3$ of $\mathbb{F}_7^\times$ ($2^3 = 8 \equiv 1$), with $a = t_1$ and $b = m_2$. By (F1), $a^i b^j = t_i m_{2^j} = f_{2^j, i}$. By (F3), $b a b^{-1} = t_2 = a^2$; multiplying on the right by $b$ gives $ba = a^2 b$.

*Orders.* For $i \ne 0$, $a^i = t_i$ and $t_i^n = t_{ni}$ by (F1), which is the identity exactly when $7$ divides $n$; so $a^i$ has order $7$. The other fourteen non-identity elements are $f_{c,k}$ with $c \in \lbrace 2, 4 \rbrace$. By part 5 of [[grp.zoo.affine-group-of-fp]] each has the order of $c$ in $\mathbb{F}_7^\times$, which is $3$, since $2^3 = 8 \equiv 1$, $4^3 = 64 \equiv 1$ and neither $2$ nor $4$ is $1$.

*Classes.* By (F3), every conjugate of $t_s$ is $t_{cs}$ with $c = \lambda(g) \in \lbrace 1, 2, 4 \rbrace$, and all three values occur. So the class of $a = t_1$ is $\lbrace t_1, t_2, t_4 \rbrace = \lbrace a, a^2, a^4 \rbrace$ and the class of $a^3 = t_3$ is $\lbrace t_3, t_6, t_5 \rbrace$ ($3 \cdot 4 = 12 \equiv 5$). For $f_{c,k}$ with $c \ne 1$: the multiplier map $\lambda$ is a homomorphism to an abelian group, so $\lambda(g f g^{-1}) = \lambda(g)\lambda(f)\lambda(g)^{-1} = \lambda(f)$, and every conjugate of $f_{c,k}$ has multiplier $c$. Conversely, by (F4), conjugating by $t_s$ gives $f_{c,\ k + (1 - c)s}$, and as $s$ runs through $\mathbb{Z}/7$ so does $(1 - c)s$, because $1 - c \ne 0$. So the class of $f_{c,k}$ is the set of all seven maps with multiplier $c$: the $a^i b = f_{2,i}$ for $c = 2$ and the $a^i b^2 = f_{4,i}$ for $c = 4$. The sizes are $1, 3, 3, 7, 7$.

*Centre.* An element is central exactly when its class is a single element. Only the class $\lbrace e \rbrace$ is, so $Z(G) = \lbrace e \rbrace$.

*Subgroups.* The order of a subgroup divides $21$ ([[grp.cosets.lagrange]]), so it is $1$, $3$, $7$ or $21$. A subgroup of order $7$ has seven elements, each of order dividing $7$ by [[grp.cosets.lagrange]], so it consists of $e$ and six elements of order $7$; there are only six, all in $\langle a \rangle$, so $\langle a \rangle$ is the only subgroup of order $7$. A subgroup of order $3$ is cyclic, generated by any of its two elements of order $3$, and two different subgroups of order $3$ meet only in $e$; so the fourteen elements of order $3$ give $14 / 2 = 7$ subgroups of order $3$. By (F1), $(a^i b)^2 = f_{2,i} f_{2,i} = f_{4, 3i}$, so $\langle a^i b \rangle = \lbrace e, f_{2,i}, f_{4,3i} \rbrace$; these seven subgroups are different, since each contains exactly one map with multiplier $2$. The map $f_{2,i}$ fixes exactly the point $i(1 - 2)^{-1} = -i$ (part 5), so $\langle a^i b \rangle$ lies in the stabiliser of $-i$. That stabiliser contains no translation other than $e$, and no map $f_{c,k}$ with $c \ne 1$ other than the two that fix $-i$; so it is exactly $\langle a^i b \rangle$. In all, $1 + 7 + 1 + 1 = 10$ subgroups.

*Normal subgroups.* A subgroup is normal exactly when it is a union of classes ([[grp.cosets.normal-union-of-classes]]). $\langle a \rangle = \lbrace e \rbrace \cup \lbrace a, a^2, a^4 \rbrace \cup \lbrace a^3, a^5, a^6 \rbrace$ is. A subgroup of order $3$ contains $e$ and two elements of order $3$, whose classes have seven elements each, so it is not. So the normal subgroups are $\lbrace e \rbrace$, $\langle a \rangle$ and $G$.

*Derived subgroup.* $[b, a] = bab^{-1}a^{-1} = a^2 a^{-1} = a$, so $a$ lies in the derived subgroup and $\langle a \rangle \le G'$. The quotient $G/\langle a \rangle$ has order $3$, so it is abelian, and $G' \le \langle a \rangle$ ([[grp.solvable.derived-subgroup]]). So $G' = \langle a \rangle$. $\blacksquare$

*Uses.* [[grp.zoo.affine-group-of-fp]], [[grp.cosets.lagrange]], [[grp.cosets.normal-union-of-classes]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct computation in a model.

<!-- unit: kind=proof id=grp.zoo.c7-c3-data-sheet.proof-centralisers-and-sylow of=grp.zoo.c7-c3-data-sheet check=attacked,script -->
**Proof B of the numbers on the data sheet: only the order and non-commutativity.**

*Idea.* Use no model at all. In any non-abelian group of order $21$, the Sylow count forces one subgroup of order $7$, the centre must be trivial, and the size of each class is the index of a centraliser, which is pinned down by the element's order.

Let $G$ be any non-abelian group of order $21$.

*Elements of order $7$.* The number of subgroups of order $7$ is $1$ modulo $7$ and divides $3$ ([[grp.sylow.counting]]), so it is $1$. Let $P$ be that subgroup. Any element of order $7$ generates a subgroup of order $7$, so it lies in $P$: there are exactly six elements of order $7$. The other fourteen non-identity elements have order dividing $21$ ([[grp.cosets.lagrange]]), not $7$, and not $21$ (an element of order $21$ would make $G$ cyclic, hence abelian). So they have order $3$.

*Centre.* $|Z(G)|$ divides $21$ and is not $21$. If it were $3$ or $7$, then $G/Z(G)$ would have prime order, so it would be cyclic, and $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $Z(G) = \lbrace e \rbrace$.

*Classes.* The class of $x$ has $[G : C_G(x)]$ elements, by [[grp.actions.orbit-stabiliser]] applied to conjugation. If $x$ has order $7$, then $C_G(x)$ contains the cyclic group $P$, so its order is divisible by $7$; it is not all of $G$, since $x$ is not central; so $|C_G(x)| = 7$ and the class of $x$ has $3$ elements. If $x$ has order $3$, then $C_G(x)$ contains $\langle x \rangle$, so its order is divisible by $3$, and again it is not $G$; so it is $3$ and the class of $x$ has $7$ elements. The six elements of order $7$ therefore make two classes of size $3$, and the fourteen elements of order $3$ two classes of size $7$: $21 = 1 + 3 + 3 + 7 + 7$.

*Subgroups and normal subgroups.* As in Proof A, the fourteen elements of order $3$ give seven subgroups of order $3$, and $P$ is the only subgroup of order $7$: ten subgroups in all. A normal subgroup is a union of classes including $\lbrace e \rbrace$ ([[grp.cosets.normal-union-of-classes]]), and its order divides $21$. The sums of $1$ with some of $3, 3, 7, 7$ are $1, 4, 7, 8, 11, 14, 15, 18, 21$; of these only $1$, $7 = 1 + 3 + 3$ and $21$ divide $21$. So the normal subgroups are $\lbrace e \rbrace$, $P$ and $G$.

*Derived subgroup.* $G/P$ has order $3$, so it is abelian and $G' \le P$ ([[grp.solvable.derived-subgroup]]). $G' \ne \lbrace e \rbrace$ because $G$ is not abelian, and $P$ has prime order, so $G' = P$. $\blacksquare$

*Uses.* [[grp.sylow.counting]], [[grp.cosets.lagrange]], [[grp.cosets.quotient-by-centre-cyclic]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.normal-union-of-classes]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct; a case analysis by element order.

**Comparing the two proofs.** They rest on different ideas. Proof A computes inside one concrete group, so it names every class and every subgroup, and identifies the subgroups of order $3$ as point stabilisers; it generalises at once to every group $G_U$ of [[grp.zoo.affine-group-of-fp]] (Exercise 15). Proof B uses only that $G$ has order $21$ and is not abelian, so it shows that the numbers on the sheet are forced for every such group, before anyone knows there is only one; it cannot say which elements lie in which class. Proof B generalises to every non-abelian group of order $pq$ with $p < q$ primes.

<!-- unit: kind=proof id=grp.zoo.f20-data-sheet.proof-fixed-points-of-affine-maps of=grp.zoo.f20-data-sheet check=attacked,script -->
**Proof of the data sheet of $F_{20}$.**

*Idea.* A map outside the translations fixes exactly one point of $\mathbb{F}_5$ and is a multiplication centred at that point. Its order is the order of its multiplier, and the subgroups it generates are the stabilisers of points.

$F_{20}$ is $\mathrm{Aff}(\mathbb{F}_5)$ of [[grp.zoo.affine-group-of-fp]], with multiplier map $\lambda$ onto $\mathbb{F}_5^\times = \lbrace 1, 2, 3, 4 \rbrace$. In $\mathbb{F}_5^\times$ the powers of $2$ are $2, 4, 3, 1$, so $2$ and $3$ have order $4$ and $4$ has order $2$ ($4^2 = 16 \equiv 1$). By (F1), $t^k m^j = t_k m_{2^j} = f_{2^j, k}$.

*Orders.* A translation $t_k$ with $k \ne 0$ has order $5$, since $t_k^n = t_{nk}$. By part 5 of [[grp.zoo.affine-group-of-fp]], $f_{c,k}$ with $c \ne 1$ has the order of $c$: $2$ for the five maps $f_{4,k}$, and $4$ for the ten maps $f_{2,k}$, $f_{3,k}$. So there are $1, 5, 10, 4$ elements of orders $1, 2, 4, 5$.

*Classes.* By (F3), the conjugates of $t_s$ are the $t_{cs}$ for all $c \in \mathbb{F}_5^\times$, so the four translations other than $e$ form one class. As in Proof A for order $21$, conjugation keeps the multiplier, because $\lambda$ maps to an abelian group, and by (F4) conjugating $f_{c,k}$ ($c \ne 1$) by the translations gives all five $f_{c,k'}$. So the classes are $\lbrace e \rbrace$, the four translations, and for each $c \in \lbrace 2, 3, 4 \rbrace$ the five maps with multiplier $c$.

*Centre.* Only $\lbrace e \rbrace$ is a class of one element, so $Z(F_{20}) = \lbrace e \rbrace$.

*Derived subgroup.* By (F3), $[m, t] = m t m^{-1} t^{-1} = t_2 t_{-1} = t_1$, so $t \in F_{20}'$ and $T \le F_{20}'$. The quotient $F_{20}/T \cong \mathbb{F}_5^\times$ is abelian, so $F_{20}' \le T$ ([[grp.solvable.derived-subgroup]]). So $F_{20}' = T$, and the quotient is $\mathbb{F}_5^\times$, cyclic of order $4$.

*Subgroups.* Their orders divide $20$ ([[grp.cosets.lagrange]]).

- *Order $5$.* A subgroup of order $5$ consists of $e$ and four elements of order $5$; there are only four, the non-identity translations. So $T$ is the only one.
- *Order $2$.* One for each element of order $2$: the five $\lbrace e, f_{4,k} \rbrace$.
- *Order $4$.* Let $K$ have order $4$. $K \cap T$ is a subgroup of both, so its order divides $4$ and $5$, and $K \cap T = \lbrace e \rbrace$. So $\lambda$ restricted to $K$ has trivial kernel and maps $K$ onto a subgroup of order $4$ of $\mathbb{F}_5^\times$, which is all of it. In particular $K$ contains a map $f$ with multiplier $2$, which has order $4$, so $K = \langle f \rangle$ is cyclic. Now read off the fixed point: $f$ fixes exactly one point $x_0$, so every power of $f$ fixes $x_0$, and $K$ lies in the stabiliser of $x_0$. The translations carry $0$ to every point, so the action on $\mathbb{F}_5$ is transitive and that stabiliser has $20 / 5 = 4$ elements ([[grp.actions.orbit-stabiliser]]). So $K$ is the stabiliser of $x_0$. Conversely every stabiliser has order $4$, and different points have different stabilisers, since the stabiliser of $x_0$ contains the map $x \mapsto -x + 2x_0$, which fixes no other point. So there are exactly five subgroups of order $4$, the five stabilisers, all cyclic.
- *Order $10$.* Let $K$ have order $10$. If $K \cap T$ were $\lbrace e \rbrace$, then $\lambda$ would be injective on $K$, which is impossible since $10 > 4$. So $K \cap T$ has order $5$ and equals $T$. Then $\lambda(K) = K/T$ has order $2$, so it is $\lbrace 1, 4 \rbrace$, and $K \subseteq \lambda^{-1}(\lbrace 1, 4 \rbrace) = D$. Both have ten elements, so $K = D$. That $D \cong D_5$ is [[grp.zoo.eg-dihedral-inside-affine-group]].

In all, $1 + 5 + 5 + 1 + 1 + 1 = 14$ subgroups.

*Normal subgroups.* $T$ is the kernel of $\lambda$, and $D$ is the preimage under $\lambda$ of a subgroup of the abelian group $\mathbb{F}_5^\times$; both are normal. A subgroup of order $2$ or $4$ contains a map $f_{c,k}$ with $c \ne 1$ but not the whole class of five maps with multiplier $c$, so it is not a union of classes and not normal ([[grp.cosets.normal-union-of-classes]]). So there are exactly four normal subgroups. $\blacksquare$

*Uses.* [[grp.zoo.affine-group-of-fp]], [[grp.cosets.lagrange]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.normal-union-of-classes]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct; the subgroups are sorted by order.

<!-- unit: kind=proof id=grp.zoo.f20-not-dicyclic.proof-compare-centres of=grp.zoo.f20-not-dicyclic check=attacked,script -->
**Proof A: compare the centres.**

*Idea.* An isomorphism carries the centre onto the centre. In $\mathrm{Dic}_5$ the element $\beta^2$ acts on $C_5$ as the identity and commutes with $\beta$, so it is central; in $F_{20}$ nothing but $e$ is.

$Z(F_{20}) = \lbrace e \rbrace$ by [[grp.zoo.f20-data-sheet]]. In $\mathrm{Dic}_5 = \langle \gamma \rangle \rtimes \langle \beta \rangle$, with $\gamma$ of order $5$, $\beta$ of order $4$ and $\beta \gamma \beta^{-1} = \gamma^{-1}$ as in [[grp.zoo.f20-not-dicyclic]], every element is $\gamma^i \beta^j$ with $0 \le i \le 4$, $0 \le j \le 3$. From $\beta \gamma \beta^{-1} = \gamma^{-1}$ we get $\beta^j \gamma\, \beta^{-j} = \gamma^{(-1)^j}$. The element $\gamma^i \beta^j$ commutes with $\gamma$ exactly when $\beta^j \gamma \beta^{-j} = \gamma$, that is when $j$ is even. It commutes with $\beta$ exactly when $\beta\, \gamma^i \beta^{-1} = \gamma^i$, that is $\gamma^{-i} = \gamma^i$, that is $\gamma^{2i} = e$, that is $i = 0$, since $\gamma$ has order $5$. An element commuting with the generators $\gamma$ and $\beta$ commutes with everything, so $Z(\mathrm{Dic}_5) = \lbrace e, \beta^2 \rbrace$. If there were an isomorphism $\varphi : F_{20} \to \mathrm{Dic}_5$, then $\varphi(Z(F_{20})) = Z(\mathrm{Dic}_5)$, since being central is defined by the multiplication alone; but the two centres have $1$ and $2$ elements. $\blacksquare$

*Uses.* [[grp.zoo.f20-data-sheet]], [[grp.zoo.dicn-small-and-odd-cases]].
*Packaging.* Contradiction, by an invariant.

<!-- unit: kind=proof id=grp.zoo.f20-not-dicyclic.proof-count-involutions of=grp.zoo.f20-not-dicyclic check=attacked,script -->
**Proof B: count the elements of order $2$.**

*Idea.* An isomorphism carries elements of order $2$ to elements of order $2$; count them.

$F_{20}$ has five, the maps $x \mapsto -x + k$ ([[grp.zoo.f20-data-sheet]]). In $\mathrm{Dic}_5$, with $\gamma$ and $\beta$ as in [[grp.zoo.f20-not-dicyclic]], take $\gamma^i \beta^j$. If $j = 0$ its order is $1$ or $5$. If $j = 2$: $\beta^2$ is central (Proof A) of order $2$, and $\gamma^i$ commutes with it, so $\gamma^i \beta^2$ has order $2$ when $i = 0$ and order $10$ otherwise. If $j$ is odd: $(\gamma^i \beta^j)^2 = \gamma^i (\beta^j \gamma^i \beta^{-j}) \beta^{2j} = \gamma^i \gamma^{-i} \beta^{2j} = \beta^{2j} = \beta^2 \ne e$, since $2j \equiv 2$ modulo $4$; so $\gamma^i \beta^j$ has order $4$. So $\beta^2$ is the only element of order $2$, and the groups are not isomorphic. $\blacksquare$

*Uses.* [[grp.zoo.f20-data-sheet]], [[grp.zoo.dicn-small-and-odd-cases]].
*Packaging.* Contradiction, by an invariant.

**Comparing the two proofs.** Both distinguish the groups by an invariant, so by the standard of this library they are one idea with two invariants. The centre says more about why the groups differ: the elements of the acting group $C_4$ that act on $C_5$ as the identity commute with $C_5$ and, $C_4$ being abelian, with $C_4$, so they are central. Inversion has the kernel $\lbrace e, \beta^2 \rbrace$, while multiplication by $2$ is faithful. The count of involutions is quicker to read off a table. It does not separate every pair of groups of order $20$: the numbers of elements of order $2$ in $C_{20}$, $C_{10} \times C_2$, $D_{10}$, $\mathrm{Dic}_5$ and $F_{20}$ are $1$, $3$, $11$, $1$ and $5$, so $C_{20}$ and $\mathrm{Dic}_5$ tie. It does single out $F_{20}$ among these five, and together with whether the group is abelian it tells all five apart. (These five are in fact all the groups of order $20$ up to isomorphism; that classification is not proved in this lesson and nothing here depends on it.)

<!-- unit: kind=proof id=grp.zoo.heisenberg-p-data-sheet.proof-commutators-land-in-the-corner of=grp.zoo.heisenberg-p-data-sheet check=attacked -->
**Proof of the data sheet of $H_p$.**

*Idea.* By (H1), $xy$ and $yx$ agree except in the corner, and they differ there by $ab' - a'b$. That difference is the commutator, and corner matrices commute with everything.

Let $x = U(a, b, c)$ and $y = U(a', b', c')$.

*Part 1.* By (H1), $xy = U(a + a', b + b', c + c' + ab')$ and $yx = U(a + a', b + b', c + c' + a'b)$. Also by (H1), $U(0, 0, z)\, U(\alpha, \beta, \gamma) = U(\alpha, \beta, \gamma + z) = U(\alpha, \beta, \gamma)\, U(0, 0, z)$, because both cross terms are products with a zero entry. So the corner matrices commute with everything, and $U(0, 0, z) U(0, 0, z') = U(0, 0, z + z')$. Hence $xy = U(0, 0, ab' - a'b)\, yx$, and $[x, y] = xy(yx)^{-1} = U(0, 0, ab' - a'b)$.

*Part 2.* The corner matrices are central by part 1. Conversely, if $x$ is central then $ab' - a'b = 0$ for all $a', b'$; with $(a', b') = (1, 0)$ this gives $b = 0$, and with $(a', b') = (0, 1)$ it gives $a = 0$. So $Z(H_p) = Z_0$, and $z \mapsto U(0, 0, z)$ is an isomorphism from $\mathbb{Z}/p$ onto it.

*Part 3.* Every commutator lies in $Z_0$, so $H_p' \le Z_0$; and $[U(1, 0, 0), U(0, 1, 0)] = U(0, 0, 1)$ generates $Z_0$. So $H_p' = Z_0$.

*Part 4.* By (H1), $\pi : U(a, b, c) \mapsto (a, b)$ is a homomorphism onto the additive group $\mathbb{F}_p^2$, with kernel $Z_0$. By [[grp.homs.first-isomorphism]], $H_p / Z_0 \cong \mathbb{F}_p^2 \cong C_p \times C_p$.

*Part 5.* For $g \in H_p$, $g x g^{-1} = [g, x]\, x$. If $x \notin Z_0$ then $(a, b) \ne (0, 0)$, and as $g = U(a_g, b_g, c_g)$ varies, $[g, x] = U(0, 0, a_g b - a b_g)$, where $a_g b - a b_g$ takes every value in $\mathbb{F}_p$: if $b \ne 0$ take $b_g = 0$ and $a_g$ arbitrary, and if $a \ne 0$ take $a_g = 0$ and $b_g$ arbitrary. So the class of $x$ is $Z_0 x = x Z_0$, of size $p$. The $p^3 - p$ non-central elements fall into $(p^3 - p)/p = p^2 - 1$ classes, and with the $p$ central classes there are $p^2 + p - 1$. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.solvable.derived-subgroup]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.heisenberg-p-exponent.proof-one-plus-nilpotent-binomial of=grp.zoo.heisenberg-p-exponent check=attacked -->
**Proof A of the power formula: one plus a nilpotent matrix.**

*Idea.* Write $U(a, b, c) = I + N$ with $N$ strictly upper triangular. Then $N^3 = 0$ and $I$ commutes with $N$, so the binomial theorem for $(I + N)^n$ stops after three terms.

Let $N = U(a, b, c) - I$, the matrix with $a$ in place $(1, 2)$, $b$ in place $(2, 3)$, $c$ in place $(1, 3)$ and zeros elsewhere. Multiplying out, $N^2$ has the single entry $ab$ in place $(1, 3)$, and $N^3 = 0$. Since $I$ commutes with $N$, the binomial theorem holds for $(I + N)^n$, and the terms with $N^k$ for $k \ge 3$ vanish:

$$(I + N)^n = I + nN + \binom{n}{2} N^2 ,$$

which is the formula, entry by entry. (For $n = 0$ and $n = 1$ the coefficient $\binom{n}{2}$ is $0$, so the formula holds there too.)

*Odd $p$.* Take $n = p$. Then $pa = pb = pc = 0$ in $\mathbb{F}_p$, and $\binom{p}{2} = p \cdot \frac{p - 1}{2}$ with $\frac{p-1}{2}$ a whole number, so $\binom{p}{2} ab = 0$ too. So $U(a, b, c)^p = I$, and an element other than $I$ has order dividing $p$ and not $1$, that is order $p$. The group is not abelian: $U(1, 0, 0) U(0, 1, 0) = U(1, 1, 1)$ while $U(0, 1, 0) U(1, 0, 0) = U(1, 1, 0)$.

*$p = 2$.* Take $n = 2$: $2a = 2b = 2c = 0$ and $\binom{2}{2} = 1$, so $U(a, b, c)^2 = U(0, 0, ab)$. This is $I$ unless $a = b = 1$. So $U(1, 1, 0)$ and $U(1, 1, 1)$ have square $U(0, 0, 1) \ne I$ and fourth power $I$, order $4$, and the other five non-identity elements have order $2$. $H_2$ is the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_2$ of part 3 of [[grp.zoo.d4-realisations]], which is isomorphic to $D_4$. $\blacksquare$

*Uses.* The binomial theorem for two commuting matrices; [[grp.zoo.heisenberg-p]], [[grp.zoo.d4-realisations]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.heisenberg-p-exponent.proof-induct-with-a-central-commutator of=grp.zoo.heisenberg-p-exponent check=attacked -->
**Proof B of the power formula: collect central commutators.**

*Idea.* Write $U(a, b, c)$ as a power of $Y = U(0, 1, 0)$, times a power of $X = U(1, 0, 0)$, times a central element. Raising to the $n$-th power means moving copies of $X^a$ past copies of $Y^b$; each move costs one central commutator, and there are $\binom{n}{2}$ moves.

*Step 1: a power rule.* Let $u, v$ be elements of any group such that $w = [v, u] = v u v^{-1} u^{-1}$ commutes with $u$ and with $v$. Then $vu = wuv$. By induction on $k \ge 0$, $v^k u = w^k u v^k$: the case $k = 0$ is $u = u$, and $v^{k+1} u = v\, w^k u v^k = w^k (vu) v^k = w^k\, w u v\, v^k = w^{k+1} u v^{k+1}$, using that $w$ commutes with $v$. Now by induction on $n \ge 0$,

$$(uv)^n = u^n v^n w^{\binom{n}{2}} .$$

For $n = 0$ both sides are $e$. If it holds for $n$, then $(uv)^{n+1} = u^n v^n w^{\binom{n}{2}}\, uv = u^n (v^n u) v\, w^{\binom{n}{2}} = u^n w^n u v^n v\, w^{\binom{n}{2}} = u^{n+1} v^{n+1} w^{n + \binom{n}{2}}$, using that $w$ commutes with $u$ and $v$; and $n + \binom{n}{2} = \binom{n+1}{2}$.

*Step 2: apply it in $H_p$.* Let $Z = U(0, 0, 1)$. By (H1), $X^a = U(a, 0, 0)$, $Y^b = U(0, b, 0)$, $Z^c = U(0, 0, c)$ and $Y^b X^a = U(a, b, 0)$, since every cross term that occurs is a product with a zero entry. So $U(a, b, c) = Y^b X^a Z^c$. By part 1 of [[grp.zoo.heisenberg-p-data-sheet]], $[X^a, Y^b] = U(0, 0, a \cdot b - 0 \cdot 0) = Z^{ab}$, which is central. Apply step 1 with $u = Y^b$ and $v = X^a$, so that $w = [X^a, Y^b] = Z^{ab}$:

$$(Y^b X^a)^n = Y^{nb} X^{na} Z^{\binom{n}{2} ab} = U\!\left(na,\ nb,\ \binom{n}{2} ab\right) .$$

Since $Z^c$ is central, $(Y^b X^a Z^c)^n = (Y^b X^a)^n Z^{nc} = U\!\left(na,\ nb,\ nc + \binom{n}{2} ab\right)$. The consequences for odd $p$ and for $p = 2$ follow from the formula as in Proof A. $\blacksquare$

*Uses.* [[grp.solvable.commutator]], [[grp.zoo.heisenberg-p-data-sheet]].
*Packaging.* Induction on $k$, then on $n$.

**Comparing the two proofs.** They rest on different ideas. Proof A uses that $H_p$ sits inside a ring: $I$ and $N$ commute and $N$ is nilpotent. It generalises to unitriangular matrices of any size $m$, where $N^m = 0$, even though there commutators are no longer central. Proof B uses only the group: it needs that the commutator is central, and it never mentions matrices beyond the formula (H1). So its Step 1 applies to every group in which commutators are central; that step is [[grp.solvable.power-of-product-with-central-commutator]]. With two more facts it shows that such a group, if it is generated by elements of odd prime order $p$, has exponent $p$. First, when commutators are central, $[v, u]^p = [v^p, u]$ ([[grp.solvable.central-commutator-powers]]), which is $e$ when $v^p = e$. Second, every element is a product of generators, since the inverse of a generator of order $p$ is its $(p-1)$-th power; so induct on the length of the product. If $u^p = e$ and $v$ is a generator, Step 1 gives $(uv)^p = u^p v^p [v, u]^{\binom{p}{2}} = \left([v, u]^p\right)^{(p-1)/2} = e$, where $(p - 1)/2$ is a whole number because $p$ is odd. Both show why $p = 2$ is exceptional: the factor $\binom{p}{2}$ is a multiple of $p$ only when $p$ is odd.

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-order-21-in-s7 check=attacked,script -->
**Example (the relation $ba = a^2 b$ in $S_7$, and the order in which to read it).** In the symmetric group on $\lbrace 0, 1, \dots, 6 \rbrace$ take

$$a = (0\,1\,2\,3\,4\,5\,6), \qquad b = (1\,2\,4)(5\,3\,6) .$$

The cycle $(5\,3\,6)$ is the cycle $(3\,6\,5)$ written from another starting point, so $b$ is the permutation of [[grp.zoo.c7-c3]]: $a(x) = x + 1$ and $b(x) = 2x$ modulo $7$.

*Products right to left, the convention of this library.* $ba$ means "first $a$, then $b$". Follow each point: $0 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 6$, $6 \mapsto 0 \mapsto 0$; $1 \mapsto 2 \mapsto 4$, $4 \mapsto 5 \mapsto 3$, $3 \mapsto 4 \mapsto 1$; $5 \mapsto 6 \mapsto 5$. So

$$ba = (0\,2\,6)(1\,4\,3), \quad \text{with } 5 \text{ fixed}.$$

As a map, $ba(x) = b(x + 1) = 2x + 2$. Now $a^2 b$ means "first $b$, then $a$ twice": $a^2 b(x) = 2x + 2$, the same map. So $ba = a^2 b = (0\,2\,6)(1\,4\,3)$, and equivalently $b a b^{-1} = a^2$. The product has order $3$ and fixes exactly one point, $5$, as part 5 of [[grp.zoo.affine-group-of-fp]] predicts: $f_{2,2}$ fixes $2(1 - 2)^{-1} = -2 = 5$.

*Products left to right, the convention of many books and computer systems.* There $ba$ means "first $b$, then $a$", the map $x \mapsto 2x + 1 = (0\,1\,3)(2\,5\,4)$ with $6$ fixed, and $a^2 b$ means "first $a$ twice, then $b$", the map $x \mapsto 2(x + 2) = 2x + 4 = (0\,4\,5)(1\,6\,2)$ with $3$ fixed. These differ, so read left to right "$ba = a^2 b$" is false. The relation that holds is $ab = ba^2$, and both sides are again the permutation $(0\,2\,6)(1\,4\,3)$, the map "first $a$, then $b$". The permutations are the same in both conventions; only the names of the products change, and each relation is reversed letter by letter. In the same way $bab^{-1} = a^2$ read right to left says what $b^{-1}ab = a^2$ says read left to right.

<!-- unit: kind=example id=grp.zoo.eg-dihedral-inside-affine-group check=attacked,script -->
**Example (the dihedral group inside the affine group).** Take $U = \lbrace 1, -1 \rbrace$, the subgroup of order $2$ of $\mathbb{F}_p^\times$, for an odd prime $p$. Then $G_U$ is the set of $2p$ maps $x \mapsto \pm x + k$. Put $r = t_1$ and $s = m_{-1}$: $r$ has order $p$, $s$ has order $2$, and $s r s^{-1} = t_{-1} = r^{-1}$ by (F3). Label the vertices of a regular $p$-gon $0, 1, \dots, p - 1$ in order round the polygon; then by [[grp.zoo.dn-vertex-labelling]] the symmetries of the polygon act on the labels exactly as the maps $x \mapsto \pm x + k$, so $G_U \cong D_p$. The $p$ maps $x \mapsto -x + k$ are the reflections; each fixes exactly one label, $k/2$, and the line of the reflection passes through that vertex.

- For $p = 5$ this is the subgroup $D$ of order $10$ of $F_{20}$, with $5$ elements of order $2$ and $4$ of order $5$.
- For $p = 7$ it is a subgroup of order $14$ of $\mathrm{Aff}(\mathbb{F}_7)$, which has order $42$. It meets $C_7 \rtimes C_3$ only in the translations, because $-1 \notin \lbrace 1, 2, 4 \rbrace$.

<!-- unit: kind=example id=grp.zoo.eg-heisenberg-and-elementary-abelian check=attacked,script -->
**Example (same element orders, different groups).** $H_3$ and $C_3 \times C_3 \times C_3$ both have order $27$, one element of order $1$ and $26$ of order $3$ ([[grp.zoo.heisenberg-p-exponent]]). But $C_3^3$ is abelian, with $27$ conjugacy classes, while $H_3$ is not, with $3^2 + 3 - 1 = 11$ classes ([[grp.zoo.heisenberg-p-data-sheet]]). So the number of elements of each order does not determine a group. For every odd prime $p$ the same pair, $H_p$ and $C_p^3$, is a witness. Smaller witnesses exist, of order $16$ ([[grp.zoo.false-order-statistics-determine-the-group]]).

<!-- unit: kind=false-statement id=grp.zoo.false-odd-order-groups-are-abelian check=attacked,script -->
**False: "a group of odd order is abelian."**

*Why it is tempting.* The first non-abelian groups met are $S_3$, $D_4$, $Q_8$, the dihedral groups and $A_4$, all of even order, and in the dihedral groups the non-commutativity comes from a reflection of order $2$ inverting a rotation. A group of odd order has no element of order $2$.

*Witness.* $C_7 \rtimes C_3$, of order $21$. In the model, $ab = f_{1,1} f_{2,0} = f_{2,1}$ is $x \mapsto 2x + 1$, while $ba = f_{2,0} f_{1,1} = f_{2,2}$ is $x \mapsto 2x + 2$. Exercise 5 asks for the smallest odd order of a non-abelian group.

*Where the argument fails.* Inversion is only one automorphism of a cyclic group. A non-trivial homomorphism from any group $H$ into $\mathrm{Aut}(N)$ gives a non-abelian semidirect product $N \rtimes H$, and $\mathrm{Aut}(C_7) \cong (\mathbb{Z}/7)^\times$ has order $6$ ([[grp.homs.aut-of-cyclic]]), so it contains the automorphism $x \mapsto 2x$ of odd order $3$. What is true of groups of odd order is much weaker and much harder: they are solvable ([[grp.solvable.feit-thompson]]), and $C_7 \rtimes C_3$ is.

<!-- unit: kind=false-statement id=grp.zoo.false-exponent-p-means-abelian check=attacked,script -->
**False: "a group in which every non-identity element has order $p$ is abelian."**

*Why it is tempting.* For $p = 2$ it is true: if $x^2 = e$ for all $x$, then $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$.

*Witness.* $H_3$: by [[grp.zoo.heisenberg-p-exponent]] all $26$ non-identity elements have order $3$, but $U(1, 0, 0) U(0, 1, 0) = U(1, 1, 1) \ne U(1, 1, 0) = U(0, 1, 0) U(1, 0, 0)$. The same holds for $H_p$ for every odd prime $p$. The same false statement, with the same witness checked another way, is [[grp.zoo.false-exponent-p-implies-abelian]].

*Where the argument fails.* For $p = 2$ the argument uses that each element is its own inverse, which is false for odd $p$. The power rule of Proof B for [[grp.zoo.heisenberg-p-exponent]] shows what happens instead: in a group whose commutators are central, $(xy)^p = x^p y^p [y, x]^{\binom{p}{2}}$. For $p = 2$ the exponent $\binom{2}{2} = 1$, so exponent $2$ forces $[y, x] = e$. For odd $p$ the exponent $\binom{p}{2}$ is a multiple of $p$, so $[y, x]^{\binom{p}{2}} = e$ whatever $[y, x]$ is, and exponent $p$ puts no condition on the commutator.

<!-- unit: kind=false-statement id=grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic check=attacked,script -->
**False: "if a group $H$ acts on a group $N$ in two ways, neither of them the trivial action, the two semidirect products $N \rtimes H$ are isomorphic."**

*Why it is tempting.* It holds in the first cases met. For $H = C_3$ and $N = C_7$ the two non-trivial actions, by $x \mapsto 2x$ and by $x \mapsto 4x$, give isomorphic groups (Exercise 11). More generally, if $N$ is cyclic of prime order $q$, all non-trivial actions of $C_p$ on $N$ give isomorphic products, because $\mathrm{Aut}(N) \cong (\mathbb{Z}/q)^\times$ is cyclic and so has only one subgroup of order $p$ ([[grp.products.unique-nontrivial-action-of-prime]]). And composing an action with an automorphism of $H$ (for cyclic $H$, relabelling a generator) does turn some actions into others.

*Witness.* $N = C_5$ and $H = C_4$. The generator of $C_4$ may act by multiplication by $2$, giving $F_{20}$, or by multiplication by $4 = -1$, giving $\mathrm{Dic}_5$. Both actions are non-trivial, and the groups are not isomorphic: their centres have orders $1$ and $2$ ([[grp.zoo.f20-not-dicyclic]]).

*Where the argument fails.* Composing the action with an automorphism of $H$ (for cyclic $H$, relabelling a generator) and conjugating inside $\mathrm{Aut}(N)$ both keep the size of the image of $H$ in $\mathrm{Aut}(N)$; these are the two moves of [[grp.products.semidirect-isomorphism-criterion]]. Multiplication by $2$ has image of order $4$ and inversion has image of order $2$, so no such move carries one to the other. What is true: two actions of a finite cyclic group $H$ with the same image, or with conjugate images, give isomorphic products ([[grp.products.semidirect-cyclic-acting-group]]). The two faithful actions of $C_4$ on $C_5$, by multiplication by $2$ and by $3$, have the same image and both give $F_{20}$.

Images of the same size are not enough. The automorphisms of $\mathbb{Z}/8$ are the multiplications by $1, 3, 5, 7$, and each of $3$, $5$, $7$ has square $1$ modulo $8$, so $C_2$ can act on $C_8$ in three non-trivial ways, each with an image of order $2$. These images are three different subgroups of the abelian group $\mathrm{Aut}(C_8)$, so they are not conjugate, and the three products are not isomorphic: counting the elements of orders $1, 2, 4, 8$ gives $1, 5, 6, 4$ for the action by $3$, $1, 3, 4, 8$ for the action by $5$, and $1, 9, 2, 4$ for the action by $7$ (inversion, which gives $D_8$).

<!-- unit: kind=false-statement id=grp.zoo.false-faithful-action-gives-trivial-centre check=attacked,script -->
**False: "if $H$ acts faithfully on an abelian group $N$, then $N \rtimes H$ has trivial centre."**

*Why it is tempting.* In $C_7 \rtimes C_3$, in $F_{20}$ and in $S_3 = C_3 \rtimes C_2$ the action is faithful and the centre is trivial. And faithfulness does rule out central elements in $H$: an element of $H$ that commutes with all of $N$ acts on it as the identity.

*Witnesses.* $D_4 = C_4 \rtimes C_2$ with the generator of $C_2$ inverting $C_4 = \langle r \rangle$: inversion is not the identity on $C_4$, so the action is faithful, but $r^2$ is central. And $H_p = N \rtimes \langle U(1, 0, 0) \rangle$ with $N = \lbrace U(0, b, c) \rbrace$, as in [[grp.zoo.heisenberg-p]]: the shear $U(0, b, c) \mapsto U(0, b, c + b)$ is not the identity, but the centre $Z_0$ has order $p$.

*Where the argument fails.* Faithfulness says nothing about elements of $N$. An element $n$ of the abelian group $N$ is central in $N \rtimes H$ exactly when every element of $H$ fixes it. Inversion fixes $r^2 = r^{-2}$, and the shear fixes every $U(0, 0, c)$. In $C_7 \rtimes C_3$ and in $F_{20}$ the action is by multiplications $x \mapsto cx$ with $c \ne 1$, which fix only $0$ in $\mathbb{Z}/p$; that is why their centres are trivial. The general statement is [[grp.products.semidirect-centre]].

<!-- unit: kind=false-statement id=grp.zoo.false-normal-subgroup-of-prime-order-is-central check=attacked,script -->
**False: "a normal subgroup of prime order is central."**

*Why it is tempting.* It is true for order $2$: a normal subgroup $\lbrace e, z \rbrace$ is a union of classes, so the class of $z$ is $\lbrace z \rbrace$. More generally it is true when the prime is the smallest prime dividing the order of the group ([[grp.actions.normal-of-smallest-prime-order-is-central]]).

*Witness.* $\langle a \rangle$ in $C_7 \rtimes C_3$: it is normal of order $7$, and the centre is trivial. Likewise the translations $T$ in $F_{20}$, normal of order $5$.

*Where the argument fails.* $G$ acts on a normal subgroup $N$ of order $p$ by conjugation, through a homomorphism $G \to \mathrm{Aut}(N)$, and $N$ is central exactly when this homomorphism is trivial. $\mathrm{Aut}(N)$ has order $p - 1$ ([[grp.homs.aut-of-cyclic]]), so the image has order dividing both $|G|$ and $p - 1$. When $p$ is the smallest prime dividing $|G|$ that common divisor is $1$. Here $|G| = 21$ and $p - 1 = 6$ share the factor $3$, and the image is the group of multiplications by $1, 2, 4$.

## Exercises

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $C_7 \rtimes C_3$, with $a$ of order $7$, $b$ of order $3$ and $ba = a^2 b$, write each of the following as $a^i b^j$ with $0 \le i \le 6$ and $0 \le j \le 2$:

(a) $a^3 b a^5 b^2$; (b) $(ab)^3$; (c) $b^2 a b$.

<details>
<summary>Solution</summary>

**Answer.** (a) $a^6$. (b) $e$. (c) $a^4$.

From $bab^{-1} = a^2$, conjugating the power $a^k$ gives $b a^k b^{-1} = (bab^{-1})^k = a^{2k}$, so $b a^k = a^{2k} b$. Applying this twice, $b^2 a^k = b a^{2k} b = a^{4k} b^2$.

(a) $b a^5 = a^{10} b = a^3 b$, so $a^3 b a^5 b^2 = a^3 a^3 b\, b^2 = a^6 b^3 = a^6$.

(b) $(ab)(ab) = a (ba) b = a\, a^2 b\, b = a^3 b^2$. Then $(a^3 b^2)(ab) = a^3 (b^2 a) b = a^3 a^4 b^2 b = a^7 b^3 = e$. So $(ab)^3 = e$. As a check, $ab$ is the map $x \mapsto 2x + 1$, which has order $3$ by part 5 of [[grp.zoo.affine-group-of-fp]].

(c) $b^2 a b = a^4 b^2 b = a^4 b^3 = a^4$.

**Techniques.** [[tech.rewrite-to-a-normal-form]].

**Where else.** The same pushing of one generator past the other gives the normal forms of [[grp.zoo.dn-normal-form]] and [[grp.zoo.dicn-uniqueness]], and the power formula of [[grp.zoo.dic3-power-formula]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $f$ be the map $x \mapsto 2x + 3$ of $\mathbb{F}_5$.

(a) Find every point that $f$ fixes.
(b) Find $f^2$, $f^3$ and $f^4$, each in the form $x \mapsto cx + k$, and the order of $f$.
(c) Find $s \in \mathbb{F}_5$ with $f = t_s\, m_2\, t_s^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** (a) Only $2$. (b) $f^2 : x \mapsto 4x + 4$, $f^3 : x \mapsto 3x + 1$, $f^4 : x \mapsto x$; order $4$. (c) $s = 2$.

(a) $2x + 3 = x$ means $x = -3 = 2$; one solution.

(b) $f^2(x) = 2(2x + 3) + 3 = 4x + 9 = 4x + 4$. $f^3(x) = 2(4x + 4) + 3 = 8x + 11 = 3x + 1$. $f^4(x) = 2(3x + 1) + 3 = 6x + 5 = x$. None of $f, f^2, f^3$ is the identity, so the order is $4$, which is the order of the multiplier $2$ in $\mathbb{F}_5^\times$.

(c) $t_s m_2 t_s^{-1}(x) = 2(x - s) + s = 2x - s$, which is $2x + 3$ when $s = -3 = 2$, the fixed point found in (a).

**Techniques.** None from the registry. Each part is a direct calculation with the rule for composing maps $x \mapsto cx + k$.

**Where else.** Part 5 of [[grp.zoo.affine-group-of-fp]] is the general statement. A rotation of the plane about a point $P$ is likewise the rotation about the origin conjugated by the translation to $P$ ([[grp.zoo.euclidean-plane-classification]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** In $H_3$ let $x = U(1, 0, 2)$ and $y = U(2, 1, 0)$. Compute $xy$, $yx$, $x^{-1}$ and $[x, y] = xyx^{-1}y^{-1}$, and check that $xy = [x, y]\, yx$.

<details>
<summary>Solution</summary>

**Answer.** $xy = U(0, 1, 0)$, $yx = U(0, 1, 2)$, $x^{-1} = U(2, 0, 1)$, $y^{-1} = U(1, 2, 2)$, $[x, y] = U(0, 0, 1)$.

By (H1) with entries in $\mathbb{F}_3$: $xy = U(1 + 2,\ 0 + 1,\ 2 + 0 + 1 \cdot 1) = U(0, 1, 0)$ and $yx = U(2 + 1,\ 1 + 0,\ 0 + 2 + 2 \cdot 0) = U(0, 1, 2)$. The inverse is $U(-1, -0, -2 + 1 \cdot 0) = U(2, 0, 1)$; check: $U(1, 0, 2) U(2, 0, 1) = U(0, 0, 3 + 1 \cdot 0) = I$. In the same way $y^{-1} = U(-2, -1, -0 + 2 \cdot 1) = U(1, 2, 2)$; check: $U(2, 1, 0)\, U(1, 2, 2) = U(0, 0, 0 + 2 + 2 \cdot 2) = U(0, 0, 6) = I$. Now multiply out the commutator from left to right, by (H1): $xy\, x^{-1} = U(0, 1, 0)\, U(2, 0, 1) = U(2, 1, 0 + 1 + 0 \cdot 0) = U(2, 1, 1)$, and then $[x, y] = U(2, 1, 1)\, U(1, 2, 2) = U(0, 0, 1 + 2 + 2 \cdot 2) = U(0, 0, 7) = U(0, 0, 1)$. This agrees with part 1 of [[grp.zoo.heisenberg-p-data-sheet]], which gives $U(0, 0, 1 \cdot 1 - 2 \cdot 0) = U(0, 0, 1)$. Check: $U(0, 0, 1)\, U(0, 1, 2) = U(0, 1, 3) = U(0, 1, 0) = xy$.

**Techniques.** None from the registry. The products and the commutator are multiplied out with (H1), and the commutator is checked against the data sheet.

**Where else.** The same check, $xy = [x, y]\, yx$ with a central commutator, is the first step of the proof of [[grp.zoo.heisenberg-p-data-sheet]]; for $p = 2$ the same products appear in [[grp.zoo.pair-matrices-and-unitriangular]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false, in $C_7 \rtimes C_3$?

(a) $a$ and $a^2$ are conjugate.
(b) $a$ and $a^{-1}$ are conjugate.
(c) $b$ and $b^2$ are conjugate.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) $b a b^{-1} = a^2$.

(b) The class of $a$ is $\lbrace a, a^2, a^4 \rbrace$ ([[grp.zoo.c7-c3-data-sheet]]), and $a^{-1} = a^6$ is not in it.

(c) Conjugation keeps the multiplier: $\lambda(g x g^{-1}) = \lambda(g)\lambda(x)\lambda(g)^{-1} = \lambda(x)$, because $\lambda$ is a homomorphism to the abelian group $\mathbb{F}_7^\times$. As maps, $b$ is $x \mapsto 2x$ and $b^2$ is $x \mapsto 4x$, with multipliers $2 \ne 4$.

**Techniques.** None from the registry. Parts (a) and (b) read the classes off the data sheet; part (c) uses that the multiplier of a map is the same for all its conjugates.

**Where else.** In any group of odd order no element other than $e$ is conjugate to its inverse; (b) and (c) are instances. Contrast $S_n$, where every element is conjugate to its inverse ([[grp.permutations.conjugacy-is-cycle-type]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.05 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 5.** Find a non-abelian group of odd order, with the order as small as possible, and prove that no non-abelian group of smaller odd order exists.

<details>
<summary>Solution</summary>

**Answer.** The smallest order is $21$, attained by $C_7 \rtimes C_3$.

*Smaller odd orders.* The odd numbers below $21$ are $1, 3, 5, 7, 9, 11, 13, 15, 17, 19$. A group of order $1$ is trivial. A group of prime order is cyclic, since any element other than $e$ generates a subgroup whose order divides the prime and is not $1$ ([[grp.cosets.lagrange]]). A group of order $9 = 3^2$ is abelian ([[grp.pgroups.order-p-squared]]). A group of order $15 = 3 \cdot 5$ is cyclic, because $3$ does not divide $5 - 1 = 4$ ([[grp.sylow.order-pq]]). So every group of odd order below $21$ is abelian.

*Order $21$.* To build a non-abelian group as a semidirect product $C_q \rtimes C_p$ of cyclic groups of prime orders, one needs a non-trivial homomorphism $C_p \to \mathrm{Aut}(C_q) \cong (\mathbb{Z}/q)^\times$, a cyclic group of order $q - 1$, and so $p$ must divide $q - 1$. With both primes odd, the smallest choice is $p = 3$, $q = 7$, and multiplication by $2$ is an automorphism of $\mathbb{Z}/7$ of order $3$. The resulting group is $C_7 \rtimes C_3$, which is not abelian ([[grp.zoo.affine-group-of-fp]], part 3).

**Techniques.** [[tech.build-a-semidirect-product]].

**Where else.** The same choice of a prime $p$ dividing $q - 1$ gives every non-abelian group of order $pq$ ([[grp.products.nonabelian-group-of-order-pq]]). The smallest non-abelian group of any order is $S_3$ ([[grp.zoo.smallest-nonabelian-group]]). Every group of odd order is solvable ([[grp.solvable.feit-thompson]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? $F_{20}$ has a subgroup isomorphic to

(a) $D_5$; (b) $C_{10}$; (c) $V_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False.

(a) The ten maps $x \mapsto \pm x + k$ form a subgroup isomorphic to $D_5$ ([[grp.zoo.eg-dihedral-inside-affine-group]]).

(b) $C_{10}$ has an element of order $10$, and the element orders in $F_{20}$ are $1, 2, 4, 5$ ([[grp.zoo.f20-data-sheet]]).

(c) $V_4$ consists of $e$ and three elements of order $2$, the product of any two of which is the third. The elements of order $2$ in $F_{20}$ are the maps $f_{4,k} : x \mapsto -x + k$, and by (F1) the product of two of them is $f_{4,k} f_{4,k'} = f_{1,\ k - k'}$, a translation. If $k \ne k'$ that translation has order $5$, not $2$. So no two different elements of order $2$ lie in a subgroup of order $4$. (Also: every subgroup of order $4$ of $F_{20}$ is cyclic, by the data sheet.)

**Techniques.** None from the registry. Parts (a) and (b) are read off the data sheet and the example; part (c) multiplies two involutions.

**Where else.** Two reflections multiply to a rotation in every dihedral group ([[grp.zoo.dn-two-involutions]]), here to a translation of $\mathbb{Z}/5$; that is why the subgroup of order $10$ is dihedral.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** Let $a = (0\,1\,2\,3\,4\,5\,6)$ in $S_7$.

(a) Is there an element $g$ of $C_7 \rtimes C_3$ with $g a g^{-1} = a^{-1}$?
(b) Find a permutation $g \in S_7$ with $g a g^{-1} = a^{-1}$.
(c) Find all $\sigma \in S_7$ with $\sigma \langle a \rangle \sigma^{-1} = \langle a \rangle$. How many are there?

<details>
<summary>Solution</summary>

**Answer.** (a) No. (b) $g = (1\,6)(2\,5)(3\,4)$, the map $x \mapsto -x$. (c) The $42$ maps $x \mapsto kx + d$ of $\mathbb{Z}/7$ with $k \ne 0$.

(a) The class of $a$ in $C_7 \rtimes C_3$ is $\lbrace a, a^2, a^4 \rbrace$ (Exercise 4).

(b) Conjugating a cycle by $\sigma$ applies $\sigma$ to its entries: $\sigma a \sigma^{-1} = (\sigma(0)\,\sigma(1)\,\cdots\,\sigma(6))$. With $g(x) = -x$ this is $(0\,6\,5\,4\,3\,2\,1) = a^{-1}$.

(c) If $\sigma$ normalises $\langle a \rangle$, then $\sigma a \sigma^{-1}$ is an element of order $7$ in $\langle a \rangle$, so it is $a^k$ for some $k \in \lbrace 1, \dots, 6 \rbrace$; conversely if $\sigma a \sigma^{-1} = a^k$ then $\sigma \langle a \rangle \sigma^{-1} = \langle a^k \rangle = \langle a \rangle$. Now $\sigma a \sigma^{-1}$ sends $\sigma(x)$ to $\sigma(x + 1)$, and $a^k$ sends $y$ to $y + k$. So $\sigma a \sigma^{-1} = a^k$ exactly when $\sigma(x + 1) = \sigma(x) + k$ for all $x$, that is, by induction on $x$, $\sigma(x) = \sigma(0) + kx$. So the normaliser of $\langle a \rangle$ is the set of maps $x \mapsto kx + d$ with $k \in \lbrace 1, \dots, 6 \rbrace$ and $d \in \mathbb{Z}/7$: $6 \times 7 = 42$ permutations, the whole of $\mathrm{Aff}(\mathbb{F}_7)$. It contains $C_7 \rtimes C_3$ with index $2$.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** The same computation for a $5$-cycle gives $F_{20}$ (Exercise 14), and for an $n$-cycle it gives the holomorph of $C_n$ ([[grp.products.holomorph-of-cyclic]]). The centraliser of an $n$-cycle, the case $k = 1$, is [[grp.permutations.centraliser-of-n-cycle]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.08 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 8.** Supply the missing expression, and the reasons for the two equalities beside it, in this induction step for the powers of $U(a, b, c) \in H_p$.

> Suppose $U(a, b, c)^n = U\!\left(na,\ nb,\ nc + \binom{n}{2} ab\right)$. Then
> $U(a, b, c)^{n+1} = U\!\left(na,\ nb,\ nc + \binom{n}{2} ab\right) U(a, b, c) = \ \underline{\qquad}\ = U\!\left((n+1)a,\ (n+1)b,\ (n+1)c + \binom{n+1}{2} ab\right)$.

<details>
<summary>Solution</summary>

**Answer.** $U\!\left((n+1)a,\ (n+1)b,\ nc + \binom{n}{2} ab + c + na \cdot b\right)$.

The equality before it is (H1), with first factor $U(na, nb, \ldots)$ and second factor $U(a, b, c)$: the corner gains the cross term $(na) \cdot b$, the product of the $(1,2)$ entry of the first factor and the $(2,3)$ entry of the second. The equality after it collects the corner: $nc + c = (n+1)c$, and $\binom{n}{2} + n = \frac{n(n-1) + 2n}{2} = \frac{(n+1)n}{2} = \binom{n+1}{2}$.

**Techniques.** None from the registry. The step is the product rule (H1) followed by Pascal's rule for binomial coefficients.

**Where else.** This is a third route to [[grp.zoo.heisenberg-p-exponent]], beside its two proofs. The same induction proves the power formula of [[grp.zoo.dic3-power-formula]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** The lines below, put in the right order, prove that the centre of $H_p$ is $\lbrace U(0, 0, z) : z \in \mathbb{F}_p \rbrace$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** Conversely, $U(0, 0, z)\, U(a', b', c') = U(a', b', c' + z) = U(a', b', c')\, U(0, 0, z)$ for every $U(a', b', c')$, since both cross terms are products with a zero entry; so each $U(0, 0, z)$ is central.
- **B.** Let $x = U(a, b, c)$ be central.
- **C.** Then $x$ commutes with $U(0, 1, 0)$. By (H1), $x\, U(0, 1, 0) = U(a, b + 1, c + a)$ and $U(0, 1, 0)\, x = U(a, b + 1, c)$, so $a = 0$.
- **D.** With $a = 0$ known, $x = U(0, b, c)$, and $x$ also commutes with $U(1, 0, 0)$. By (H1), $U(0, b, c)\, U(1, 0, 0) = U(1, b, c)$ and $U(1, 0, 0)\, U(0, b, c) = U(1, b, c + b)$, so $b = 0$.
- **E.** So $x = U(0, 0, c)$.
- **F.** Hence the centre is exactly the set of matrices $U(0, 0, z)$, a group of order $p$.
- **G.** The quotient of $H_p$ by its centre is cyclic, so $H_p$ is abelian.
- **H.** A group of order $p^3$ has a centre of order $p$.

<details>
<summary>Solution</summary>

**Answer.** B, C, D, E, A, F. Lines G and H do not belong.

B introduces $x$. C must come before D, because D uses $a = 0$, which C proves. E records what C and D give. A begins "Conversely", so it follows the forward direction B–E, and F combines the two directions. Line G is false: $H_p$ is not abelian, and its central quotient is $C_p \times C_p$, which is not cyclic. Line H is false as a general statement (an abelian group of order $p^3$ is its own centre), and in any case it would not give the elements of the centre.

**Techniques.** None from the registry. The centre is found by testing commutation with two elements and then checking the converse.

**Where else.** Testing commutation with generators only is how the centres of $D_n$ and $\mathrm{Dic}_n$ are found ([[grp.zoo.dn-centre]], [[grp.zoo.dicn-element-orders]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.10 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 10.** The following argument claims that $F_{20} \cong \mathrm{Dic}_5$. Exactly one step is wrong. Which, and why?

> (1) The automorphisms of $\mathbb{Z}/5$ are the four maps $x \mapsto cx$ with $c \ne 0$, and they form a cyclic group of order $4$ generated by $\alpha : x \mapsto 2x$.
> (2) By part 3 of [[grp.zoo.dicn-small-and-odd-cases]], $\mathrm{Dic}_5 \cong \mathbb{Z}/5 \rtimes_\varphi C_4$, where $\varphi$ sends a generator $g$ of $C_4$ to $\alpha^2 : x \mapsto -x$.
> (3) $F_{20} \cong \mathbb{Z}/5 \rtimes_\psi C_4$, where $\psi(g) = \alpha$: the translations are normal, the multiplications $\langle m_2 \rangle$ meet them only in $e$, and $m_2$ acts on them as $\alpha$.
> (4) Both $\varphi$ and $\psi$ are non-trivial homomorphisms $C_4 \to \mathrm{Aut}(\mathbb{Z}/5)$.
> (5) Replacing an action by its composite with an automorphism of $C_4$, or conjugating it inside $\mathrm{Aut}(\mathbb{Z}/5)$, gives an isomorphic semidirect product; and these two moves carry any non-trivial homomorphism $C_4 \to \mathrm{Aut}(\mathbb{Z}/5)$ to any other.
> (6) So $\mathrm{Dic}_5 \cong F_{20}$.

<details>
<summary>Solution</summary>

**Answer.** Step (5), in its second half.

The first half of step (5) is true ([[grp.products.semidirect-isomorphism-criterion]]). The second half is false. The automorphisms of $C_4$ are $g \mapsto g$ and $g \mapsto g^{-1}$, so composing with one sends $\psi$ to $\psi$ or to $g \mapsto \alpha^{-1} = \alpha^3$. Conjugating inside the abelian group $\mathrm{Aut}(\mathbb{Z}/5)$ changes nothing. Neither move changes the image of $C_4$ in $\mathrm{Aut}(\mathbb{Z}/5)$, which has order $4$ for $\psi$ and order $2$ for $\varphi$. So no sequence of the two moves carries $\psi$ to $\varphi$. Steps (1) to (4) are correct.

The conclusion is in fact false: $F_{20}$ has trivial centre and $\mathrm{Dic}_5$ has a centre of order $2$ ([[grp.zoo.f20-not-dicyclic]]).

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** The size of the image of the acting group is the invariant behind [[grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic]]; with the same image, or conjugate images, and a finite cyclic acting group the products do agree ([[grp.products.semidirect-cyclic-acting-group]]), but images of the same size are not enough, as the three actions of $C_2$ on $C_8$ in that false statement show. Another pair of semidirect products told apart by an invariant is in [[grp.products.false-same-image-same-product]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a group generated by two elements $a$ and $b$ such that $a$ has order $7$, $b^3 = e$, $b \ne e$ and $bab^{-1} = a^4$. Prove that $G$ has order $21$ and is isomorphic to $C_7 \rtimes C_3$.

<details>
<summary>Solution</summary>

*$\langle a \rangle$ is normal and meets $\langle b \rangle$ only in $e$.* From $bab^{-1} = a^4$ we get $b a^k b^{-1} = a^{4k} \in \langle a \rangle$, and $b^{-1} = b^2$ also conjugates $\langle a \rangle$ into itself. The set of elements $g$ with $g \langle a \rangle g^{-1} = \langle a \rangle$ is a subgroup (the normaliser) containing $a$ and $b$, so it is all of $G$, and $\langle a \rangle$ is normal. The order of $b$ is $3$, since $b^3 = e$ and $b \ne e$. The subgroup $\langle a \rangle \cap \langle b \rangle$ has order dividing $7$ and $3$, so it is $\lbrace e \rbrace$.

*Order.* Since $\langle a \rangle$ is normal, $\langle a \rangle \langle b \rangle$ is a subgroup; it contains $a$ and $b$, so it is $G$. By the product formula ([[grp.cosets.product-formula]]), $|G| = 7 \cdot 3 / 1 = 21$.

*A better generator.* Put $b' = b^2$, which also generates $\langle b \rangle$. Then $b' a b'^{-1} = b (bab^{-1}) b^{-1} = b a^4 b^{-1} = (bab^{-1})^4 = a^{16} = a^2$.

*Normal form and isomorphism.* The $21$ words $a^i b'^j$ ($0 \le i \le 6$, $0 \le j \le 2$) make up $\langle a \rangle \langle b \rangle = G$, which has $21$ elements, so they are all different. From $b' a b'^{-1} = a^2$, as in Exercise 1, $b'^j a^k = a^{2^j k} b'^j$, so

$$(a^i b'^j)(a^k b'^l) = a^{i + 2^j k}\, b'^{j + l},$$

with exponents of $a$ read modulo $7$ and of $b'$ modulo $3$. In $C_7 \rtimes C_3$ the generators $a$ and $b$ of [[grp.zoo.c7-c3]] satisfy the same rule, because there $bab^{-1} = a^2$ too. So the map sending $a^i b'^j$ in $G$ to $a^i b^j$ in $C_7 \rtimes C_3$ is a bijection that preserves products: an isomorphism. $\blacksquare$

**Techniques.** [[tech.rewrite-to-a-normal-form]], [[tech.realise-inside-a-concrete-group]].

**Where else.** Replacing a generator of the acting group by a power is how all non-trivial actions of $C_p$ on $C_q$ are shown to give one group ([[grp.products.nonabelian-group-of-order-pq]], [[grp.products.unique-nontrivial-action-of-prime]]). The same normal-form argument proves [[grp.zoo.dicn-uniqueness]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.12 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 12.** Let $x_1, x_2, y_1, y_2 \in \mathbb{F}_5$ with $x_1 \ne x_2$ and $y_1 \ne y_2$. Show that there is exactly one element of $F_{20}$ sending $x_1$ to $y_1$ and $x_2$ to $y_2$. Deduce the order of $F_{20}$ again, without counting maps.

<details>
<summary>Solution</summary>

A map $x \mapsto cx + k$ does what is asked exactly when $c x_1 + k = y_1$ and $c x_2 + k = y_2$. Subtracting, $c(x_1 - x_2) = y_1 - y_2$. Since $x_1 \ne x_2$, the element $x_1 - x_2$ is invertible in $\mathbb{F}_5$, so $c = (y_1 - y_2)(x_1 - x_2)^{-1}$ is the only possibility, and it is not $0$ because $y_1 \ne y_2$. Then $k = y_1 - c x_1$ is forced, and with these values both equations hold. So exactly one element of $F_{20}$ works.

Let $F_{20}$ act on the set of ordered pairs of distinct elements of $\mathbb{F}_5$, by $f \cdot (x_1, x_2) = (f(x_1), f(x_2))$. There are $5 \times 4 = 20$ such pairs. What was just shown says that the action is transitive and that the stabiliser of a pair is trivial (only the identity sends a pair to itself). By [[grp.actions.orbit-stabiliser]], $|F_{20}| = 20 \times 1 = 20$. $\blacksquare$

The same argument works over every $\mathbb{F}_p$, and shows that $\mathrm{Aff}(\mathbb{F}_p)$ has order $p(p - 1)$.

**Techniques.** [[tech.compute-order-by-orbit-and-stabiliser]].

**Where else.** The order of $S_n$ and of $GL_n(\mathbb{F}_p)$ come from the same count on ordered tuples ([[x.grp.actions.orbit-stabiliser.01]], [[grp.linear.order-of-gl]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** How many subgroups of each order does $H_3$ have, and which of them are normal?

<details>
<summary>Solution</summary>

**Answer.** One of order $1$, thirteen of order $3$, four of order $9$, one of order $27$: nineteen in all. The normal ones are $\lbrace I \rbrace$, the centre $Z_0$, the four of order $9$ and $H_3$: seven.

*Order $3$.* Every element other than $I$ has order $3$ ([[grp.zoo.heisenberg-p-exponent]]). A subgroup of order $3$ is generated by either of its two elements of order $3$, and two different subgroups of order $3$ meet only in $I$. So the $26$ elements of order $3$ give $26 / 2 = 13$ subgroups.

*Order $9$.* A subgroup $K$ of order $9$ has index $3$, the smallest prime dividing $27$, so it is normal ([[grp.actions.smallest-prime-index]]). A non-trivial normal subgroup of a $p$-group meets the centre in more than the identity ([[grp.pgroups.normal-meets-centre]]), and the centre $Z_0$ has order $3$, so $Z_0 \le K$. So $K/Z_0$ is a subgroup of order $3$ of $H_3/Z_0 \cong C_3 \times C_3$ ([[grp.zoo.heisenberg-p-data-sheet]]), which has $8/2 = 4$ such subgroups. By [[grp.homs.correspondence]], each of these four is $K/Z_0$ for exactly one subgroup $K$ containing $Z_0$, of order $9$. So there are four.

*Normality.* $Z_0$ is central, so normal. A subgroup $\langle x \rangle = \lbrace I, x, x^2 \rbrace$ with $x \notin Z_0$ is not: the class of $x$ is $x Z_0$ (data sheet, part 5), and for a generator $z$ of $Z_0$ the conjugate $xz$ of $x$ is not in $\langle x \rangle$, since $xz = I$ would put $x$ in $Z_0$, and $xz = x^2$ would give $x = z \in Z_0$. The subgroups of order $9$ are normal, as shown.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** The counts $13$ and $4$ are both $1$ modulo $3$, as [[grp.pgroups.counting-subgroups]] requires. The subgroups of $C_3 \times C_3$ are counted as lines of a plane in [[grp.zoo.elementary-abelian-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.14 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 14.** In the symmetric group on $\lbrace 0, 1, 2, 3, 4 \rbrace$ let $P = \langle (0\,1\,2\,3\,4) \rangle$. Find the order of the normaliser $N_{S_5}(P)$, and show that it consists exactly of the permutations $x \mapsto cx + k$ of $\mathbb{Z}/5$ with $c \ne 0$.

<details>
<summary>Solution</summary>

**Answer.** $|N_{S_5}(P)| = 20$, and $N_{S_5}(P) = F_{20}$.

*How many subgroups of order $5$.* There are $5!/5 = 24$ five-cycles in $S_5$ (arrange the five points in a cycle, and divide by the five starting points). Each subgroup of order $5$ contains four of them, and two different subgroups of order $5$ meet only in $e$; so there are $24/4 = 6$ subgroups of order $5$.

*The normaliser.* Let $S_5$ act on its subgroups of order $5$ by conjugation. Any two five-cycles are conjugate in $S_5$ ([[grp.permutations.conjugacy-is-cycle-type]]), so any two subgroups of order $5$ are conjugate, and the action is transitive on the six of them. The stabiliser of $P$ is $N_{S_5}(P)$, so by [[grp.actions.orbit-stabiliser]] it has $120/6 = 20$ elements.

*It is $F_{20}$.* The five-cycle $(0\,1\,2\,3\,4)$ is the translation $t_1$. For $f \in F_{20}$, (F3) gives $f t_1 f^{-1} = t_c$ with $c$ the multiplier of $f$, and $t_c = t_1^c \in P$. So every element of $F_{20}$ normalises $P$: $F_{20} \subseteq N_{S_5}(P)$. Both have $20$ elements, so they are equal.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The six subgroups of order $5$ are the Sylow $5$-subgroups of $S_5$, and $6 \equiv 1$ modulo $5$ ([[grp.sylow.counting]]). The action of $S_5$ on them gives a map $S_5 \to S_6$, which reappears in [[grp.zoo.a5-automorphisms]]. Exercise 7 is the same computation for seven points.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** For a prime $p$ and a divisor $d$ of $p - 1$, let $G_{p,d}$ be the group of maps $x \mapsto cx + k$ of $\mathbb{F}_p$ with $c^d = 1$, of order $pd$.

(a) Count the conjugacy classes of $G_{p,d}$ for $(p, d) = (5, 1), (5, 2), (5, 4), (7, 2), (7, 3), (7, 6)$.
(b) Guess a formula for the number of classes in terms of $p$ and $d$, and for the sizes of the classes.
(c) Prove it.
(d) For fixed $p$, which $d$ gives the fewest classes?

<details>
<summary>Solution</summary>

(a) Using the two conjugation formulas (F3) and (F4) as in the data sheets, the numbers are:

| $(p, d)$ | $(5,1)$ | $(5,2)$ | $(5,4)$ | $(7,2)$ | $(7,3)$ | $(7,6)$ |
|---|---|---|---|---|---|---|
| classes | $5$ | $4$ | $5$ | $5$ | $5$ | $7$ |

$(5, 1)$ is $C_5$; $(5, 2)$ is $D_5$; $(5, 4)$ is $F_{20}$; $(7, 3)$ is $C_7 \rtimes C_3$.

(b) *Conjecture.* $G_{p,d}$ has $\frac{p-1}{d} + d$ classes: $\lbrace e \rbrace$, then $\frac{p-1}{d}$ classes of size $d$, then $d - 1$ classes of size $p$.

(c) *Proof.* By [[grp.zoo.affine-group-of-fp]] the multiplier set $U = \lbrace c : c^d = 1 \rbrace$ is the subgroup of order $d$ of $\mathbb{F}_p^\times$, and $G_{p,d} = G_U$. By (F3), the class of a translation $t_s$ with $s \ne 0$ is $\lbrace t_{cs} : c \in U \rbrace$; the map $c \mapsto cs$ is injective, so this class has $d$ elements, and it corresponds to the coset $sU$ of $U$ in $\mathbb{F}_p^\times$. These cosets partition the $p - 1$ non-zero elements, so the non-identity translations form $\frac{p-1}{d}$ classes of size $d$. A map $f_{c,k}$ with $c \ne 1$ keeps its multiplier under conjugation, and by (F4) its conjugates by translations are all $p$ maps $f_{c,k'}$; so for each of the $d - 1$ multipliers $c \in U$ other than $1$ there is one class of size $p$. Total: $1 + \frac{p-1}{d} + (d - 1) = \frac{p-1}{d} + d$. As a check on sizes, $1 + (p - 1) + (d - 1)p = pd$. $\blacksquare$

(d) The divisors $d$ and $\frac{p-1}{d}$ give the same number $\frac{p-1}{d} + d$, and $x + \frac{p-1}{x}$ decreases as $x$ rises to $\sqrt{p - 1}$. So the fewest classes come from the largest divisor $d$ of $p - 1$ with $d \le \sqrt{p - 1}$, or from its partner $\frac{p-1}{d}$: for $p = 5$, $d = 2$ (four classes, $D_5$); for $p = 7$, $d = 2$ or $3$ (five classes each); for $p = 13$, $d = 3$ or $4$ (seven classes each).

*What else a reader might find.* The ratio of classes to order, $\left(\frac{p-1}{d} + d\right) / (pd)$, is the probability that two elements chosen at random commute ([[grp.actions.commuting-pairs]]). For $d$ prime the formula is the class count of the non-abelian group of order $pd$ in [[grp.products.order-pq-inside-affine-group]], and for $d = p - 1$ it gives $p$ classes, as in [[grp.products.affine-group-classes]].

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** Counting classes by first finding the classes inside a normal abelian subgroup, then the classes outside it, is also how the classes of $D_n$ are found ([[grp.zoo.dn-conjugacy-classes]]) and those of $\mathrm{Dic}_n$ ([[grp.zoo.dicn-classes]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.small-nonabelian-semidirect-products.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $p$ be an odd prime and $G$ a non-abelian group of order $p^3$ in which every element other than $e$ has order $p$. Prove that $G \cong H_p$.

<details>
<summary>Solution</summary>

*The centre.* The centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]). If $|Z(G)|$ were $p^2$ or $p^3$, then $G/Z(G)$ would have order $p$ or $1$, so it would be cyclic, and $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]). So $|Z(G)| = p$.

*The central quotient.* $G/Z(G)$ has order $p^2$, so it is abelian ([[grp.pgroups.order-p-squared]]), and it is not cyclic, again by [[grp.cosets.quotient-by-centre-cyclic]]. Choose $x \notin Z(G)$; then $x Z(G)$ has order $p$. Choose $y$ with $y Z(G) \notin \langle x Z(G) \rangle$. Then $\langle x Z(G) \rangle \cap \langle y Z(G) \rangle$ is a proper subgroup of the group $\langle y Z(G) \rangle$ of prime order, so it is trivial, and the $p^2$ cosets $y^b x^a Z(G)$ ($0 \le a, b \le p - 1$) are all different: they are all of $G/Z(G)$.

*The commutator.* Let $z = [x, y]$. Since $G/Z(G)$ is abelian, $z \in Z(G)$. If $z = e$, then $x$ and $y$ commute; every element of $G$ lies in some coset $y^b x^a Z(G)$, so $G$ is generated by $x$, $y$ and the central subgroup $Z(G)$, and it would be abelian. So $z \ne e$, and $z$ generates $Z(G)$, which has prime order. Since $z$ is central, it commutes with $x$ and $y$, and so $[x^a, y^b] = z^{ab}$ for all integers $a, b$ ([[grp.solvable.central-commutator-powers]]).

*Normal form.* Every element of $G$ lies in one coset $y^b x^a Z(G)$ and so is $y^b x^a z^c$; the $p^3$ words with $0 \le a, b, c \le p - 1$ give the $p^3$ elements of $G$, so each element is one word in exactly one way. Since $x^p = y^p = z^p = e$, exponents may be read modulo $p$.

*Product rule.* From $[x^a, y^{b'}] = x^a y^{b'} x^{-a} y^{-b'} = z^{ab'}$ we get $x^a y^{b'} = z^{ab'} y^{b'} x^a$. With $z$ central:

$$(y^b x^a z^c)(y^{b'} x^{a'} z^{c'}) = y^b (x^a y^{b'}) x^{a'} z^{c + c'} = y^{b + b'} x^{a + a'} z^{c + c' + ab'} .$$

*The isomorphism.* In $H_p$, with $X = U(1, 0, 0)$, $Y = U(0, 1, 0)$ and $Z_0$ generated by $U(0, 0, 1)$, Proof B for [[grp.zoo.heisenberg-p-exponent]] showed $U(a, b, c) = Y^b X^a U(0, 0, 1)^c$, and (H1) says that these words multiply by exactly the rule above. So $U(a, b, c) \mapsto y^b x^a z^c$ is a bijection from $H_p$ to $G$ that preserves products: an isomorphism. $\blacksquare$

Where the hypotheses were used: exponent $p$ lets exponents be read modulo $p$, and non-abelian gives $|Z(G)| = p$ and $z \ne e$. Oddness is not used in the proof; it only excludes $p = 2$, where no such $G$ exists, because exponent $2$ forces $G$ to be abelian. Without exponent $p$, for odd $p$, the other non-abelian group of order $p^3$, which has elements of order $p^2$, satisfies everything else ([[grp.pgroups.order-p-cubed]]).

**Techniques.** [[tech.compute-with-central-commutators]], [[tech.rewrite-to-a-normal-form]].

**Where else.** This is half of the classification of the groups of order $p^3$ ([[grp.pgroups.order-p-cubed]]); the other non-abelian group is built in [[grp.products.order-p-cubed-as-semidirect]]. Recognising $D_4$ by its relations ([[grp.zoo.d4-recognition]]) is the same argument in its smallest case.

</details>

## Techniques in this lesson

**[[tech.build-a-semidirect-product]]: choose $N$, $H$ and a non-trivial action.** Used in the pair, in the proof of [[grp.zoo.affine-group-of-fp]] (part 3 builds $G_U$ as $T \rtimes M_U$) and in Exercise 5 (the smallest odd-order example needs an automorphism of odd order). Where else: [[grp.products.nonabelian-group-of-order-pq]]; [[grp.zoo.dicn-existence]], where a semidirect product is built first and then divided by a central subgroup; [[grp.products.order-p-cubed-as-semidirect]].

**[[tech.realise-inside-a-concrete-group]]: compute in a model.** Used in the definitions (permutations of $\mathbb{Z}/7$, maps of $\mathbb{F}_5$, matrices), in [[grp.zoo.eg-order-21-in-s7]], in Proof A of [[grp.zoo.c7-c3-data-sheet]] and in Exercise 11 (an abstract group with given relations is matched with the model). Where else: [[grp.zoo.d4-realisations]]; [[grp.zoo.dicn-matrix-model]]; [[grp.zoo.a4-tetrahedron]].

**[[tech.expand-one-plus-nilpotent-binomially]]: write the matrix as $I + N$.** Used in Proof A of [[grp.zoo.heisenberg-p-exponent]]. Where else: [[grp.zoo.false-exponent-p-implies-abelian]]; [[grp.sylow.sylow-of-gl]], for the orders of unitriangular matrices of any size; [[grp.zoo.units-mod-odd-prime-power]], where $1 + p$ is raised to powers.

**[[tech.compute-with-central-commutators]]: when commutators are central, collect them.** Used in Proof B of [[grp.zoo.heisenberg-p-exponent]], in the false statement on exponent $p$ (the factor $\binom{p}{2}$) and in Exercise 16. Where else: [[grp.solvable.power-of-product-with-central-commutator]]; [[grp.solvable.central-commutator-powers]]; [[grp.pgroups.order-p-cubed]].

**[[tech.rewrite-to-a-normal-form]]: push one generator past the other.** Used in Exercises 1, 11 and 16. Where else: [[grp.zoo.dn-normal-form]]; [[grp.zoo.dicn-uniqueness]]; [[grp.zoo.dic3-power-formula]].

**[[tech.count-elements-by-order]]: sort by order, and count cyclic subgroups.** Used in both proofs of [[grp.zoo.c7-c3-data-sheet]] (fourteen elements of order $3$ give seven subgroups), in the proof of [[grp.zoo.f20-data-sheet]] and in Exercise 13 ($26/2 = 13$). Where else: [[grp.zoo.a5-subgroups]]; [[grp.zoo.s4-cycle-types]]; [[grp.zoo.elementary-abelian-subgroup-count]].

**[[tech.distinguish-by-an-invariant]]: centres and involutions.** Used in both proofs of [[grp.zoo.f20-not-dicyclic]], in [[grp.zoo.eg-heisenberg-and-elementary-abelian]] (the class number, where the element orders agree) and in Exercise 10. Where else: [[grp.zoo.q8-versus-d4]]; [[grp.zoo.false-same-class-sizes-means-isomorphic]]; [[grp.zoo.sl2-f3-not-s4]].

**[[tech.interpret-the-fixed-points]]: a fixed point means membership of a stabiliser, a fixed element means a central one.** Used in the proof of [[grp.zoo.f20-data-sheet]] (a map fixing $x_0$ lies in the stabiliser of $x_0$, so the subgroups of order $4$ are stabilisers), in Proof A of [[grp.zoo.c7-c3-data-sheet]] (the subgroups of order $3$ likewise) and in [[grp.zoo.false-faithful-action-gives-trivial-centre]] (an element of $N$ fixed by $H$ is central). Where else: [[grp.actions.fixed-point-congruence]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.act-by-conjugation-on-elements]]: class size is the index of the centraliser.** Used in Proof B of [[grp.zoo.c7-c3-data-sheet]]. Where else: [[grp.actions.class-equation]]; [[grp.zoo.a5-classes]].

**[[tech.act-by-conjugation-on-subgroups]] and [[tech.compare-sizes-to-force-equality]].** Used together in Exercise 14: the number of conjugates gives the order of the normaliser, and an inclusion of sets of equal size gives equality. Where else: [[grp.sylow.counting]]; [[grp.zoo.a4-unique-subgroup-of-order-12-in-s4]].

**[[tech.conjugate-by-relabelling]]: conjugating a cycle relabels its entries.** Used in Exercise 7. Where else: [[grp.permutations.centraliser-of-n-cycle]]; [[grp.zoo.a5-classes]].

**[[tech.compute-order-by-orbit-and-stabiliser]].** Used in Exercise 12, where $F_{20}$ acts on ordered pairs with trivial stabilisers. Where else: [[grp.actions.eg-cube-rotations]]; [[grp.linear.order-of-gl]].

**[[tech.tabulate-and-guess]].** Used in Exercise 15. Where else: [[x.grp.actions.orbit-stabiliser.14]].

Exercises 2, 3, 4, 6, 8 and 9 use none of the registered techniques; each says so in its solution, with what it does in their place.

## Connections

- **What the lesson uses.** The semidirect product and its recognition from inside ([[grp.products.semidirect-product]], [[grp.products.internal-semidirect-product]]); the automorphisms of a cyclic group ([[grp.homs.aut-of-cyclic]]); that $\mathbb{F}_p^\times$ is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]); for Proof B of the sheet of order $21$, the Sylow count and orbit–stabiliser; for the Heisenberg group, commutators and the derived subgroup.
- **What it specialises.** $C_7 \rtimes C_3$ is the case $p = 3$, $q = 7$ of [[grp.products.order-pq-inside-affine-group]], and is the unique non-abelian group of order $21$ by [[grp.sylow.order-pq]]. $F_{20}$ is the holomorph of $C_5$, the case $n = 5$ of [[grp.products.holomorph-of-cyclic]]. $H_p$ is the unitriangular Sylow subgroup of [[grp.sylow.sylow-of-gl]] for $n = 3$; for $p = 2$ it is $D_4$ ([[grp.zoo.d4-realisations]]). The groups $G_U$ with $U = \lbrace \pm 1 \rbrace$ are the dihedral groups $D_p$ ([[grp.zoo.dn-vertex-labelling]]).
- **What uses it.** The classification of the groups of order $pq$ ([[grp.sylow.order-pq]]) and of order $p^3$ ([[grp.pgroups.order-p-cubed]]) needs these groups to exist; the cluster on solvable groups uses $F_{20}$ as a metabelian group with derived subgroup the translations ([[grp.solvable.eg-affine-group-f20]]) and $H_p$ for commutator computations ([[grp.solvable.eg-commutators-in-heisenberg]]).
- **What it contrasts with.** $F_{20}$ and $\mathrm{Dic}_5$ are two semidirect products $C_5 \rtimes C_4$, distinguished by the image of the action ([[grp.zoo.f20-not-dicyclic]], [[grp.products.semidirect-cyclic-acting-group]]); here the acting group $C_4$ does not have prime order, which is why the uniqueness of [[grp.products.unique-nontrivial-action-of-prime]] does not apply. $H_p$ and $C_p^3$ have the same element orders for odd $p$. The power rule for central commutators is the same idea as [[grp.solvable.power-of-product-with-central-commutator]].
- **What it is easily confused with.** Odd order does not mean abelian; exponent $p$ does not mean abelian for odd $p$; non-trivial actions of the same groups need not give the same product; a faithful action does not give a trivial centre; a normal subgroup of prime order need not be central. Each is a false statement above with a witness.
- No connection was looked for outside group theory.

## Check record

### Round 1 (5 December 2026)

**Attack.** One attacker, given only the lesson file, read the whole lesson, so every unit is marked `attacked`. By hand the attacker re-derived (F1), (F3), (F4) and parts 1 to 5 of [[grp.zoo.affine-group-of-fp]]; the pair; the two inductions in Proof B of the power formula; Exercises 4, 5, 8, 9, 10, 11, 12, 13 and 16; Exercise 15(d) for $p = 5, 7, 13$; and the extension of Proof B of the sheet for order $21$ to every non-abelian group of order $pq$. By script the attacker recomputed $C_7 \rtimes C_3$ (element orders, the five classes, the ten subgroups, the three normal ones, each $\langle a^i b \rangle$ as a stabiliser); $F_{20}$ (element orders, the classes of sizes $1, 4, 5, 5, 5$, the fourteen subgroups by order, the normal subgroups); $\mathrm{Dic}_5$ as $C_5 \rtimes C_4$ (centre, element orders); the involutions of $C_{20}$, $C_{10} \times C_2$ and $D_{10}$; the formulas for $H_p$ against $3 \times 3$ matrix products for $p = 2, 3, 5$ and the power formula for $n \le 2p + 1$; $H_2$ and $H_3$ (element orders, the eleven classes of $H_3$, its nineteen subgroups, seven of them normal); the permutations in $S_7$ under both conventions; Exercises 1, 2, 3, 7, 14 and 15 (class data for $p = 5, 7, 11, 13$); and the actions of $C_2$ on $C_8$ of objection 1. Everything in the main line agreed. Thirteen objections were raised: 3 `error`, 1 `gap`, 2 `unclear`, 7 `nit`. All are fixed; none is open.

1. **grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic**, `error`. "Why it is tempting" said that all non-trivial actions of $C_p$ on a cyclic group give isomorphic products. That is false: $C_2$ acting on $C_8$ by multiplication by $3$, $5$ and $7$ gives three groups of order $16$ with $1, 5, 6, 4$, then $1, 3, 4, 8$, then $1, 9, 2, 4$ elements of orders $1, 2, 4, 8$ (and $C_2$ on $C_{15}$ gives three groups too). *Fixed:* the sentence now says "cyclic of prime order $q$", with the reason ($\mathrm{Aut}(N) \cong (\mathbb{Z}/q)^\times$ is cyclic, so it has one subgroup of order $p$). The $C_8$ example is added under "Where the argument fails" as a second witness, showing that images of the same size are not enough. The script builds the three products and asserts their element-order counts and their three different images.
2. **grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic**, `nit`. "Two actions of a cyclic group $H$ with the same image ... give isomorphic products" needs $H$ finite: for $H = \mathbb{Z}$ acting on $C_{11}$ by multiplication by $4$ and by $5 = 4^2$ the images agree and the products differ. *Fixed:* "finite cyclic".
3. **x.grp.zoo.small-nonabelian-semidirect-products.10**, `error`. "Where else" said that with images of the same size and a cyclic acting group the products agree, which the $C_8$ example of objection 1 refutes. *Fixed:* now "with the same image, or conjugate images, and a finite cyclic acting group", matching the cited theorem, followed by a pointer to the $C_8$ example.
4. **grp.zoo.f20-not-dicyclic.proof-count-involutions**, comparison paragraph, `error`. It said the count of involutions "is the invariant that also separates the other groups of order $20$"; but $C_{20}$, $C_{10} \times C_2$, $D_{10}$, $\mathrm{Dic}_5$, $F_{20}$ have $1, 3, 11, 1, 5$, so $C_{20}$ and $\mathrm{Dic}_5$ tie. The unit was marked `script` though the script did not assert this sentence. *Fixed:* the paragraph now gives the five counts, says the count singles out $F_{20}$ among the five and, with commutativity, tells all five apart, and says that these five being all the groups of order $20$ is not proved here and not used. The script asserts the five counts, the tie, and that the pair (abelian or not, count) differs across the five.
5. **Front matter**, `assumes` entry for grp.pgroups.order-p-squared, `nit`. Its reason named Exercise 13, which takes $H_3/Z_0 \cong C_3 \times C_3$ from the data sheet instead. *Fixed:* the reason now names Exercises 5 and 16 only; checked against both solutions.
6. **Front matter**, `assumes` entry for grp.sylow.sylow-of-gl and the connection from grp.zoo.heisenberg-p, `nit`. "the Sylow $p$-subgroup of $GL_3(\mathbb{F}_p)$": it is not unique. *Fixed:* "a Sylow $p$-subgroup" in both reasons (the definition already said "a").
7. **grp.zoo.heisenberg-p**, `gap`. $N = \lbrace U(0, b, c) \rbrace$ was said to be normal without a reason. *Fixed:* the definition now shows that $U(a, b, c) \mapsto a$ is a homomorphism onto $\mathbb{F}_p$ by (H1), with kernel $N$, so $N$ is normal ([[grp.homs.kernel-normal]], whose reason in the front matter now names this use), and that $N \cong C_p \times C_p$ by (H1). The script asserts both for $p = 2, 3, 5, 7$.
8. **grp.zoo.heisenberg-p-exponent.proof-one-plus-nilpotent-binomial**; **grp.zoo.f20-not-dicyclic** with **grp.zoo.f20-not-dicyclic.proof-compare-centres** and **grp.zoo.f20-not-dicyclic.proof-count-involutions**; **x.grp.zoo.small-nonabelian-semidirect-products.16**; `unclear`. Three symbols were reused with new meanings: "the group $T$" of [[grp.zoo.d4-realisations]] where $T$ means the translations; $c$ and $b$ for the generators of $\mathrm{Dic}_5$ beside the multiplier $c$ and the $b$ of $C_7 \rtimes C_3$; $Z$ for the matrix $U(0, 0, 1)$ in Proof B of the power formula and for the centre $Z(G)$ in Exercise 16. *Fixed:* the second use is renamed each time: "the group of upper unitriangular $3 \times 3$ matrices over $\mathbb{F}_2$ of part 3"; $\gamma$ (order $5$) and $\beta$ (order $4$) for $\mathrm{Dic}_5$, with a note that [[grp.zoo.dicn-small-and-odd-cases]] calls them $c$ and $b$; and $Z(G)$ written out in full throughout Exercise 16.
9. **grp.zoo.heisenberg-p-exponent.proof-induct-with-a-central-commutator**, comparison paragraph, `nit`. It said Proof B shows that a group with central commutators generated by elements of odd prime order $p$ has exponent $p$; Step 1 alone does not. *Fixed:* the paragraph now gives the missing steps: $[v, u]^p = [v^p, u] = e$ ([[grp.solvable.central-commutator-powers]], whose reason in the front matter now names this use), and an induction on the length of a product of generators, with $(uv)^p = ([v, u]^p)^{(p-1)/2} = e$ for odd $p$. The script asserts $[v, u]^p = [v^p, u] = e$ in $H_3$ and $H_5$.
10. **x.grp.zoo.small-nonabelian-semidirect-products.03**, `nit`. The exercise asks to compute $[x, y] = xyx^{-1}y^{-1}$, but the solution read it off the data sheet. *Fixed:* the solution now computes $y^{-1} = U(1, 2, 2)$, $xyx^{-1} = U(2, 1, 1)$ and $U(2, 1, 1)\, U(1, 2, 2) = U(0, 0, 1)$ with (H1), and then checks the result against the data sheet. The script asserts each product.
11. **x.grp.zoo.small-nonabelian-semidirect-products.02**, `nit`. "$f^2 = 4x + 4$" set a map equal to an expression. *Fixed:* "$f^2 : x \mapsto 4x + 4$", and likewise for $f^3$ and $f^4$.
12. **x.grp.zoo.small-nonabelian-semidirect-products.12**, `unclear`. "Two ordered pairs ... of distinct elements" could be read as "two distinct ordered pairs". *Fixed:* the statement now says $x_1 \ne x_2$ and $y_1 \ne y_2$.
13. **grp.zoo.heisenberg-p-exponent.proof-one-plus-nilpotent-binomial**, `nit`. "The five other elements other than $I$". *Fixed:* "the other five non-identity elements".

**Script.** `checks/semidirect_small.py` builds the affine groups of $\mathbb{F}_p$ from the composition rule (F1), the Heisenberg groups from (H1) (checked against honest $3 \times 3$ matrix products for $p = 2, 3, 5, 7$), $\mathrm{Dic}_5$ as $C_5 \rtimes C_4$ with inversion, $D_4$ as $C_4 \rtimes C_2$, the groups $C_{20}$, $C_{10} \times C_2$, $D_{10}$, the three products $C_8 \rtimes C_2$ and the products $C_n \rtimes C_m$ of round 2 from their multiplication rules, and permutations of seven and five points with sympy, composed right to left as in the lesson. It prints one line per unit.

- Units marked `script` have every concrete claim asserted: the pair; the definitions of $C_7 \rtimes C_3$ (the two permutations, the group of order $21$ they generate, the normal form $a^i b^j = f_{2^j, i}$, $bab^{-1} = a^2$) and of $F_{20}$; both data sheets in full (element orders, the classes listed by name, centres, derived subgroups, all ten and all fourteen subgroups by brute force, the normal ones, the stabilisers, $D \cong D_5$); both proofs of the sheet for order $21$ and the proof of the sheet for $F_{20}$, including the conjugation formulas, the fixed points and the centralisers; [[grp.zoo.f20-not-dicyclic]] and both its proofs (the two centres, the involution counts, the two actions, and the involution counts $1, 3, 11, 1, 5$ of $C_{20}$, $C_{10} \times C_2$, $D_{10}$, $\mathrm{Dic}_5$, $F_{20}$ with the claims made about them); the three examples, including both readings of $ba$ and $a^2 b$ in [[grp.zoo.eg-order-21-in-s7]]; the five false statements with their witnesses, including the three products $C_8 \rtimes C_2$, their images in $\mathrm{Aut}(C_8)$ and their element-order counts; and Exercises 1, 2, 3 (including the direct computation of $y^{-1}$, $xyx^{-1}$ and $[x, y]$), 4, 6, 7, 12, 13 and 14. For Exercise 7 the script finds all $42$ elements of the normaliser of $\langle a \rangle$ in $S_7$ by search; for Exercise 14 it finds the $24$ five-cycles, the six subgroups of order $5$ and the normaliser of order $20$ in $S_5$; for Exercise 13 it lists all nineteen subgroups of $H_3$.
- The statements about every prime $p$ ([[grp.zoo.heisenberg-p]], [[grp.zoo.affine-group-of-fp]], [[grp.zoo.heisenberg-p-data-sheet]], [[grp.zoo.heisenberg-p-exponent]]) and their proofs are asserted only for instances: every $p \le 13$ and every $d$ dividing $p - 1$ for the affine groups; $p = 2, 3, 5, 7$ for the product rule (H1), the inverse, the homomorphism $U(a, b, c) \mapsto a$ with kernel $N$, the subgroup $\langle U(1, 0, 0) \rangle = \lbrace U(a, 0, 0) \rbrace$ meeting $N$ in $I$, the factorisation $U(a, b, c) = U(0, b, c)\, U(a, 0, 0)$ and the shear; $p = 2, 3, 5$ for the Heisenberg data sheet and the power rule of Proof B; $p = 3, 5$ for $[v, u]^p = [v^p, u] = e$ in the comparison after Proof B; $p = 2, 3, 5, 7$ and all $n \le 2p + 1$ for the power formula. An instance check is not a proof, so these units are marked `attacked` but not `script`. So is Exercise 15, whose formula is checked for $p \le 13$ only.
- Some units marked `script` also make claims about every prime or every group. The mark covers only their concrete claims; each general claim is tested only at the instances named here, and otherwise rests on the proof or citation given in the unit. In [[grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic]], that all non-trivial actions of $C_p$ on $C_q$ give one product is tested for every pair of primes with $p$ dividing $q - 1$ and $pq \le 60$, by an explicit isomorphism $(i, j) \mapsto (i, rj)$; the theorem for a finite cyclic $H$ is tested on every $C_n \rtimes C_m$ with $n \le 20$, $m \le 8$, $nm \le 120$, on all $39$ pairs of different actions with the same image, by the same kind of isomorphism ($\mathrm{Aut}(C_n)$ is abelian, so there conjugate images are equal images; the case of a non-abelian $\mathrm{Aut}(N)$ is not tested). "For every odd prime $p$" in [[grp.zoo.eg-heisenberg-and-elementary-abelian]] (same element orders as $C_p^3$, not abelian, $p^2 + p - 1$ classes against $p^3$) and in [[grp.zoo.false-exponent-p-means-abelian]] (exponent $p$, not abelian) is tested at $p = 3, 5, 7$. "For an odd prime $p$" in [[grp.zoo.eg-dihedral-inside-affine-group]] is tested at $p = 5, 7$. The general sentences under "Where the argument fails" in [[grp.zoo.false-odd-order-groups-are-abelian]] (a non-trivial action gives a non-abelian product), [[grp.zoo.false-faithful-action-gives-trivial-centre]] (an element of $N$ is central exactly when $H$ fixes it) and [[grp.zoo.false-normal-subgroup-of-prime-order-is-central]] (the image in $\mathrm{Aut}(N)$ has order dividing $|G|$ and $p - 1$) are tested only on the witnesses of those units.
- Exercise 5 rests on quoted classification theorems; the script checks only its arithmetic and its witness. Exercises 8, 9, 10, 11 and 16 are proofs or proof-reading exercises with no concrete claims beyond those asserted elsewhere, and are marked `attacked` but not `script`.

### Round 2 (5 December 2026)

**Attack.** A fresh attacker, given only the lesson file, examined every unit changed in round 1 and found all round-1 objections resolved, including the three errors and the gap. By hand the attacker re-derived (H1), the inverse, the conjugation by $U(1, 0, 0)$ and the normality of $N$; both centre computations and the case analysis in both proofs of [[grp.zoo.f20-not-dicyclic]]; both proofs of the power formula, including Step 1 and the factorisation $U(a, b, c) = Y^b X^a Z^c$; the exponent-$p$ argument after them; the true statement for finite cyclic $H$ (two surjections from a cyclic $H$ onto the same image differ by an automorphism of $H$); the non-isomorphism of the two actions of $\mathbb{Z}$ on $C_{11}$; and Exercises 10, 12 and 16. By script the attacker checked (H1) and the inverse against $3 \times 3$ matrix products for $p = 2, 3, 5, 7$; the conjugation and power formulas and the Step 1 rule in $H_2$, $H_3$, $H_5$; the element orders of $H_p$ for $p \le 7$; Exercises 2 and 3; $C_5 \rtimes C_4$ for multiplication by $2$, $3$ and $4$; the involution counts $1, 3, 11, 1, 5$ of the five groups of order $20$; the three products $C_8 \rtimes C_2$ and the three $C_{15} \rtimes C_2$; and every $C_n \rtimes C_m$ with $n \le 24$, $m \le 12$, $nm \le 120$, finding no counterexample to the lesson's statements about images. The tally, the `check` attributes and the Script bullets in scope agreed. No error and no gap was found. Six objections were raised, all `nit`; all are fixed.

1. **x.grp.zoo.small-nonabelian-semidirect-products.16**, `nit`. "Oddness is needed only because for $p = 2$ exponent $2$ forces $G$ to be abelian": the proof never uses oddness; for $p = 2$ no group meets the hypotheses, so the statement is vacuous there. *Fixed:* "Oddness is not used in the proof; it only excludes $p = 2$, where no such $G$ exists, because exponent $2$ forces $G$ to be abelian."
2. **grp.zoo.heisenberg-p**, `nit`. "It is a semidirect product" showed $N$ normal, $\langle U(1, 0, 0) \rangle \cap N = \lbrace I \rbrace$ and the conjugation formula, but not that $N \langle U(1, 0, 0) \rangle = H_p$. *Fixed:* the definition now says that $U(1, 0, 0)^a = U(a, 0, 0)$ by (H1), so $\langle U(1, 0, 0) \rangle = \lbrace U(a, 0, 0) \rbrace$, and that $U(a, b, c) = U(0, b, c)\, U(a, 0, 0)$ by (H1) (the cross term is $0 \cdot 0$), so $N \langle U(1, 0, 0) \rangle = H_p$. The script asserts the powers, the intersection, the factorisation, the product set and the shear for $p = 2, 3, 5, 7$.
3. **grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic**, `nit`. The statement is about any $H$, but "Why it is tempting" and "Where the argument fails" spoke of relabelling a generator of $H$, which assumes $H$ cyclic. *Fixed:* both now say "composing the action with an automorphism of $H$ (for cyclic $H$, relabelling a generator)".
4. **Front matter**, `assumes`, `nit`. The reason for grp.solvable.commutator said both proofs of the power formula use the commutator, though Proof A does not; grp.homs.aut-of-cyclic is also used in two false statements; grp.cosets.lagrange is also used in Exercise 5. *Fixed,* each use checked against the text: grp.solvable.commutator now names the data sheets, Proof B of the power formula, the false statement on exponent $p$ and Exercises 3 and 16, and says Proof A does not use it; grp.homs.aut-of-cyclic adds the false statements on groups of odd order ($\mathrm{Aut}(C_7)$ has order $6$), on normal subgroups of prime order ($\mathrm{Aut}(N)$ has order $p - 1$) and on semidirect products with the same factors ($\mathrm{Aut}(C_q)$ and the automorphisms of $\mathbb{Z}/8$), and the solution of Exercise 5; grp.cosets.lagrange now names Proof A of the sheet of order $21$ and the proof of the sheet of $F_{20}$ for subgroup orders, both proofs of the sheet of order $21$ for element orders, and the solution of Exercise 5 for groups of prime order.
5. **grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic** and **front matter**, `nit`. [[grp.products.unique-nontrivial-action-of-prime]], quoted in "Why it is tempting", was in neither `assumes` nor `connections`, and [[grp.products.semidirect-cyclic-acting-group]], quoted as "What is true", appeared only as a connection. *Fixed:* both are now in `assumes`, each with the units that quote them (the false statement, and the Where else of Exercises 11 and 10); a connection is added from the false statement, `contrasts-with` [[grp.products.unique-nontrivial-action-of-prime]], since its witness keeps $N = C_5$ of prime order but takes $H = C_4$, not of prime order; and the Connections section says so.
6. **Check record**, Script bullets, `nit`. Several units marked `script` contain claims about every prime or every group ("cyclic of prime order $q$" and the theorem for finite cyclic $H$ in the false statement on semidirect products; "for every odd prime $p$" in [[grp.zoo.eg-heisenberg-and-elementary-abelian]] and [[grp.zoo.false-exponent-p-means-abelian]]), and the record did not say how far the mark reaches. *Fixed:* a bullet under **Script** says that the mark covers only concrete claims and names the instances at which each general claim is tested. The script now tests those instances: all non-trivial actions of $C_p$ on $C_q$ for $pq \le 60$; all $39$ pairs of different actions with the same image among the $C_n \rtimes C_m$ with $n \le 20$, $m \le 8$, $nm \le 120$, each by an explicit isomorphism; and $H_p$ against $C_p^3$ for $p = 3, 5, 7$.

**No objection in round 2.** The other units changed in round 1 drew no objection: the comparison after the proofs of [[grp.zoo.f20-not-dicyclic]]; the renamed symbols in [[grp.zoo.f20-not-dicyclic]], its two proofs, Proof A of the power formula and Exercise 16 (apart from objection 1); the comparison after the proofs of the power formula; Exercises 2, 3, 10 and 12; and the reasons in the front matter for grp.pgroups.order-p-squared, grp.sylow.sylow-of-gl, grp.homs.kernel-normal and grp.solvable.central-commutator-powers.
