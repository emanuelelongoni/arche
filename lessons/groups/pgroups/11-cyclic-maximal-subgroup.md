---
id: lesson.grp.pgroups.cyclic-maximal-subgroup
title: p-groups with a cyclic subgroup of index p
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.maximal-subgroups
    reason: Part 1 of the normal-form theorem uses that a subgroup of index p of a finite p-group is normal with quotient of order p; Exercises 6 and 12 and the example of order 16 use that maximal subgroups are the subgroups of index p.
  - id: grp.homs.aut-of-cyclic
    reason: Part 4 of the normal-form theorem uses that a -> ra is an automorphism of Z/N when r is prime to N; the false statement on dihedral or quaternion groups counts the automorphisms of order 2 of a cyclic 2-group.
  - id: grp.products.semidirect-product
    reason: Part 4 of the normal-form theorem builds the group with given data as a quotient of the external semidirect product Z/N x| Z/pN; the non-example C_4 x| C_4 is an external semidirect product.
  - id: grp.products.internal-semidirect-product
    reason: The definition of the modular group recognises it as the semidirect product of <x> and <y>.
  - id: grp.products.internal-direct-product
    reason: Proof A of the theorem on units writes the units modulo 2^m as <-1> x <5>; part 3 of the theorem on the modular group and Exercises 3, 4 and 14 recognise direct products of two subgroups.
  - id: grp.foundations.order-of-power
    reason: The proofs of the normal-form theorem (part 6), of the theorem on units, of the data of the four families and of the properties of the modular group compute the order of a power of an element, and use that an element g other than e of a p-group has order p times the order of g^p.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The proof of the theorem on units uses that a cyclic group has one subgroup of order p, made of the solutions of r^p = 1; the data of the four families and Proof B of the classification use that a cyclic group has one subgroup of each order.
  - id: grp.foundations.commuting-coprime-orders
    reason: Proof A of the theorem on units multiplies an element of order p - 1 by one of order p^(m-1) to get a generator.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: Proof A of the theorem on units takes a generator of the group of non-zero residues modulo p.
  - id: grp.zoo.units-mod-n
    reason: The theorem on units is about the group of units of Z/p^m.
  - id: grp.pgroups.order-p-squared
    reason: Proofs A and B of the classification use that groups of order p and p^2 are abelian, to get n at least 3.
  - id: grp.pgroups.order-p-squared-classification
    reason: Exercises 6 and 12 use that a group of order p^2 is cyclic or C_p x C_p.
  - id: grp.pgroups.subgroups-of-order-p-squared-group
    reason: Exercise 6 uses that C_p x C_p has p + 1 subgroups of order p.
  - id: grp.pgroups.class-two-identities
    reason: Proof A of the properties of the modular group uses the formula for (uv)^m and the multiplicativity of the commutator when commutators are central.
  - id: grp.pgroups.p-th-power-map-class-two
    reason: Proof B of the classification uses that for odd p the p-th power map is a homomorphism into the centre when the derived subgroup is central of exponent p.
  - id: grp.pgroups.order-p-cubed-models
    reason: The definition of the modular group and the example of order 27 identify M_(p^3) with the group C_(p^2) x| C_p of that lesson.
  - id: grp.pgroups.order-p-cubed
    reason: The false statement on four families at order 8 uses that D_4 and Q_8 are the only non-abelian groups of order 8.
  - id: grp.pgroups.central-quotient-of-order-p-squared
    reason: The example of order 81 and Exercise 17 use that every class outside a centre of index p^2 has p elements.
  - id: grp.pgroups.class-number-congruence
    reason: Exercise 17 compares the class number of the modular group with the largest possible one.
  - id: grp.pgroups.counting-subgroups
    reason: Exercise 16 compares its counts with the congruence modulo p for the number of subgroups of each order.
  - id: grp.pgroups.cyclic-iff-one-maximal
    reason: Exercise 4 uses that a p-group with cyclic G/G' is cyclic.
  - id: grp.homs.first-isomorphism
    reason: Proof B of the classification computes the order of the kernel of the p-th power map from the order of its image; Exercise 21 composes surjective homomorphisms.
  - id: grp.homs.correspondence
    reason: The example of order 16 and Exercises 3 and 6 find the subgroups of index p as preimages of subgroups of a quotient.
  - id: grp.cosets.product-formula
    reason: Exercises 5, 6, 7 and 16 compute the order of an intersection or of a product of two subgroups.
  - id: grp.cosets.index-two-normal
    reason: Exercise 3 uses that a subgroup of index 2 is normal.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: Exercise 6 uses that the quotient of a non-abelian group by its centre is not cyclic.
  - id: grp.cosets.fermat-euler
    reason: Exercise 19 uses Fermat's theorem to get r = 1 modulo p from r^p = 1.
  - id: grp.cosets.lagrange
    reason: Exercise 1 uses that a group of order 8 has no element of order 3.
  - id: grp.solvable.commutator
    reason: Commutators are [x, y] = x y x^-1 y^-1 throughout; part 6 of the normal-form theorem computes [y, x].
  - id: grp.solvable.derived-subgroup
    reason: Part 6 of the normal-form theorem, the data of the four families and Exercise 4 find derived subgroups, using that G' is the smallest normal subgroup with abelian quotient.
  - id: grp.zoo.dn
    reason: The pair and the definition identify the group with data (-1, 0) with the symmetries of a regular polygon.
  - id: grp.zoo.q8
    reason: The definition identifies the generalised quaternion group of order 8 with Q_8.
  - id: grp.zoo.dicn
    reason: The definition notes that the generalised quaternion groups are the dicyclic groups of 2-power order.
  - id: grp.abelian.unique-subgroup-of-order-p-cyclic
    reason: Exercise 12 uses that an abelian p-group with one subgroup of order p is cyclic.
  - id: grp.actions.cauchy
    reason: Exercise 21 uses that a non-trivial 2-group contains an involution.
  - id: grp.linear.order-of-gl
    reason: Exercise 13 uses the order of GL_2(F_3).
  - id: grp.sylow.conjugacy
    reason: Exercise 13 uses that all Sylow 2-subgroups are conjugate, hence isomorphic.
techniques: [tech.take-an-outside-element-and-find-its-relations, tech.act-on-normal-subgroup-by-automorphisms, tech.change-the-presentation, tech.rewrite-to-a-normal-form, tech.build-a-semidirect-product, tech.expand-one-plus-nilpotent-binomially, tech.compute-with-central-commutators, tech.separate-existence-completeness-distinctness, tech.distinguish-by-an-invariant, tech.count-elements-by-order, tech.lift-from-a-quotient, tech.work-in-a-quotient, tech.abelianise, tech.rule-out-a-complement-by-element-orders, tech.recognise-a-product-from-inside, tech.realise-inside-a-concrete-group, tech.reach-a-known-generating-set, tech.act-by-conjugation-on-elements, tech.class-equation, tech.pin-down-a-map-by-generator-images, tech.count-by-successive-choices, tech.tabulate-and-guess, tech.partition-and-compare-sizes, tech.search-the-small-groups-first]
connections:
  - from: grp.pgroups.cyclic-maximal-subgroup
    rel: generalises
    to: grp.classification.nonabelian-order-8
    reason: Every non-abelian group of order 8 has an element of order 4, so the case p = 2, n = 3 of the theorem is the statement that the non-abelian groups of order 8 are D_4 and Q_8.
  - from: grp.pgroups.cyclic-maximal-subgroup
    rel: uses
    to: grp.pgroups.units-mod-prime-power
    reason: The action of an outside element on the cyclic subgroup is a solution of r^p = 1 modulo p^(n-1), and the theorem on units lists the solutions.
  - from: grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup
    rel: same-idea-as
    to: grp.pgroups.non-abelian-order-p-cubed-odd.proof-extend-a-normal-subgroup-of-order-p-squared
    reason: Both write the action of an outside element on a cyclic subgroup of index p as x -> x^r, cut r down by r^p = 1, and then correct the outside element to make its p-th power trivial.
  - from: grp.pgroups.cyclic-maximal-subgroup.proof-kernel-of-the-p-th-power-map
    rel: same-idea-as
    to: grp.pgroups.non-abelian-order-p-cubed-odd.proof-kernel-of-the-p-th-power-map
    reason: Both find an element of order p outside the cyclic subgroup by counting the kernel of the p-th power map, which is a homomorphism for odd p.
  - from: grp.pgroups.unique-subgroup-of-order-p
    rel: uses
    to: grp.pgroups.cyclic-maximal-subgroup
    reason: The p-groups with one subgroup of order p are found by reducing to groups with a cyclic subgroup of index p and reading the number of subgroups of order p off this classification.
  - from: grp.pgroups.order-16-with-element-of-order-8
    rel: specialises
    to: grp.pgroups.cyclic-maximal-subgroup
    reason: An element of order 8 in a group of order 16 generates a subgroup of index 2, so the non-abelian groups of order 16 with such an element are the case n = 4 of the theorem.
  - from: grp.pgroups.false-modular-distinguished-by-order-statistics
    rel: same-idea-as
    to: grp.pgroups.false-order-statistics-determine-p-cubed
    reason: In both, a group with central commutators of order p has the same number of elements of each order as an abelian group, because the commutator drops out of the p-th power.
  - from: grp.pgroups.false-index-two-cyclic-outside-2-groups
    rel: same-idea-as
    to: grp.classification.false-index-two-cyclic-means-dihedral
    reason: Both refute "a cyclic subgroup of index 2 makes a non-abelian group dihedral" by an action x -> x^r with r^2 = 1 other than inversion.
  - from: grp.pgroups.cyclic-index-p-normal-form
    rel: specialises
    to: grp.extensions.h2-of-cyclic
    reason: A group with a cyclic normal subgroup A and cyclic quotient of order p is an extension with cyclic quotient; the data (r, s) with s fixed by the action, taken up to the change s -> s + c sigma, is the description of such extensions given there.
checks:
  scripts: [checks/cyclic_maximal_subgroup.py]
  attack: {date: 2026-12-10, objections: 5, open: 0, note: "first mathematical attack with SageMath"}
---

# p-groups with a cyclic subgroup of index p

Throughout, $p$ is a prime, $n \ge 2$ is an integer and $N = p^{n-1}$, so that a group of order $p^n$ with a cyclic subgroup of index $p$ has a cyclic subgroup of order $N$. Groups are written multiplicatively with identity $e$. Commutators are $[x, y] = x y x^{-1} y^{-1}$ ([[grp.solvable.commutator]]). $Z(G)$ is the centre and $G'$ the derived subgroup ([[grp.solvable.derived-subgroup]]). An *involution* is an element of order $2$. Congruences between exponents of an element $x$ of order $N$ are read modulo $N$: $x^a = x^b$ exactly when $a \equiv b \pmod N$.

Names. $D_m$ is the dihedral group of order $2m$, so the dihedral group of order $2^n$ is $D_{2^{n-1}}$. The other three families of this lesson are named by their **order**: $Q_{2^n}$, $SD_{2^n}$ and $M_{p^n}$ have order $2^n$, $2^n$ and $p^n$.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-d8-and-q16 check=attacked,script -->
**Two groups of order $16$ around a cyclic group of order $8$.**

*Case 1: $D_8$, the symmetries of a regular octagon.* Let $x$ be the rotation through one eighth of a turn and $y$ a reflection ([[grp.zoo.dn]]). The rotations $e, x, \dots, x^7$ form a cyclic subgroup $\langle x \rangle$ of order $8$, the other eight symmetries are the reflections $x^c y$ with $0 \le c \le 7$, and

$$y x y^{-1} = x^{-1}, \qquad y^2 = e .$$

Every reflection is an involution; indeed $(x^c y)^2 = x^c\,(y x^c y^{-1})\,y^2 = x^c x^{-c} y^2 = y^2 = e$. Inside $\langle x \rangle$ there are four elements of order $8$ (the $x^a$ with $a$ odd), two of order $4$ ($x^2$ and $x^6$) and one involution, $x^4$. So $D_8$ has $9$ involutions, $2$ elements of order $4$ and $4$ of order $8$.

*Case 2: $Q_{16}$, a group of $2 \times 2$ complex matrices.* Let $\zeta = e^{2\pi i/8}$, a complex number with $\zeta^4 = -1$ and $\zeta^8 = 1$, and put

$$X = \begin{pmatrix} \zeta & 0 \\ 0 & \zeta^{-1} \end{pmatrix}, \qquad Y = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} .$$

Then $X$ has order $8$, with $X^4 = -I$, and $Y^2 = -I$. Multiplying out, $Y \begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix} Y^{-1} = \begin{pmatrix} b & 0 \\ 0 & a \end{pmatrix}$ for all $a, b$, so

$$Y X Y^{-1} = X^{-1}, \qquad Y^2 = X^4 .$$

The sixteen matrices $X^a$ and $X^a Y$ with $0 \le a \le 7$ are different from one another (eight are diagonal with different entries, eight have zero diagonal and different entries), and the two relations show that a product of any two of them is again one of them: $Y X^a = X^{-a} Y$ moves every $Y$ to the right, and $Y^2$ is replaced by $X^4$. So they form a group of order $16$, called $Q_{16}$. Again $\langle X \rangle$ is cyclic of order $8$ and $Y$ lies outside it. This time

$$(X^c Y)^2 = X^c\,(Y X^c Y^{-1})\,Y^2 = X^c X^{-c}\, Y^2 = Y^2 = X^4 = -I$$

for every $c$: each of the eight elements outside $\langle X \rangle$ has order $4$. So $Q_{16}$ has $1$ involution ($X^4$), $10$ elements of order $4$ and $4$ of order $8$.

**Prompt.** Both groups have order $16$, a cyclic subgroup of order $8$, and an outside element that inverts its generator. What is the one difference between the two descriptions? In $Q_{16}$, could a different choice of the outside element make its square the identity, so that $Q_{16}$ would turn out to be $D_8$ after all? Which elements are central in each group, and what is the quotient by the centre?

<details>
<summary>What the two cases share</summary>

In both groups there is an element $x$ of order $8$ and an element $y$ outside $\langle x \rangle$ with $y x y^{-1} = x^{-1}$; the only difference is $y^2$, which is $e$ in $D_8$ and $x^4$ in $Q_{16}$. These two facts fix the whole multiplication table: every element is $x^a y^b$ with $0 \le a < 8$ and $b \in \lbrace 0, 1 \rbrace$, and a product of two such elements is brought back to this form by $y x^a = x^{-a} y$ and the value of $y^2$.

No other choice of the outside element helps. The outside elements are the $x^c y$, and the computation above shows that each of them has the same square as $y$: the factor $x^c$ is cancelled by its own conjugate $x^{-c}$. So the groups are different: one has $9$ involutions and the other $1$. The value of $y^2$ is not free either. Since $y$ commutes with $y^2$ and inverts every element of $\langle x \rangle$, the element $y^2 = x^s$ satisfies $x^s = x^{-s}$, so $s \in \lbrace 0, 4 \rbrace$. For the action $x \mapsto x^{-1}$ these are the only two groups.

In both groups $x^a$ commutes with $y$ exactly when $x^a = x^{-a}$, that is $a \in \lbrace 0, 4 \rbrace$, and no element $x^a y$ commutes with $x$ (it conjugates $x$ to $x^{-1} \ne x$). So the centre is $\lbrace e, x^4 \rbrace$ in both. In the quotient by the centre the image of $x$ has order $4$, the image of $y$ inverts it and has square the identity (in $Q_{16}$ because $y^2 = x^4$ is now trivial): both quotients are $D_4$.

Two questions remain, and this lesson answers them. Which other actions on $\langle x \rangle$ can an outside element have, when $\langle x \rangle$ has order $p^{n-1}$? An outside element of a group of order $p^n$ acts by $x \mapsto x^r$ with $r^p \equiv 1$, so this is a question about the units modulo $p^{n-1}$. And for each action, when can the outside element be corrected so that its $p$-th power is $e$? For inversion the outside elements all have the same square, so the extension splits exactly when that square is already $e$. For the other non-trivial actions an outside element with $p$-th power $e$ always exists.

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.units-mod-prime-power check=attacked,script -->
**Theorem (the units modulo a prime power).** Let $m \ge 1$ and write $U(p^m)$ for the group of units of the ring $\mathbb{Z}/p^m$ under multiplication ([[grp.zoo.units-mod-n]]); it has $p^{m-1}(p-1)$ elements, the residues prime to $p$.

1. *The key congruences.* If $p$ is odd, then $(1 + p)^{p^j} \equiv 1 + p^{j+1} \pmod{p^{j+2}}$ for every $j \ge 0$. For $p = 2$, $\ 5^{2^j} \equiv 1 + 2^{j+2} \pmod{2^{j+3}}$ for every $j \ge 0$.
2. *$p$ odd.* $U(p^m)$ is cyclic. The residues congruent to $1$ modulo $p$ form its subgroup $\langle 1 + p \rangle$, of order $p^{m-1}$. If $m \ge 2$, the solutions of $r^p \equiv 1 \pmod{p^m}$ are exactly the $p$ residues
   $$r \equiv 1 + k p^{m-1} \pmod{p^m}, \qquad 0 \le k \le p - 1,$$
   and the elements of order $p$ are those with $k \ne 0$.
3. *$p = 2$.* $U(2)$ is trivial and $U(4) = \lbrace 1, -1 \rbrace$. If $m \ge 3$, then $5$ has order $2^{m-2}$ in $U(2^m)$, the subgroups $\langle -1 \rangle$ and $\langle 5 \rangle$ meet only in $1$, and
   $$U(2^m) = \langle -1 \rangle \times \langle 5 \rangle \cong C_2 \times C_{2^{m-2}} .$$
   It is not cyclic. It has exactly three involutions,
   $$-1, \qquad 1 + 2^{m-1}, \qquad -1 + 2^{m-1},$$
   so the solutions of $r^2 \equiv 1 \pmod{2^m}$ are these three residues and $1$.

In the rest of the lesson the theorem is applied with modulus $N = p^{n-1}$, that is with $m = n - 1$: the exponents $p^{m-1}$ and $2^{m-1}$ become $p^{n-2}$ and $2^{n-2}$.

<!-- unit: kind=theorem id=grp.pgroups.cyclic-index-p-normal-form check=attacked -->
**Theorem (a cyclic subgroup of index $p$: data, normal form, existence).** Let $n \ge 2$ and $N = p^{n-1}$.

1. *Data.* Let $G$ be a group of order $p^n$, let $x \in G$ have order $N$ and let $y \in G$ lie outside $\langle x \rangle$. Then $\langle x \rangle$ is normal in $G$, and there are integers $r$ and $s$, unique modulo $N$, with
   $$y x y^{-1} = x^r, \qquad y^p = x^s .$$
   They satisfy
   $$r^p \equiv 1 \pmod N, \qquad s\,(r - 1) \equiv 0 \pmod N .$$
   We call $(x, y)$ a *pair of $G$ with data $(r, s)$*, and we call a pair of integers $(r, s)$ *admissible* (for $p$ and $n$) if it satisfies the two congruences.
2. *Normal form.* In the situation of part 1, every element of $G$ is $x^a y^b$ for exactly one $a$ with $0 \le a < N$ and one $b$ with $0 \le b < p$. For all integers $a, c$ and all $b, d$ with $0 \le b, d < p$,
   $$(x^a y^b)(x^c y^d) = x^{a + c r^b}\, y^{b + d}, \qquad \text{where } y^{b+d} = x^s\, y^{b + d - p} \text{ if } b + d \ge p .$$
3. *Uniqueness.* If $G_1$ has a pair $(x_1, y_1)$ and $G_2$ has a pair $(x_2, y_2)$ with the same data modulo $N$, then $x_1^a y_1^b \mapsto x_2^a y_2^b$ is an isomorphism $G_1 \to G_2$.
4. *Existence.* For every admissible $(r, s)$ there is a group of order $p^n$ that has a pair with data $(r, s)$.
5. *Powers.* In the situation of part 1, let $c$ and $b$ be integers with $b \ge 0$, and put $\rho = r^b$. Then for every $j \ge 1$
   $$(x^c y^b)^j = x^{c\,(1 + \rho + \rho^2 + \cdots + \rho^{j-1})}\; y^{bj} .$$
   In particular, with $\sigma = 1 + r + \cdots + r^{p-1}$,
   $$(x^c y)^p = x^{c\sigma + s},$$
   and $(x, x^c y)$ is a pair of $G$ with data $(r,\ c\sigma + s)$. If $p \nmid j$, then $(x, y^j)$ is a pair of $G$ with data $(r^j,\ js)$.
6. *Centre and derived subgroup.* In the situation of part 1: if $r \equiv 1 \pmod N$ then $G$ is abelian. If $r \not\equiv 1 \pmod N$ then $G$ is not abelian,
   $$Z(G) = \lbrace x^a : a\,(r - 1) \equiv 0 \pmod N \rbrace, \qquad G' = \langle x^{r-1} \rangle, \qquad [y, x] = x^{r-1},$$
   and $\lvert Z(G) \rvert \cdot \lvert G' \rvert = N$.

So a group of order $p^n$ with a cyclic subgroup of index $p$ is determined, up to isomorphism, by one admissible pair of numbers; but different admissible pairs can give isomorphic groups, because the pair $(x, y)$ can be chosen in many ways. Part 5 says how the data changes when $y$ is replaced by $x^c y$ or by $y^j$. The classification consists of using these two changes to reach a shortest list.

<!-- unit: kind=definition id=grp.pgroups.modular-group check=attacked,script -->
**Definition (the modular group $M_{p^n}$).** Let $n \ge 3$, and $n \ge 4$ if $p = 2$. The pair $(1 + p^{n-2},\ 0)$ is admissible: by the binomial theorem $(1 + p^{n-2})^p = 1 + p \cdot p^{n-2} + \cdots$, where every later term is divisible by $p^{2(n-2)}$, and $2(n-2) \ge n - 1$ because $n \ge 3$. The *modular group* $M_{p^n}$ is the group of order $p^n$ with a pair $(x, y)$ with this data:

$$M_{p^n}: \qquad \lvert x \rvert = p^{n-1}, \qquad y \notin \langle x \rangle, \qquad y x y^{-1} = x^{1 + p^{n-2}}, \qquad y^p = e .$$

It exists and is unique up to isomorphism by parts 4 and 3 of [[grp.pgroups.cyclic-index-p-normal-form]]. Since $y^p = e$ and $y \notin \langle x \rangle$, the subgroup $\langle y \rangle$ has order $p$ and meets $\langle x \rangle$ only in $e$, so $M_{p^n}$ is the semidirect product $\langle x \rangle \rtimes \langle y \rangle \cong C_{p^{n-1}} \rtimes C_p$ ([[grp.products.internal-semidirect-product]]) in which a generator of $C_p$ acts by $x \mapsto x^{1 + p^{n-2}}$. It is not abelian, because $1 + p^{n-2} \not\equiv 1 \pmod{p^{n-1}}$. For $n = 3$ and $p$ odd it is the group $C_{p^2} \rtimes C_p$ of [[grp.pgroups.order-p-cubed-models]]. For $p = 2$ and $n = 3$ the same recipe gives nothing new ([[grp.pgroups.false-four-families-at-order-8]]), which is why $n \ge 4$ is required there.

<!-- unit: kind=definition id=grp.pgroups.dihedral-quaternion-semidihedral check=attacked,script -->
**Definition (dihedral, generalised quaternion and semidihedral $2$-groups).** Let $p = 2$, so $N = 2^{n-1}$. Each of the following pairs is admissible, and each group is the group of order $2^n$ with a pair $(x, y)$ with the data shown; it exists and is unique up to isomorphism by [[grp.pgroups.cyclic-index-p-normal-form]].

- *Dihedral*, $n \ge 3$: $D_{2^{n-1}}$ has data $(-1, 0)$, that is $y x y^{-1} = x^{-1}$ and $y^2 = e$. It is the group of symmetries of a regular polygon with $2^{n-1}$ sides, with $x$ a rotation through $1/2^{n-1}$ of a turn and $y$ a reflection ([[grp.zoo.dn]]).
- *Generalised quaternion*, $n \ge 3$: $Q_{2^n}$ has data $(-1,\ 2^{n-2})$, that is $y x y^{-1} = x^{-1}$ and $y^2 = x^{2^{n-2}}$. The data is admissible because $2^{n-2} \cdot (-2) \equiv 0 \pmod{2^{n-1}}$. A model: with $\zeta = e^{2 \pi i / 2^{n-1}}$, the complex matrices $X = \begin{pmatrix} \zeta & 0 \\ 0 & \zeta^{-1} \end{pmatrix}$ and $Y = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ generate a group of order $2^n$ in which $(X, Y)$ is a pair with this data, by the computation made for $n = 4$ in [[grp.pgroups.pair-d8-and-q16]]: $X$ has order $2^{n-1}$, $Y X Y^{-1} = X^{-1}$ and $Y^2 = -I = X^{2^{n-2}}$. For $n = 3$ this is $Q_8$ ([[grp.zoo.q8]]), and $Q_{2^n}$ is the dicyclic group of order $2^n$ ([[grp.zoo.dicn]]).
- *Semidihedral*, $n \ge 4$: $SD_{2^n}$ has data $(-1 + 2^{n-2},\ 0)$, that is $y x y^{-1} = x^{-1 + 2^{n-2}}$ and $y^2 = e$. The data is admissible because $(-1 + 2^{n-2})^2 = 1 - 2^{n-1} + 2^{2n-4} \equiv 1 \pmod{2^{n-1}}$. As $y^2 = e$, $SD_{2^n} = \langle x \rangle \rtimes \langle y \rangle \cong C_{2^{n-1}} \rtimes C_2$.

The element $z = x^{2^{n-2}}$, the only involution of $\langle x \rangle$, appears in all of them; in $Q_{2^n}$ it is $y^2$.

<!-- unit: kind=theorem id=grp.pgroups.cyclic-maximal-subgroup check=attacked,script -->
**Theorem ($p$-groups with a cyclic subgroup of index $p$).** Let $G$ be a non-abelian group of order $p^n$ that has a cyclic subgroup of index $p$. Then $n \ge 3$, and:

- if $p$ is odd, $G \cong M_{p^n}$;
- if $p = 2$ and $n = 3$, $G$ is isomorphic to exactly one of $D_4$ and $Q_8$;
- if $p = 2$ and $n \ge 4$, $G$ is isomorphic to exactly one of $D_{2^{n-1}}$, $Q_{2^n}$, $SD_{2^n}$ and $M_{2^n}$.

Conversely, each group named is a non-abelian group of order $p^n$ with a cyclic subgroup of index $p$. In terms of data $(r, s)$ modulo $N = p^{n-1}$:

| group | defined for | $r$ | $s$ |
|---|---|---|---|
| $M_{p^n}$ | $n \ge 3$ ($n \ge 4$ if $p = 2$) | $1 + p^{n-2}$ | $0$ |
| $D_{2^{n-1}}$ | $n \ge 3$ | $-1$ | $0$ |
| $Q_{2^n}$ | $n \ge 3$ | $-1$ | $2^{n-2}$ |
| $SD_{2^n}$ | $n \ge 4$ | $-1 + 2^{n-2}$ | $0$ |

Where the hypotheses are used: that $\lvert G \rvert$ is a prime power makes the cyclic subgroup normal and brings in the units modulo a prime power, whose short list of elements of order $p$ is the heart of the proof; without it the list is longer ([[grp.pgroups.false-index-two-cyclic-outside-2-groups]]). The abelian groups with a cyclic subgroup of index $p$ are $C_{p^n}$ and $C_{p^{n-1}} \times C_p$ (Exercise 14).

<!-- unit: kind=theorem id=grp.pgroups.two-groups-of-maximal-class-data check=attacked,script -->
**Theorem (the four families of $2$-groups: involutions, centre, derived subgroup).** Let $n \ge 4$, let $G$ be one of $D_{2^{n-1}}$, $Q_{2^n}$, $SD_{2^n}$, $M_{2^n}$ with its pair $(x, y)$, and put $z = x^{2^{n-2}}$. The elements outside $\langle x \rangle$ are the $x^c y$ with $0 \le c < 2^{n-1}$, and:

| | $D_{2^{n-1}}$ | $Q_{2^n}$ | $SD_{2^n}$ | $M_{2^n}$ |
|---|---|---|---|---|
| $(x^c y)^2$ | $e$ | $z$ | $e$ if $c$ is even, $z$ if $c$ is odd | $x^{2c(1 + 2^{n-3})}$ |
| order of $x^c y$ | $2$ | $4$ | $2$ if $c$ is even, $4$ if $c$ is odd | the order of $x^c$, or $2$ if $x^c = e$ |
| number of involutions | $2^{n-1} + 1$ | $1$ | $2^{n-2} + 1$ | $3$ |
| $Z(G)$ | $\lbrace e, z \rbrace$ | $\lbrace e, z \rbrace$ | $\lbrace e, z \rbrace$ | $\langle x^2 \rangle$, of order $2^{n-2}$ |
| $G'$ | $\langle x^2 \rangle$, of order $2^{n-2}$ | $\langle x^2 \rangle$ | $\langle x^2 \rangle$ | $\lbrace e, z \rbrace$ |

For $n = 3$ the columns for $D_4$ and $Q_8$ hold as written (with $z = x^2$, $5$ involutions against $1$, and $Z(G) = G' = \lbrace e, x^2 \rbrace$).

The first three families have a centre of order $2$ and a quotient $G/G'$ of order $4$, the least that a non-abelian $2$-group can have; these are $2$-groups *of maximal class* (their nilpotency class is $n - 1$, the largest possible for order $2^n$. In each family $G' = \langle x^2 \rangle$, and taking the commutator subgroup $[\langle x^{2^i} \rangle,G]$ gives $\langle x^{2^{i+1}} \rangle$, because $r-1$ is twice an odd number. See [[grp.nilpotent.dihedral-nilpotent]]). That they are the only $2$-groups of maximal class is true but is not proved in this lesson. The modular group is at the other extreme: its centre has index $4$ and its derived subgroup has order $2$.

<!-- unit: kind=theorem id=grp.pgroups.modular-group-properties check=attacked,script -->
**Theorem (the modular group).** Let $M = M_{p^n}$ with its pair $(x, y)$, where $n \ge 3$, and $n \ge 4$ if $p = 2$. Put $w = x^{p^{n-2}}$, an element of order $p$.

1. $[y, x] = w$, the derived subgroup is $M' = \langle w \rangle$ of order $p$, and the centre is $Z(M) = \langle x^p \rangle$, of order $p^{n-2}$ and index $p^2$. In particular $M' \le Z(M)$.
2. For all integers $a$ and $b$ with $b \ge 0$:
   $$(x^a y^b)^p = x^{ap} \quad (p \text{ odd}), \qquad (x^a y^b)^2 = x^{2a + ab\,2^{n-2}} = x^{2a}\, w^{ab} \quad (p = 2) .$$
3. The elements $g$ with $g^p = e$ are the $p^2$ elements $w^i y^b$ ($0 \le i, b < p$). They form a subgroup $\langle w \rangle \times \langle y \rangle \cong C_p \times C_p$.
4. The bijection $x^a y^b \mapsto (x^a, y^b)$ from $M$ to the abelian group $\langle x \rangle \times \langle y \rangle \cong C_{p^{n-1}} \times C_p$ preserves the order of every element. So $M$ and $C_{p^{n-1}} \times C_p$ have the same number of elements of each order: $p^2 - 1$ of order $p$, and $p^{k+1} - p^k$ of order $p^k$ for $2 \le k \le n - 1$.

The restriction $n \ge 4$ for $p = 2$ is used in parts 2 to 4: the exponent $2a + ab\,2^{n-2} = 2a(1 + b\,2^{n-3})$ has the same power of $2$ in it as $2a$ only when $2^{n-3}$ is even.

## Proofs

<!-- unit: kind=proof id=grp.pgroups.cyclic-index-p-normal-form.proof-cosets-and-a-central-quotient of=grp.pgroups.cyclic-index-p-normal-form check=attacked -->
**Proof of the normal-form theorem.**

*Idea.* The $p$ cosets of $\langle x \rangle$ are represented by $e, y, \dots, y^{p-1}$, which gives the normal form; the two congruences come from letting $y^p$ act on $x$ and letting $y$ act on $y^p$. For existence, start from a semidirect product in which the outside element has too large an order, and divide by a central subgroup that forces $y^p = x^s$.

Write $A = \langle x \rangle$.

*Part 1.* $A$ has order $N = p^{n-1}$, so index $p$, and a subgroup of index $p$ of a finite $p$-group is normal with quotient of order $p$ ([[grp.pgroups.maximal-subgroups]]). So $y x y^{-1} \in A$, say $y x y^{-1} = x^r$, and $r$ is determined modulo $N$ because $x$ has order $N$. Conjugation by $y$ is a homomorphism, so $y x^m y^{-1} = x^{rm}$ for every integer $m$, and by induction on $k \ge 0$

$$y^k x^m y^{-k} = x^{m r^k} . \tag{1}$$

In $G/A$, of order $p$, the coset $yA$ is not the identity, so it has order $p$; hence $y^p \in A$, say $y^p = x^s$, with $s$ determined modulo $N$. Now $y^p$ lies in the abelian group $A$, so it commutes with $x$, and (1) with $k = p$, $m = 1$ gives $x = y^p x y^{-p} = x^{r^p}$: so $r^p \equiv 1 \pmod N$. Also $y$ commutes with its own power $y^p = x^s$, and (1) with $k = 1$, $m = s$ gives $x^s = y x^s y^{-1} = x^{rs}$: so $s(r - 1) \equiv 0 \pmod N$.

*Part 2.* Since $yA$ has order $p$ in $G/A$, the cosets $A, yA, \dots, y^{p-1}A$ are different, and there are $p = [G : A]$ of them, so they are all the cosets. As $A$ is normal, $y^b A = A y^b$. So every element of $G$ lies in exactly one $A y^b$ with $0 \le b < p$, and is there $x^a y^b$ for exactly one $a$ with $0 \le a < N$. For the product, (1) gives $y^b x^c = x^{c r^b} y^b$, so

$$(x^a y^b)(x^c y^d) = x^a\, x^{c r^b}\, y^b y^d = x^{a + c r^b}\, y^{b+d},$$

and if $b + d \ge p$ then $y^{b+d} = y^p\, y^{b+d-p} = x^s\, y^{b+d-p}$ with $0 \le b + d - p < p$.

*Part 3.* By part 2 applied to both groups, $f \colon x_1^a y_1^b \mapsto x_2^a y_2^b$ ($0 \le a < N$, $0 \le b < p$) is a well-defined bijection. The rule of part 2 expresses the normal form of a product through $a, b, c, d$ and the residues of $r$ and $s$ modulo $N$ alone, and these residues are the same in the two groups. So $f(gh) = f(g) f(h)$ for all $g, h \in G_1$, and $f$ is an isomorphism.

*Part 4.* Let $(r, s)$ be admissible. From $r \cdot r^{p-1} \equiv 1 \pmod N$, $r$ is prime to $N$, so $\alpha \colon a \mapsto ra$ is an automorphism of the additive group $\mathbb{Z}/N$ ([[grp.homs.aut-of-cyclic]]), and $\alpha^p$ is the identity because $r^p \equiv 1$. Hence $\alpha^{pN}$ is the identity too, and $k \mapsto \alpha^k$ is a well-defined homomorphism from $\mathbb{Z}/pN$ to $\operatorname{Aut}(\mathbb{Z}/N)$. Let $S$ be the semidirect product $\mathbb{Z}/N \rtimes \mathbb{Z}/pN$ for this homomorphism ([[grp.products.semidirect-product]]): its elements are the pairs $(a, k)$ and $(a, k)(c, l) = (a + r^k c,\ k + l)$. Put $X = (1, 0)$ and $T = (0, 1)$. Then $X$ has order $N$, $T$ has order $pN$, $T X T^{-1} = X^r$, and every element of $S$ is $X^a T^k = (a, k)$ for exactly one $a$ modulo $N$ and one $k$ modulo $pN$.

The element $T^p$ commutes with $T$, and with $X$ because $T^p X T^{-p} = X^{r^p} = X$; as $X$ and $T$ generate $S$, $T^p$ is central. The element $X^{-s}$ commutes with $X$, and with $T$ because $T X^{-s} T^{-1} = X^{-rs} = X^{-s}$ (here $rs \equiv s$ is the second congruence); so $X^{-s}$ is central. Therefore

$$W = X^{-s}\, T^{p}$$

is central in $S$, and $W^k = X^{-sk}\, T^{pk}$ for every integer $k$. By the uniqueness of the form $X^a T^k$, $W^k = e$ exactly when $pk \equiv 0 \pmod{pN}$ and $sk \equiv 0 \pmod N$, that is, exactly when $N$ divides $k$. So $C = \langle W \rangle$ is a central, hence normal, subgroup of order $N$, and $G = S/C$ has order $N \cdot pN / N = p^n$.

Let $x = XC$ and $y = TC$. *The order of $x$ is $N$:* $x^a = e$ means $X^a = W^k = X^{-sk} T^{pk}$ for some $k$; comparing forms, $pk \equiv 0 \pmod{pN}$, so $N \mid k$, and then $a \equiv -sk \equiv 0 \pmod N$. *$y$ is not in $\langle x \rangle$:* otherwise $T = X^a W^k = X^{a - sk} T^{pk}$ for some $a, k$, so $pk \equiv 1 \pmod{pN}$, which is impossible because $p$ divides $pk$ and $pN$ but not $1$. *The relations:* $y x y^{-1} = x^r$ because $T X T^{-1} = X^r$, and $y^p = T^p C = X^s W C = x^s$. So $(x, y)$ is a pair of $G$ with data $(r, s)$.

*Part 5.* Put $g = x^c y^b$ and $\sigma_j = 1 + \rho + \cdots + \rho^{j-1}$. By (1), $g x^m g^{-1} = x^c\,(y^b x^m y^{-b})\,x^{-c} = x^{m\rho}$. We show $g^j = x^{c\sigma_j} y^{bj}$ by induction on $j$; for $j = 1$ it is the definition of $g$. If it holds for $j$, then

$$g^{j+1} = g \cdot x^{c \sigma_j} y^{bj} = (g\, x^{c\sigma_j}\, g^{-1})\; g\; y^{bj} = x^{c \sigma_j \rho}\; x^c y^b\; y^{bj} = x^{c(1 + \rho \sigma_j)}\, y^{b(j+1)},$$

and $1 + \rho\sigma_j = \sigma_{j+1}$. For $b = 1$ and $j = p$ this reads $(x^c y)^p = x^{c\sigma} y^p = x^{c\sigma + s}$. The element $x^c y$ lies in the coset $Ay \ne A$, so it is outside $A$, and it conjugates $x$ to $x^c x^r x^{-c} = x^r$; so $(x, x^c y)$ is a pair with data $(r, c\sigma + s)$. If $p \nmid j$, then $y^j A = (yA)^j \ne A$, so $y^j \notin A$; by (1) $y^j x y^{-j} = x^{r^j}$, and $(y^j)^p = (y^p)^j = x^{js}$. So $(x, y^j)$ is a pair with data $(r^j, js)$.

*Part 6.* If $r \equiv 1$, then $x$ and $y$ commute; they generate $G$ by part 2, so $G$ is abelian. Let $r \not\equiv 1 \pmod N$. An element $x^a y^b$ with $0 < b < p$ conjugates $x$ to $x^{r^b}$. If this were $x$, then $r^b \equiv 1$; choosing integers $u, v$ with $ub + vp = 1$ (possible as $p \nmid b$) we would get $r = (r^b)^u (r^p)^v \equiv 1$, which is excluded. So no element outside $A$ commutes with $x$: the centre lies in $A$, and $G$ is not abelian. An element $x^a$ commutes with $x$; it is central exactly when it also commutes with $y$, that is when $x^a = y x^a y^{-1} = x^{ra}$, that is when $a(r - 1) \equiv 0 \pmod N$.

For the derived subgroup, $[y, x] = y x y^{-1} x^{-1} = x^{r-1}$. The subgroup $D = \langle x^{r-1} \rangle$ of the cyclic group $A$ is carried to itself by conjugation by $x$ and by $y$ (which raises its elements to the power $r$), so it is normal in $G$. In $G/D$ the images of $x$ and $y$ commute and generate, so $G/D$ is abelian and $G' \le D$; and $D \le G'$ because $x^{r-1}$ is a commutator. So $G' = D$. Finally let $d = \gcd(r - 1, N)$. The congruence $a(r-1) \equiv 0 \pmod N$ holds exactly when $N/d$ divides $a$, so $\lvert Z(G) \rvert = d$; and $x^{r-1}$ has order $N/d$ ([[grp.foundations.order-of-power]]). So $\lvert Z(G) \rvert \cdot \lvert G' \rvert = N$. $\blacksquare$

*Uses.* [[grp.pgroups.maximal-subgroups]] (the one place where the order must be a power of $p$), [[grp.homs.aut-of-cyclic]], [[grp.products.semidirect-product]], [[grp.foundations.order-of-power]].
*Packaging.* Direct; part 5 by induction on $j$. Part 4 is a construction: the semidirect product $S$ handles the action, and the central quotient handles $y^p = x^s$, so associativity never has to be checked by hand.

<!-- unit: kind=proof id=grp.pgroups.units-mod-prime-power.proof-binomial-expansion-of-1-plus-p of=grp.pgroups.units-mod-prime-power check=attacked -->
**Proof A of the theorem on units: expand powers of $1 + p$ and of $5$.**

*Idea.* Raising $1 + p^{j+1}u$ to the power $p$ multiplies the "distance from $1$" by exactly $p$, because every other term of the binomial expansion is too divisible by $p$ to matter. This gives the exact order of $1 + p$, and of $5$ when $p = 2$. For odd $p$ a primitive root modulo $p$ supplies the part of order $p - 1$.

*Part 1, $p$ odd.* We prove by induction on $j$ that $(1 + p)^{p^j} = 1 + p^{j+1} u_j$ with $u_j \equiv 1 \pmod p$; this is the claim. For $j = 0$, $u_0 = 1$. Suppose it holds for $j$ and write $u = u_j$. By the binomial theorem

$$(1 + p^{j+1}u)^p = 1 + p \cdot p^{j+1} u + \sum_{i=2}^{p-1} \binom{p}{i} p^{i(j+1)} u^i + p^{p(j+1)} u^p .$$

For $2 \le i \le p - 1$ the binomial coefficient is divisible by $p$, so the term is divisible by $p^{1 + 2(j+1)} = p^{2j+3}$, and $2j + 3 \ge j + 3$. The last term is divisible by $p^{p(j+1)}$, and $p(j+1) \ge 3(j+1) \ge j + 3$ because $p \ge 3$. So $(1+p)^{p^{j+1}} \equiv 1 + p^{j+2} u \pmod{p^{j+3}}$, that is $(1+p)^{p^{j+1}} = 1 + p^{j+2} u_{j+1}$ with $u_{j+1} \equiv u \equiv 1 \pmod p$.

*Part 1, $p = 2$.* We prove that $5^{2^j} = 1 + 2^{j+2} u_j$ with $u_j$ odd. For $j = 0$, $5 = 1 + 4$. If it holds for $j$, then

$$5^{2^{j+1}} = (1 + 2^{j+2} u_j)^2 = 1 + 2^{j+3} u_j + 2^{2j+4} u_j^2 = 1 + 2^{j+3}\,(u_j + 2^{j+1} u_j^2),$$

and $u_{j+1} = u_j + 2^{j+1} u_j^2$ is odd. (The same computation started from $3 = 1 + 2$ fails at the first step: $3^2 = 1 + 8$, not $1 + 4 \cdot \text{odd}$. For $p = 2$ the last term of the expansion, $p^{p(j+1)} = 2^{2j+2}$, is at $j = 0$ as large as the main term. This is why $5 = 1 + 2^2$ is used.)

*Part 2.* Let $p$ be odd. By part 1 with $j = m - 1$, $(1+p)^{p^{m-1}} \equiv 1 \pmod{p^m}$; and if $m \ge 2$, part 1 with $j = m - 2$ gives $(1+p)^{p^{m-2}} \equiv 1 + p^{m-1} \not\equiv 1 \pmod{p^m}$. So the order of $1 + p$ in $U(p^m)$ divides $p^{m-1}$ and does not divide $p^{m-2}$: it is $p^{m-1}$ (for $m = 1$ this says that $1 + p$ is the identity). The residues congruent to $1$ modulo $p$ are the $p^{m-1}$ residues $1 + pt$ with $0 \le t < p^{m-1}$; they are units and are closed under multiplication, so they form a subgroup $U_1$ of order $p^{m-1}$, which contains $\langle 1 + p \rangle$, of the same order. So $U_1 = \langle 1 + p \rangle$.

The group $U(p)$ of non-zero elements of the field $\mathbb{F}_p$ is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]); let the integer $g$ be a generator modulo $p$, and let $d$ be the order of $g$ in $U(p^m)$. Since $g^d \equiv 1 \pmod{p^m}$ implies $g^d \equiv 1 \pmod p$, $p - 1$ divides $d$, and $h = g^{d/(p-1)}$ has order $p - 1$ in $U(p^m)$ ([[grp.foundations.order-of-power]]). The elements $h$ and $1 + p$ commute and have coprime orders $p - 1$ and $p^{m-1}$, so $h(1+p)$ has order $(p-1)p^{m-1} = \lvert U(p^m) \rvert$ ([[grp.foundations.commuting-coprime-orders]]). So $U(p^m)$ is cyclic.

Let $m \ge 2$. A cyclic group whose order is divisible by $p$ has exactly one subgroup of order $p$, and it consists of all the solutions of $r^p = 1$ ([[grp.foundations.subgroups-of-cyclic]]); so there are exactly $p$ solutions. The $p$ residues $1 + kp^{m-1}$, $0 \le k < p$, are different modulo $p^m$, and each is a solution: $(1 + kp^{m-1})^p = 1 + kp^m + \cdots$, where every later term is divisible by $p^{2(m-1)}$ and $2(m-1) \ge m$. So they are all the solutions, and those with $k \ne 0$, being different from $1$, have order $p$.

*Part 3.* $U(2) = \lbrace 1 \rbrace$ and $U(4) = \lbrace 1, 3 \rbrace = \lbrace 1, -1 \rbrace$. Let $m \ge 3$. By part 1 with $j = m - 2$, $5^{2^{m-2}} \equiv 1 \pmod{2^m}$, and with $j = m - 3$, $5^{2^{m-3}} \equiv 1 + 2^{m-1} \not\equiv 1 \pmod{2^m}$. So $5$ has order $2^{m-2}$. Every power of $5$ is congruent to $1$ modulo $4$, and $-1$ is not; so $-1 \notin \langle 5 \rangle$ and $\langle -1 \rangle \cap \langle 5 \rangle = \lbrace 1 \rbrace$. The product $\langle -1 \rangle \langle 5 \rangle$ then has $2 \cdot 2^{m-2} = 2^{m-1} = \lvert U(2^m) \rvert$ elements, so it is the whole group, and the group is the internal direct product of the two subgroups ([[grp.products.internal-direct-product]]; the group is abelian, so both are normal).

An element $(-1)^a 5^b$ has square $5^{2b}$, which is $1$ exactly when $5^b$ has order $1$ or $2$, that is when $5^b \in \lbrace 1,\ 5^{2^{m-3}} \rbrace = \lbrace 1,\ 1 + 2^{m-1} \rbrace$. So the solutions of $r^2 = 1$ are $\pm 1$ and $\pm(1 + 2^{m-1})$, and $-(1 + 2^{m-1}) \equiv -1 + 2^{m-1} \pmod{2^m}$ because the two differ by $2^m$. These four residues are different since $m \ge 3$. A cyclic group has at most one involution, and this group has three; so it is not cyclic. $\blacksquare$

*Uses.* [[grp.abelian.finite-subgroup-of-field-cyclic]], [[grp.foundations.order-of-power]], [[grp.foundations.commuting-coprime-orders]], [[grp.foundations.subgroups-of-cyclic]], [[grp.products.internal-direct-product]].
*Packaging.* Induction on $j$ for part 1; then direct.

<!-- unit: kind=proof id=grp.pgroups.units-mod-prime-power.proof-solve-x-squared-equals-one of=grp.pgroups.units-mod-prime-power check=attacked -->
**Proof B of the list of involutions modulo $2^m$: solve $r^2 \equiv 1$ directly.**

*Idea.* $r^2 - 1 = (r - 1)(r + 1)$ is a product of two consecutive even numbers. Only one of them can be divisible by $4$, so that one must carry almost all of the power of $2$.

This proves the last sentence of part 3, and that $U(2^m)$ is not cyclic, without the congruence for powers of $5$; it does not give the decomposition $\langle -1 \rangle \times \langle 5 \rangle$.

Let $m \ge 3$ and let $r$ be an integer with $r^2 \equiv 1 \pmod{2^m}$. Then $r$ is odd, and $2^m$ divides $(r-1)(r+1)$. The even numbers $r - 1$ and $r + 1$ differ by $2$, so one of them is congruent to $2$ modulo $4$: it is divisible by $2$ and not by $4$. Then the other is divisible by $2^{m-1}$. So $r \equiv 1$ or $r \equiv -1 \pmod{2^{m-1}}$, which gives four residues modulo $2^m$:

$$1, \qquad 1 + 2^{m-1}, \qquad -1, \qquad -1 + 2^{m-1} .$$

Conversely each is a solution: $(\pm 1 + 2^{m-1})^2 = 1 \pm 2^m + 2^{2m-2}$, and $2m - 2 \ge m$. They are different modulo $2^m$ because $m \ge 3$ (for $m = 2$ the list collapses to $1, -1$). So $U(2^m)$ has exactly three involutions and is not cyclic. $\blacksquare$

*Uses.* Arithmetic of integers only.
*Packaging.* Direct.

**Comparing the two proofs.** Proof A finds the whole structure of the unit group, by measuring exactly how far a power of $1 + p$ (or of $5$) is from $1$; it needs a primitive root modulo $p$ for the cyclicity when $p$ is odd. Proof B finds only the solutions of $r^2 \equiv 1$ modulo $2^m$, which is all that the classification below needs for $p = 2$, and it uses nothing but the factorisation of $r^2 - 1$. The same direct method works for odd $p$, and gives the solutions of $r^p \equiv 1 \pmod{p^m}$ without knowing that $U(p^m)$ is cyclic (Exercise 19). Proof A is the one that generalises: its part 1 is the computation behind the structure of $1 + p\mathbb{Z}_p$ in the $p$-adic integers, which lies outside group theory and is not pursued here.

<!-- unit: kind=proof id=grp.pgroups.two-groups-of-maximal-class-data.proof-square-the-outside-elements of=grp.pgroups.two-groups-of-maximal-class-data check=attacked -->
**Proof of the data of the four families.**

*Idea.* By the power formula $(x^c y)^2 = x^{c(1 + r) + s}$, so everything is read off from $1 + r$, $r - 1$ and $s$ modulo $2^{n-1}$.

Let $N = 2^{n-1}$ and let $(r, s)$ be the data of $(x, y)$. By part 2 of [[grp.pgroups.cyclic-index-p-normal-form]] the elements outside $\langle x \rangle$ are the $x^c y$, $0 \le c < N$, and by part 5 (with $p = 2$, so $\sigma = 1 + r$)

$$(x^c y)^2 = x^{c(1 + r) + s} .$$

*Squares.* Dihedral: $1 + r = 0$ and $s = 0$, so the square is $e$. Quaternion: $1 + r = 0$ and $s = 2^{n-2}$, so the square is $z$. Semidihedral: $1 + r = 2^{n-2}$ and $s = 0$, so the square is $x^{c 2^{n-2}} = z^c$, which is $e$ for even $c$ and $z$ for odd $c$. Modular: $1 + r = 2 + 2^{n-2} = 2(1 + 2^{n-3})$ and $s = 0$, so the square is $x^{2c(1 + 2^{n-3})}$.

*Orders.* An element $g \ne e$ with $g^2 = e$ has order $2$, and one with $g^2 = z$ has order $4$; this gives the first three columns. In $M_{2^n}$, the number $1 + 2^{n-3}$ is odd because $n \ge 4$, so $x^{2c(1 + 2^{n-3})}$ has the same order as $x^{2c}$ ([[grp.foundations.order-of-power]]). If $x^c$ has order $2^k$ with $k \ge 1$, then $x^{2c}$ has order $2^{k-1}$, so $x^c y$, which is not $e$, has order $2 \cdot 2^{k-1} = 2^k$. If $x^c = e$, the element is $y$, of order $2$.

*Involutions.* The cyclic group $\langle x \rangle$ of order $N$ has exactly one involution, $z$ ([[grp.foundations.subgroups-of-cyclic]]). Outside it the involutions are: all $2^{n-1}$ elements in the dihedral group; none in the quaternion group; the $2^{n-2}$ elements $x^c y$ with $c$ even in the semidihedral group; and in the modular group those $x^c y$ with $x^c$ of order $1$ or $2$, that is $y$ and $zy$. Adding $z$ gives $2^{n-1} + 1$, $1$, $2^{n-2} + 1$ and $3$.

*Centre and derived subgroup.* In each family $r \not\equiv 1 \pmod N$ (for the semidihedral group, $-1 + 2^{n-2} \equiv 1$ would mean $2^{n-2} \equiv 2 \pmod{2^{n-1}}$, which is false for $n \ge 4$). By part 6 of [[grp.pgroups.cyclic-index-p-normal-form]], $Z(G) = \lbrace x^a : a(r-1) \equiv 0 \pmod N \rbrace$ and $G' = \langle x^{r-1} \rangle$. Dihedral and quaternion: $r - 1 = -2$, so $a$ must be divisible by $2^{n-2}$, $Z(G) = \lbrace e, z \rbrace$, and $G' = \langle x^{-2} \rangle = \langle x^2 \rangle$. Semidihedral: $r - 1 = -2 + 2^{n-2} = -2(1 - 2^{n-3})$, and $1 - 2^{n-3}$ is odd, so the condition on $a$ is the same and $x^{r-1}$ generates the same subgroup as $x^2$: again $Z(G) = \lbrace e, z \rbrace$ and $G' = \langle x^2 \rangle$. Modular: $r - 1 = 2^{n-2}$, so $a$ must be even, $Z(G) = \langle x^2 \rangle$, and $G' = \langle x^{2^{n-2}} \rangle = \lbrace e, z \rbrace$.

*The case $n = 3$.* For $D_4$ and $Q_8$, $N = 4$, $r = -1$ and $s$ is $0$ or $2$; the same computations give squares $e$ and $z = x^2$, involution counts $4 + 1$ and $0 + 1$, centre $\lbrace e, x^2 \rbrace$ and derived subgroup $\langle x^2 \rangle$. $\blacksquare$

*Uses.* [[grp.pgroups.cyclic-index-p-normal-form]] (parts 2, 5 and 6), [[grp.foundations.order-of-power]], [[grp.foundations.subgroups-of-cyclic]].
*Packaging.* Direct, one family at a time.

<!-- unit: kind=proof id=grp.pgroups.modular-group-properties.proof-p-th-powers-in-class-two of=grp.pgroups.modular-group-properties check=attacked -->
**Proof A of the properties of the modular group: commutators are central.**

*Idea.* The commutator $[y, x] = w$ is central of order $p$, so the formula for $(uv)^p$ in a group with central commutators applies, and its correction term $w^{ab \cdot p(p-1)/2}$ disappears when $p$ is odd.

*Part 1.* The data is $r = 1 + p^{n-2}$, $s = 0$, and $r \not\equiv 1 \pmod{p^{n-1}}$. By part 6 of [[grp.pgroups.cyclic-index-p-normal-form]], $[y, x] = x^{r-1} = w$, $M' = \langle w \rangle$, and $Z(M)$ consists of the $x^a$ with $a\,p^{n-2} \equiv 0 \pmod{p^{n-1}}$, that is with $p \mid a$: $Z(M) = \langle x^p \rangle$, of order $p^{n-2}$ and index $p^2$. Since $n \ge 3$, $w = (x^p)^{p^{n-3}} \in Z(M)$.

*Part 2.* Since $M' \le Z(M)$, the identities of [[grp.pgroups.class-two-identities]] hold in $M$. Its parts 2 and 3 give $[y^b, x^a] = [y, x]^{ab} = w^{ab}$, and part 4, with $x^a$ and $y^b$ as the two elements and exponent $p$, gives

$$(x^a y^b)^p = x^{ap}\, y^{bp}\, [y^b, x^a]^{p(p-1)/2} = x^{ap}\; w^{ab\,p(p-1)/2},$$

because $y^p = e$. If $p$ is odd, $p(p-1)/2$ is a multiple of $p$ and $w^p = e$, so $(x^a y^b)^p = x^{ap}$. If $p = 2$, $p(p-1)/2 = 1$, and $(x^a y^b)^2 = x^{2a} w^{ab} = x^{2a + ab\,2^{n-2}}$.

*Part 3.* Let $g = x^a y^b$ with $0 \le a < N$ and $0 \le b < p$. If $p$ is odd, $g^p = e$ exactly when $x^{ap} = e$, that is when $p^{n-2}$ divides $a$, that is when $x^a \in \langle w \rangle$. If $p = 2$, $g^2 = x^{2a(1 + b\,2^{n-3})}$; the factor $1 + b\,2^{n-3}$ is odd because $n \ge 4$, so $g^2 = e$ exactly when $x^{2a} = e$, again exactly when $x^a \in \langle w \rangle$. So the solutions of $g^p = e$ are the $p^2$ elements $w^i y^b$. Since $w$ is central, $\langle w \rangle \langle y \rangle$ is an abelian subgroup; $\langle w \rangle \cap \langle y \rangle = \lbrace e \rbrace$ because $\langle y \rangle$ meets $\langle x \rangle$ only in $e$; so it is the direct product of two groups of order $p$ ([[grp.products.internal-direct-product]]), and its elements are exactly the $w^i y^b$.

*Part 4.* In a finite $p$-group an element $g \ne e$ has order $p \cdot \lvert g^p \rvert$ ([[grp.foundations.order-of-power]]). For $g = x^a y^b \in M$, part 2 gives $\lvert g^p \rvert = \lvert x^{ap} \rvert$: for odd $p$ directly, and for $p = 2$ because $1 + b\,2^{n-3}$ is odd. In the abelian group $\langle x \rangle \times \langle y \rangle$, $(x^a, y^b)^p = (x^{ap}, e)$ also has order $\lvert x^{ap} \rvert$. And $x^a y^b = e$ exactly when $(x^a, y^b)$ is the identity, by the uniqueness of the normal form. So the bijection preserves orders. In $C_{p^{n-1}} \times C_p$ the elements of order dividing $p^k$, for $1 \le k \le n - 1$, are the pairs whose first entry has order dividing $p^k$: there are $p^k \cdot p$ of them. Subtracting, there are $p^2 - 1$ elements of order $p$ and $p^{k+1} - p^k$ of order $p^k$ for $2 \le k \le n - 1$. $\blacksquare$

*Uses.* [[grp.pgroups.cyclic-index-p-normal-form]] (part 6), [[grp.pgroups.class-two-identities]], [[grp.products.internal-direct-product]], [[grp.foundations.order-of-power]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.modular-group-properties.proof-sum-a-geometric-series of=grp.pgroups.modular-group-properties check=attacked -->
**Proof B of part 2: sum a geometric series in the exponent.**

*Idea.* The power formula of the normal-form theorem holds for every action $x \mapsto x^r$; for $r = 1 + p^{n-2}$ the series $1 + \rho + \cdots + \rho^{p-1}$ can be summed.

Let $N = p^{n-1}$, $r = 1 + p^{n-2}$ and $\rho = r^b$. By the binomial theorem $\rho = (1 + p^{n-2})^b \equiv 1 + b\,p^{n-2} \pmod N$, since $2(n-2) \ge n - 1$; for the same reason $\rho^i \equiv 1 + ib\,p^{n-2} \pmod N$. So

$$1 + \rho + \cdots + \rho^{p-1} \equiv p + b\,p^{n-2}\,(0 + 1 + \cdots + (p-1)) = p + b\,p^{n-2} \cdot \frac{p(p-1)}{2} \pmod N .$$

If $p$ is odd, $(p-1)/2$ is an integer and $p^{n-2} \cdot p = N$, so the sum is $\equiv p$. If $p = 2$ the sum is $2 + b\,2^{n-2}$. By part 5 of [[grp.pgroups.cyclic-index-p-normal-form]], with $j = p$ and $y^{bp} = e$,

$$(x^a y^b)^p = x^{a(1 + \rho + \cdots + \rho^{p-1})} = \begin{cases} x^{ap} & p \text{ odd}, \\ x^{2a + ab\,2^{n-2}} & p = 2 . \end{cases} \qquad \blacksquare$$

*Uses.* [[grp.pgroups.cyclic-index-p-normal-form]] (part 5).
*Packaging.* Direct.

**Comparing the two proofs of part 2.** Both move every $y$ to the right of every $x$ and count what this costs; they are one idea with two ways of keeping the books. Proof A books the cost as a power of the central commutator $w$, and shows where the prime $2$ differs: the exponent $p(p-1)/2$ is a multiple of $p$ only for odd $p$. It needs the commutators to be central, which holds in $M_{p^n}$ and fails in the dihedral, quaternion and semidihedral groups of order at least $16$ (their derived subgroup $\langle x^2 \rangle$ is not central). Proof B books the cost in the exponent of $x$ and works for every action; it is the computation that gave the squares in the other three families.

<!-- unit: kind=proof id=grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup of=grp.pgroups.cyclic-maximal-subgroup check=attacked -->
**Proof A of the classification (every such group is on the list): let an outside element act, then correct it.**

*Idea.* Take a generator $x$ of the cyclic subgroup and any $y_0$ outside it, with data $(r, s)$. The theorem on units leaves one kind of $r$ for odd $p$ and three for $p = 2$. Replacing $y_0$ by a power changes $r$; replacing it by $x^c y_0$ changes $s$ by $c\sigma$. In every case except $r = -1$ this is enough to reach $s = 0$.

Let $G$ be non-abelian of order $p^n$ with a cyclic subgroup $A = \langle x \rangle$ of index $p$. Groups of order $p$ and $p^2$ are abelian ([[grp.pgroups.order-p-squared]]), so $n \ge 3$. Choose $y_0 \in G \setminus A$. By part 1 of [[grp.pgroups.cyclic-index-p-normal-form]], $(x, y_0)$ is a pair with admissible data $(r, s)$, and by part 6, $r \not\equiv 1 \pmod N$ because $G$ is not abelian. By part 3 it is enough to find, in each case, a pair of $G$ whose data is that of a group on the list. We use part 5 to change the pair, and [[grp.pgroups.units-mod-prime-power]] with modulus $N = p^{n-1}$, that is $m = n - 1 \ge 2$.

*$p$ odd.* Since $r^p \equiv 1$ and $r \not\equiv 1 \pmod{p^{n-1}}$, $r \equiv 1 + kp^{n-2}$ with $1 \le k \le p - 1$.

Step 1 (the action). Choose $j$ with $1 \le j \le p - 1$ and $jk \equiv 1 \pmod p$, and put $y_1 = y_0^j$. Then $(x, y_1)$ is a pair with data $(r^j, js)$, and by the binomial theorem

$$r^j = (1 + kp^{n-2})^j \equiv 1 + jk\,p^{n-2} \equiv 1 + p^{n-2} \pmod{p^{n-1}},$$

since $2(n-2) \ge n - 1$ and $jk\,p^{n-2} \equiv p^{n-2} \pmod{p^{n-1}}$. Write the data of $(x, y_1)$ as $(r_1, s_1)$ with $r_1 = 1 + p^{n-2}$.

Step 2 (the $p$-th power). Admissibility gives $s_1 (r_1 - 1) = s_1 p^{n-2} \equiv 0 \pmod{p^{n-1}}$, so $p$ divides $s_1$; write $s_1 = pt$. As in Proof B of [[grp.pgroups.modular-group-properties]], $\sigma = 1 + r_1 + \cdots + r_1^{p-1} \equiv p \pmod{p^{n-1}}$, because $p$ is odd. So for every integer $c$

$$(x^c y_1)^p = x^{c\sigma + s_1} = x^{p(c + t)} .$$

Take $c = -t$ and $y = x^{-t} y_1$. Then $(x, y)$ is a pair with data $(1 + p^{n-2},\ 0)$, the data of $M_{p^n}$. So $G \cong M_{p^n}$.

*$p = 2$, $n = 3$.* Now $N = 4$, and $r^2 \equiv 1$, $r \not\equiv 1 \pmod 4$ force $r \equiv -1$. Admissibility reads $-2s \equiv 0 \pmod 4$, so $s \equiv 0$ or $2 \pmod 4$. Data $(-1, 0)$ is that of $D_4$ and $(-1, 2)$ that of $Q_8$.

*$p = 2$, $n \ge 4$.* Now $m = n - 1 \ge 3$, so $r$ is one of $-1$, $1 + 2^{n-2}$, $-1 + 2^{n-2}$ modulo $2^{n-1}$. Here $\sigma = 1 + r$.

(i) $r \equiv -1$. Admissibility reads $-2s \equiv 0 \pmod{2^{n-1}}$, so $s \equiv 0$ or $2^{n-2}$. The data is that of $D_{2^{n-1}}$ or of $Q_{2^n}$. No correction is possible or needed: $\sigma = 0$.

(ii) $r \equiv 1 + 2^{n-2}$. Admissibility reads $s\,2^{n-2} \equiv 0 \pmod{2^{n-1}}$, so $s = 2t$ is even. Here $\sigma = 2 + 2^{n-2} = 2(1 + 2^{n-3})$, and $1 + 2^{n-3}$ is odd because $n \ge 4$, so it is invertible modulo $2^{n-2}$: choose $c$ with $c(1 + 2^{n-3}) \equiv -t \pmod{2^{n-2}}$. Then $c\sigma + s = 2\,(c(1 + 2^{n-3}) + t) \equiv 0 \pmod{2^{n-1}}$, and $(x, x^c y_0)$ is a pair with data $(1 + 2^{n-2},\ 0)$: $G \cong M_{2^n}$.

(iii) $r \equiv -1 + 2^{n-2}$. Here $r - 1 = -2(1 - 2^{n-3})$ with $1 - 2^{n-3}$ odd, so admissibility again gives $2s \equiv 0$, that is $s \equiv 0$ or $2^{n-2} \pmod{2^{n-1}}$. And $\sigma = 1 + r = 2^{n-2}$. If $s \equiv 0$ keep $y = y_0$. If $s \equiv 2^{n-2}$ take $y = x y_0$: then $c\sigma + s = 2^{n-2} + 2^{n-2} \equiv 0$. Either way $(x, y)$ is a pair with data $(-1 + 2^{n-2},\ 0)$: $G \cong SD_{2^n}$.

*The converse.* Each group on the list has, by its definition, order $p^n$ and an element $x$ of order $p^{n-1}$, and its $r$ is not $\equiv 1$ modulo $N$ (for the semidihedral group this was checked in the proof of [[grp.pgroups.two-groups-of-maximal-class-data]]), so it is not abelian by part 6. That no two groups on the list are isomorphic is proved separately, in [[grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre]]. $\blacksquare$

*Uses.* [[grp.pgroups.order-p-squared]], [[grp.pgroups.cyclic-index-p-normal-form]] (parts 1, 3, 5, 6), [[grp.pgroups.units-mod-prime-power]] (the solutions of $r^p \equiv 1$), the sum of the series from [[grp.pgroups.modular-group-properties.proof-sum-a-geometric-series]].
*Packaging.* Direct, with a case split on $p$ and then on $r$.

<!-- unit: kind=proof id=grp.pgroups.cyclic-maximal-subgroup.proof-kernel-of-the-p-th-power-map of=grp.pgroups.cyclic-maximal-subgroup check=attacked -->
**Proof B of the classification for odd $p$: the kernel of the $p$-th power map.**

*Idea.* For odd $p$ the group has central commutators of order $p$, so $g \mapsto g^p$ is a homomorphism. Its image is the centre, of order $p^{n-2}$, so its kernel has $p^2$ elements, and only $p$ of them lie in the cyclic subgroup. An outside element of order $p$ therefore exists without any correction by a power of $x$.

This proves only the first case of the theorem: for $p$ odd, $G \cong M_{p^n}$.

Let $p$ be odd, $G$ non-abelian of order $p^n$, $A = \langle x \rangle$ of index $p$; as in Proof A, $n \ge 3$. Choose $y_0 \notin A$ with data $(r, s)$. As in Proof A, $r \equiv 1 + kp^{n-2} \pmod{p^{n-1}}$ with $1 \le k \le p - 1$. By part 6 of [[grp.pgroups.cyclic-index-p-normal-form]],

$$G' = \langle x^{r-1} \rangle = \langle x^{kp^{n-2}} \rangle = \langle x^{p^{n-2}} \rangle, \qquad Z(G) = \lbrace x^a : a\,k\,p^{n-2} \equiv 0 \pmod{p^{n-1}} \rbrace = \langle x^p \rangle .$$

So $G'$ has order $p$ and lies in $Z(G)$ (as $n \ge 3$), and every element of $G'$ has $p$-th power $e$. These are the hypotheses of [[grp.pgroups.p-th-power-map-class-two]], whose part 2 says, $p$ being odd, that $\varphi \colon g \mapsto g^p$ is a homomorphism from $G$ to $Z(G)$. Its image contains $\varphi(x) = x^p$, a generator of $Z(G)$; so $\varphi$ is onto $Z(G)$, which has order $p^{n-2}$, and its kernel $K = \lbrace g : g^p = e \rbrace$ has order $p^n / p^{n-2} = p^2$ ([[grp.homs.first-isomorphism]]). The elements of the cyclic group $A$ with $g^p = e$ form its subgroup of order $p$ ([[grp.foundations.subgroups-of-cyclic]]). So $K \not\le A$: choose $y_1 \in K \setminus A$.

Then $(x, y_1)$ is a pair with data $(r', 0)$; again $r' \equiv 1 + k'p^{n-2}$ with $1 \le k' \le p - 1$. Choose $j$ with $jk' \equiv 1 \pmod p$ and put $y = y_1^j$. By part 5 of the normal-form theorem and the binomial computation of Step 1 of Proof A, $(x, y)$ is a pair with data $(1 + p^{n-2},\ 0)$. So $G \cong M_{p^n}$. $\blacksquare$

*Uses.* [[grp.pgroups.cyclic-index-p-normal-form]] (parts 1, 3, 5, 6), [[grp.pgroups.units-mod-prime-power]], [[grp.pgroups.p-th-power-map-class-two]] (the one place where $p$ odd is used), [[grp.homs.first-isomorphism]], [[grp.foundations.subgroups-of-cyclic]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre of=grp.pgroups.cyclic-maximal-subgroup check=attacked -->
**Proof that the groups on the list are different: count involutions.**

*Idea.* An isomorphism preserves the number of involutions and the order of the centre, and the families differ in both.

This proves the words "exactly one" in the theorem; for odd $p$ there is one group and nothing to prove. For $n = 3$, $D_4$ has $5$ involutions and $Q_8$ has $1$. For $n \ge 4$, by [[grp.pgroups.two-groups-of-maximal-class-data]] the numbers of involutions of $D_{2^{n-1}}$, $Q_{2^n}$, $SD_{2^n}$, $M_{2^n}$ are

$$2^{n-1} + 1 \ >\ 2^{n-2} + 1 \ \ge\ 5 \ >\ 3 \ >\ 1$$

in the order dihedral, semidihedral, modular, quaternion; they are four different numbers. An isomorphism carries involutions to involutions, so no two of the four groups are isomorphic. The centre gives a second reason for one of the six comparisons: $M_{2^n}$ has a centre of order $2^{n-2} \ge 4$, and the other three have a centre of order $2$. $\blacksquare$

*Uses.* [[grp.pgroups.two-groups-of-maximal-class-data]].
*Packaging.* Direct.

**Comparing the proofs of the classification.** Proofs A and B answer the same question, "is there an element of order $p$ outside $A$ acting in the standard way?", in different ways. Proof A changes $y_0$ to $x^c y_0$ and computes the new $p$-th power from the sum $\sigma$; it works for every prime, and it shows exactly when the correction is possible: the equation $c\sigma + s \equiv 0$ must be solvable, and for $p = 2$ and $r = -1$ this reduces to $s \equiv 0$, because $\sigma = 0$. That is the origin of the quaternion groups. Proof B never computes $\sigma$: it counts the solutions of $g^p = e$ through a homomorphism. It is the proof of [[grp.pgroups.non-abelian-order-p-cubed-odd.proof-kernel-of-the-p-th-power-map]] one level up, and it explains the role of the prime $2$ from another side: for $p = 2$ the map $g \mapsto g^2$ is not a homomorphism on these groups ([[grp.pgroups.false-p-th-power-map-homomorphism]]), and the number of solutions of $g^2 = e$ is $2^{n-1} + 2$, $2$, $2^{n-2} + 2$ or $4$ according to the family. Proof A is the one that generalises to other normal subgroups and other quotients, where it becomes the study of extensions with a cyclic quotient ([[grp.extensions.h2-of-cyclic]]). The proof of distinctness is not a third proof of the same thing: listing the groups and telling them apart are separate tasks, and both are needed.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-four-groups-of-order-16-with-element-of-order-8 check=attacked,script -->
**Example (the four non-abelian groups of order $16$ with an element of order $8$).** Take $n = 4$, so $N = 8$ and $z = x^4$. The theorem gives four groups, with data $(r, s)$ modulo $8$ equal to $(7, 0)$, $(7, 4)$, $(3, 0)$, $(5, 0)$.

| | $D_8$ | $Q_{16}$ | $SD_{16}$ | $M_{16}$ |
|---|---|---|---|---|
| $y x y^{-1}$ | $x^7$ | $x^7$ | $x^3$ | $x^5$ |
| $y^2$ | $e$ | $x^4$ | $e$ | $e$ |
| elements of order $2$ | $9$ | $1$ | $5$ | $3$ |
| elements of order $4$ | $2$ | $10$ | $6$ | $4$ |
| elements of order $8$ | $4$ | $4$ | $4$ | $8$ |
| order of the centre | $2$ | $2$ | $2$ | $4$ |
| order of the derived subgroup | $4$ | $4$ | $4$ | $2$ |
| conjugacy classes | $7$ | $7$ | $7$ | $10$ |
| $\langle x^2, y \rangle$ | $D_4$ | $Q_8$ | $D_4$ | $C_4 \times C_2$ |
| $\langle x^2, xy \rangle$ | $D_4$ | $Q_8$ | $Q_8$ | $C_8$ |

The rows on element orders, centre and derived subgroup are [[grp.pgroups.two-groups-of-maximal-class-data]] at $n = 4$: for instance in $SD_{16}$ the outside elements $x^c y$ with $c$ even are four involutions and those with $c$ odd are four elements of order $4$, and $\langle x \rangle$ adds one involution, two elements of order $4$ and four of order $8$. In $M_{16}$ the element $x^c y$ has the order of $x^c$ (or $2$ for $c = 0$), which doubles the count of elements of order $8$. The class numbers are found in Exercise 17.

*The maximal subgroups.* A maximal subgroup has index $2$ ([[grp.pgroups.maximal-subgroups]]), so the quotient by it has order $2$ and it contains the square of every element; in particular it contains $x^2$. In each of the four groups $\langle x^2 \rangle$ is normal of order $4$, and $G/\langle x^2 \rangle$ has order $4$ and is generated by the images of $x$ and $y$, both of order $2$ and different: it is $V_4$. Its three subgroups of order $2$ correspond ([[grp.homs.correspondence]]) to the three maximal subgroups

$$\langle x \rangle, \qquad \langle x^2, y \rangle, \qquad \langle x^2, xy \rangle ,$$

each of order $8$. The first is $C_8$. In the second, $(x^2, y)$ is a pair with $y x^2 y^{-1} = (x^2)^r$ and $y^2 = x^s$: for $D_8$ and $SD_{16}$, $r \equiv -1 \pmod 4$ and $y^2 = e$, giving $D_4$; for $Q_{16}$, $y^2 = x^4 = (x^2)^2$, giving $Q_8$; for $M_{16}$, $r \equiv 1 \pmod 4$, so the subgroup is abelian, and it is $\langle x^2 \rangle \times \langle y \rangle \cong C_4 \times C_2$. In the third, $(xy)^2 = x^{1 + r + s}$ by the power formula: this is $e$ in $D_8$ (giving $D_4$), $x^4$ in $Q_{16}$ and in $SD_{16}$ (giving $Q_8$ both times, since $xy$ inverts $x^2$), and $x^6$ in $M_{16}$, where $xy$ therefore has order $8$ and the subgroup is $\langle xy \rangle \cong C_8$. So the semidihedral group contains one maximal subgroup of each of the three kinds: cyclic, dihedral, quaternion.

<!-- unit: kind=example id=grp.pgroups.eg-modular-groups-of-order-27-and-81 check=attacked,script -->
**Example (the modular groups $M_{27}$ and $M_{81}$).** For $p = 3$ and $n = 3$: $M_{27}$ has $x$ of order $9$, $y$ of order $3$ and $y x y^{-1} = x^4$. This is the group $C_9 \rtimes C_3$ of [[grp.pgroups.order-p-cubed-models]]. Its centre is $\langle x^3 \rangle$, of order $3$, which is also its derived subgroup. By part 2 of [[grp.pgroups.modular-group-properties]], $(x^a y^b)^3 = x^{3a}$; for instance $(xy)^3 = x^{1 + 4 + 16}\, y^3 = x^{21} = x^3$, as the power formula gives directly. So the elements with cube $e$ are the nine elements $x^{3i} y^b$, and $M_{27}$ has $8$ elements of order $3$ and $18$ of order $9$, like $C_9 \times C_3$.

For $n = 4$: $M_{81}$ has $x$ of order $27$, $y$ of order $3$ and $y x y^{-1} = x^{10}$. Its centre is $\langle x^3 \rangle$, of order $9$; its derived subgroup is $\langle x^9 \rangle$, of order $3$; it has $8$ elements of order $3$, $18$ of order $9$ and $54$ of order $27$, like $C_{27} \times C_3$. Its centre has index $9$, so every class outside the centre has $3$ elements ([[grp.pgroups.central-quotient-of-order-p-squared]]) and there are $9 + 72/3 = 33$ conjugacy classes.

<!-- unit: kind=example id=grp.pgroups.eg-c4-by-c4-no-element-of-order-8 check=attacked,script -->
**Non-example ($C_4 \rtimes C_4$ has no cyclic subgroup of index $2$).** Let $G$ be the semidirect product $\langle a \rangle \rtimes \langle b \rangle$ of two cyclic groups of order $4$ in which $b a b^{-1} = a^{-1}$ ([[grp.products.semidirect-product]]). It has order $16$ and is not abelian. The subgroup $\langle a, b^2 \rangle$ is abelian, because $b^2$ acts on $a$ as the square of inversion, and it is $C_4 \times C_2$ with elements of order at most $4$. Every element of $G$ is $a^i b^j$, and those outside $\langle a, b^2 \rangle$ are the ones with $j$ odd. For odd $j$ the element $b^j$ also inverts $a$, and $b^{2j} = b^2$ because $b^4 = e$; so

$$(a^i b^j)^2 = a^i\,(b^j a^i b^{-j})\,b^{2j} = a^i a^{-i} b^{2} = b^2,$$

of order $2$. So every element outside $\langle a, b^2 \rangle$ has order $4$, and $G$ has exponent $4$: one element of order $1$, three of order $2$ and twelve of order $4$. It has no element of order $8$, so the theorem says nothing about it, and it is not one of $D_8$, $Q_{16}$, $SD_{16}$, $M_{16}$. The non-abelian groups of order $16$ without an element of order $8$ are taken up in [[grp.pgroups.order-16-list]].

<!-- unit: kind=false-statement id=grp.pgroups.false-units-mod-2-power-cyclic check=attacked,script -->
**False statement.** "The group of units of $\mathbb{Z}/2^m$ is cyclic for every $m$."

*Why it is tempting.* It is true for every odd prime power, and for $2$ and $4$.

*Witness.* $m = 3$: the units modulo $8$ are $1, 3, 5, 7$, and $3^2 = 9$, $5^2 = 25$, $7^2 = 49$ are all $\equiv 1 \pmod 8$. Every element squares to the identity, so the group is $V_4$.

*Where the argument fails.* The proof for odd $p$ shows that $1 + p$ has order $p^{m-1}$, through $(1 + p)^{p^j} \equiv 1 + p^{j+1} \pmod{p^{j+2}}$. For $p = 2$ and $j = 1$ this would say $3^2 \equiv 1 + 4 \pmod 8$, and it is false: $3^2 = 1 + 2 \cdot 2 + 2^2$, and the last term of the binomial expansion, which for odd $p$ is divisible by a higher power of $p$ than the middle one, is here equal to it. So $1 + 2$ has order $2$ modulo $8$, not $4$.

<!-- unit: kind=false-statement id=grp.pgroups.false-dihedral-or-quaternion-only check=attacked,script -->
**False statement.** "A non-abelian $2$-group with a cyclic subgroup of index $2$ is dihedral or generalised quaternion."

*Why it is tempting.* It is true at order $8$, and the best known examples at every order are of these two kinds. The argument runs: an outside element $y$ acts on $\langle x \rangle$ by an automorphism of order $2$, "so" it inverts $x$.

*Witness.* $SD_{16}$ and $M_{16}$. They are non-abelian of order $16$ with an element of order $8$, and they have $5$ and $3$ involutions, while $D_8$ has $9$ and $Q_{16}$ has $1$.

*Where the argument fails.* At "so it inverts $x$". A cyclic group of order $4$ has only one automorphism of order $2$, inversion; a cyclic group of order $2^m$ with $m \ge 3$ has three, $x \mapsto x^{-1}$, $x \mapsto x^{1 + 2^{m-1}}$ and $x \mapsto x^{-1 + 2^{m-1}}$ ([[grp.pgroups.units-mod-prime-power]]). The last two give the modular and semidihedral groups.

<!-- unit: kind=false-statement id=grp.pgroups.false-four-families-at-order-8 check=attacked,script -->
**False statement.** "The four families give four non-abelian groups of order $8$."

*Why it is tempting.* The four pairs of data make sense for $n = 3$: $N = 4$, and $-1$, $-1 + 2^{n-2} = 1$, $1 + 2^{n-2} = 3$ are residues modulo $4$.

*Witness.* There are only two non-abelian groups of order $8$, $D_4$ and $Q_8$ ([[grp.pgroups.order-p-cubed]]). At $n = 3$ the modular rule $y x y^{-1} = x^{1 + 2} = x^3 = x^{-1}$, $y^2 = e$ is the dihedral rule, so it gives $D_4$ again. The semidihedral rule $y x y^{-1} = x^{-1 + 2} = x$, $y^2 = e$ gives an abelian group, $C_4 \times C_2$.

*Where the argument fails.* The three residues $-1$, $1 + 2^{n-2}$, $-1 + 2^{n-2}$ are different from one another and from $1$ modulo $2^{n-1}$ only when $n \ge 4$. Modulo $4$ the only residue of order $2$ is $-1$.

<!-- unit: kind=false-statement id=grp.pgroups.false-modular-distinguished-by-order-statistics check=attacked,script -->
**False statement.** "$M_{p^n}$ and $C_{p^{n-1}} \times C_p$ can be told apart by their numbers of elements of each order."

*Why it is tempting.* One group is abelian and the other is not, and for the other three families of $2$-groups the number of involutions already separates everything.

*Witness.* $M_{16}$ and $C_8 \times C_2$: each has $1$ element of order $1$, $3$ of order $2$, $4$ of order $4$ and $8$ of order $8$. More generally part 4 of [[grp.pgroups.modular-group-properties]] gives a bijection between $M_{p^n}$ and $C_{p^{n-1}} \times C_p$ that preserves the order of every element.

*Where the argument fails.* The order of $x^a y^b$ is decided by its $p$-th power, and in $M_{p^n}$ that is $x^{ap}$ (raised to an odd power when $p = 2$, which does not change its order), exactly as if $x$ and $y$ commuted: the commutator $w$ enters $(x^a y^b)^p$ only through $w^{ab\,p(p-1)/2}$, which is trivial or harmless. The two groups are told apart by commutativity, or by the order of the centre, not by element orders. The same happens at order $p^3$ ([[grp.pgroups.false-order-statistics-determine-p-cubed]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-all-proper-subgroups-cyclic check=attacked,script -->
**False statement.** "A non-abelian $p$-group has a proper subgroup that is not cyclic."

*Why it is tempting.* It is true for every odd $p$, and for all non-abelian $2$-groups but one (Exercise 12). The argument runs: take a central element $c$ of order $p$ and an element $g$ of order $p$ outside $\langle c \rangle$; then $\langle c, g \rangle \cong C_p \times C_p$ is not cyclic, and it has order $p^2$, less than the order of a non-abelian $p$-group.

*Witness.* $Q_8$. Its proper subgroups have order $1$, $2$ or $4$. A subgroup of order $4$ that is not cyclic would be $V_4$, with three involutions; but $Q_8$ has one involution. So every proper subgroup of $Q_8$ is cyclic.

*Where the argument fails.* At "an element $g$ of order $p$ outside $\langle c \rangle$". In $Q_8$ the only element of order $2$ is the central one. The groups with exactly one subgroup of order $p$ are the subject of [[grp.pgroups.unique-subgroup-of-order-p]].

<!-- unit: kind=false-statement id=grp.pgroups.false-cyclic-index-p-always-splits check=attacked,script -->
**False statement.** "If a non-abelian $p$-group $G$ has a cyclic subgroup $A$ of index $p$, then $A$ has a complement: $G = A \rtimes H$ for a subgroup $H$ of order $p$."

*Why it is tempting.* It is true for odd $p$, and for the dihedral, semidihedral and modular $2$-groups: in each, the element $y$ of the definition has order $p$ and $\langle y \rangle$ is a complement. Proof A of the classification seems to produce such a $y$ every time, by correcting $y_0$ to $x^c y_0$.

*Witness.* $Q_{2^n}$ for every $n \ge 3$. A complement to $\langle x \rangle$ would have order $2$ and be generated by an involution outside $\langle x \rangle$, and the only involution of $Q_{2^n}$ is $z \in \langle x \rangle$.

*Where the argument fails.* The correction changes $y_0^p = x^s$ to $x^{c\sigma + s}$ with $\sigma = 1 + r + \cdots + r^{p-1}$. For $r = -1$ and $p = 2$, $\sigma = 0$: every outside element has the same square, and if that square is $z$ it cannot be removed. Compare [[grp.pgroups.false-q8-is-split]].

<!-- unit: kind=false-statement id=grp.pgroups.false-index-two-cyclic-outside-2-groups check=attacked,script -->
**False statement.** "Let $m \ge 3$ be odd. A non-abelian group of order $2m$ with a cyclic subgroup of index $2$ is the dihedral group $D_m$."

*Why it is tempting.* It is true when $m$ is a power of an odd prime, by the argument of this lesson: an outside element $y$ acts on $\langle x \rangle$ by $x \mapsto x^r$ with $r^2 \equiv 1$ and $r \not\equiv 1 \pmod m$; the units modulo an odd prime power form a cyclic group, with the single involution $-1$; and $y^2 = x^s$ with $-2s \equiv 0 \pmod m$ forces $s \equiv 0$.

*Witness.* $m = 15$. The residue $4$ satisfies $4^2 = 16 \equiv 1 \pmod{15}$, so $x \mapsto x^4$ is an automorphism of order $2$ of $C_{15} = \langle x \rangle$; let $G = \langle x \rangle \rtimes \langle y \rangle$ with $y$ of order $2$ and $y x y^{-1} = x^4$. It is non-abelian of order $30$. The element $x^a$ commutes with $y$ exactly when $4a \equiv a \pmod{15}$, that is when $5 \mid a$, so $x^5$ is a central element of order $3$. In $D_{15}$, where $y x y^{-1} = x^{-1}$, the element $x^a$ is central only when $-2a \equiv 0 \pmod{15}$, that is $a \equiv 0$, and no reflection commutes with $x$: the centre of $D_{15}$ is trivial. So $G \not\cong D_{15}$. (Also $(x^a y)^2 = x^{5a}$, so $G$ has $5$ involutions, and $D_{15}$ has $15$.)

*Where the argument fails.* At "the units form a cyclic group". Modulo $15$ there are three involutions, $4$, $11$ and $14 = -1$. The list of possible actions is short only because the modulus is a prime power; this is where the classification uses that $G$ is a $p$-group. See also [[grp.classification.false-index-two-cyclic-means-dihedral]].

## Exercises

In the exercises, "the four groups of order $2^n$" are $D_{2^{n-1}}$, $Q_{2^n}$, $SD_{2^n}$ and $M_{2^n}$ with $n \ge 4$, each with its pair $(x, y)$ as in the definitions, and $z = x^{2^{n-2}}$.

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the moduli $8$, $16$, $9$ and $27$: write the group of units as a product of cyclic groups, say whether it is cyclic, and list its elements of order $2$ and its elements of order $3$.

<details>
<summary>Solution</summary>

**Answer.**

- Modulo $8$: $\lbrace 1, 3, 5, 7 \rbrace \cong C_2 \times C_2$, not cyclic. Order $2$: $3, 5, 7$. Order $3$: none.
- Modulo $16$: $\langle -1 \rangle \times \langle 5 \rangle \cong C_2 \times C_4$, not cyclic. Order $2$: $7, 9, 15$. Order $3$: none.
- Modulo $9$: $\langle 2 \rangle \cong C_6$, cyclic. Order $2$: $8$. Order $3$: $4, 7$.
- Modulo $27$: $\langle 2 \rangle \cong C_{18}$, cyclic. Order $2$: $26$. Order $3$: $10, 19$.

*Modulo $8$.* $3^2 = 9$, $5^2 = 25$, $7^2 = 49$ are all $\equiv 1$.

*Modulo $16$.* There are $8$ units. The powers of $5$ are $5, 9, 13, 1$, so $5$ has order $4$, and $-1 = 15$ is not among them. By part 3 of [[grp.pgroups.units-mod-prime-power]] with $m = 4$ the involutions are $-1 = 15$, $1 + 8 = 9$ and $-1 + 8 = 7$; directly, $15^2 = 225 = 14 \cdot 16 + 1$, $9^2 = 81 = 5 \cdot 16 + 1$, $7^2 = 49 = 3 \cdot 16 + 1$. A group of order $8$ has no element of order $3$ ([[grp.cosets.lagrange]]); the same holds modulo $8$.

*Modulo $9$.* There are $6$ units. The powers of $2$ are $2, 4, 8, 7, 5, 1$, so $2$ has order $6$ and generates. In a cyclic group of order $6$ generated by $2$ the element of order $2$ is $2^3 = 8 = -1$ and those of order $3$ are $2^2 = 4$ and $2^4 = 7$; these are $1 + 3$ and $1 + 6$, as part 2 of the theorem says.

*Modulo $27$.* There are $18$ units. $2^3 = 8$, $2^6 = 64 \equiv 10$, $2^9 \equiv 80 \equiv 26 = -1$. So the order of $2$ divides $18$ and divides neither $6$ nor $9$; it is $18$, and $2$ generates. The element of order $2$ is $2^9 = 26$, and those of order $3$ are $2^6 = 10$ and $2^{12} \equiv 100 \equiv 19$; these are $1 + 9$ and $1 + 18$.

**Techniques.** None from the registry. The solution computes powers and reads the rest off the theorem on units.

**Where else.** [[grp.abelian.eg-units-mod-16]]; [[grp.zoo.units-mod-n]]; [[grp.homs.aut-of-cyclic]], where these groups are the automorphism groups of $C_8$, $C_{16}$, $C_9$, $C_{27}$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Each of the following is a group of order $16$ with an element $x$ of order $8$ and an element $y \notin \langle x \rangle$:

- (a) $y x y^{-1} = x^7$, $y^2 = e$;
- (b) $y x y^{-1} = x^7$, $y^2 = x^4$;
- (c) $y x y^{-1} = x^3$, $y^2 = e$;
- (d) $y x y^{-1} = x^5$, $y^2 = e$.

For each, find the number of involutions, the centre and the derived subgroup.

<details>
<summary>Solution</summary>

**Answer.** Involutions: $9$, $1$, $5$, $3$. Centre: $\langle x^4 \rangle$, $\langle x^4 \rangle$, $\langle x^4 \rangle$, $\langle x^2 \rangle$. Derived subgroup: $\langle x^2 \rangle$, $\langle x^2 \rangle$, $\langle x^2 \rangle$, $\langle x^4 \rangle$.

Write $y x y^{-1} = x^r$ and $y^2 = x^s$. The elements are $x^a$ and $x^c y$ with $0 \le a, c < 8$.

*Involutions.* In $\langle x \rangle$ there is one, $x^4$. Outside, $(x^c y)^2 = x^c\,(y x^c y^{-1})\,y^2 = x^{c(1 + r) + s}$. In (a), $1 + r = 8 \equiv 0$ and $s = 0$: all eight outside elements are involutions, $9$ in all. In (b), $1 + r \equiv 0$ and $s = 4$: every outside element squares to $x^4$, so there are none outside, $1$ in all. In (c), $1 + r = 4$: $(x^c y)^2 = x^{4c}$ is $e$ exactly for $c$ even, four elements, $5$ in all. In (d), $1 + r = 6$: $(x^c y)^2 = x^{6c}$ is $e$ exactly when $8 \mid 6c$, that is $c \in \lbrace 0, 4 \rbrace$, two elements, $3$ in all.

*Centre.* No $x^c y$ commutes with $x$, since it conjugates $x$ to $x^r \ne x$. And $x^a$ commutes with $y$ exactly when $x^{ra} = x^a$, that is $a(r - 1) \equiv 0 \pmod 8$. For $r = 7$: $6a \equiv 0$, so $4 \mid a$. For $r = 3$: $2a \equiv 0$, so $4 \mid a$. For $r = 5$: $4a \equiv 0$, so $a$ is even.

*Derived subgroup.* $[y, x] = x^{r-1}$ generates a subgroup $D$ of $\langle x \rangle$ that is normal in $G$, and $G/D$ is generated by two commuting elements, so $G' = D$. For $r = 7$, $D = \langle x^6 \rangle = \langle x^2 \rangle$; for $r = 3$, $D = \langle x^2 \rangle$; for $r = 5$, $D = \langle x^4 \rangle$.

The groups are $D_8$, $Q_{16}$, $SD_{16}$ and $M_{16}$.

**Techniques.** [[tech.rewrite-to-a-normal-form]]: every element is brought to the form $x^a$ or $x^c y$, and squares and conjugates are computed in that form.

**Where else.** [[grp.pgroups.two-groups-of-maximal-class-data]], the same computation for every $n$; [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]]; [[grp.pgroups.order-16-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Let $n \ge 4$. For each of the four groups of order $2^n$, list the subgroups of index $2$ and identify each up to isomorphism.

<details>
<summary>Solution</summary>

**Answer.** Each has exactly three: $\langle x \rangle \cong C_{2^{n-1}}$, $H_1 = \langle x^2, y \rangle$ and $H_2 = \langle x^2, xy \rangle$, with

| | $H_1 = \langle x^2, y \rangle$ | $H_2 = \langle x^2, xy \rangle$ |
|---|---|---|
| $D_{2^{n-1}}$ | $D_{2^{n-2}}$ | $D_{2^{n-2}}$ |
| $Q_{2^n}$ | $Q_{2^{n-1}}$ | $Q_{2^{n-1}}$ |
| $SD_{2^n}$ | $D_{2^{n-2}}$ | $Q_{2^{n-1}}$ |
| $M_{2^n}$ | $C_{2^{n-2}} \times C_2$ | $C_{2^{n-1}}$ |

*There are three.* Let $(r, s)$ be the data. A subgroup $H$ of index $2$ is normal with $G/H$ of order $2$ ([[grp.cosets.index-two-normal]]), so it contains every square, in particular $x^2$. The subgroup $B = \langle x^2 \rangle$ of the cyclic normal subgroup $\langle x \rangle$ is normal in $G$, of order $2^{n-2}$ and index $4$. In $G/B$ the images of $x$ and $y$ have order $2$ (as $y^2 = x^s$ with $s$ even in all four groups, and $x, y \notin B$), they are different (as $x^{-1} y \notin \langle x \rangle$), and they generate; a group of order $4$ with two different elements of order $2$ is $V_4$. Its three subgroups of order $2$ are generated by the images of $x$, $y$ and $xy$, and their preimages $\langle x \rangle$, $\langle x^2, y \rangle$, $\langle x^2, xy \rangle$ are the subgroups of index $2$ of $G$ ([[grp.homs.correspondence]]). Each has order $2^{n-1}$.

*$H_1$.* Put $u = x^2$, of order $2^{n-2}$. Then $y \notin \langle u \rangle$, $y u y^{-1} = u^r$ and $y^2 = x^s = u^{s/2}$, so $(u, y)$ is a pair of $H_1$ with data $(r \bmod 2^{n-2},\ s/2)$. Dihedral: $(-1, 0)$, so $H_1 \cong D_{2^{n-2}}$. Quaternion: $(-1, 2^{n-3})$, so $H_1 \cong Q_{2^{n-1}}$. Semidihedral: $-1 + 2^{n-2} \equiv -1 \pmod{2^{n-2}}$, data $(-1, 0)$, so $H_1 \cong D_{2^{n-2}}$. Modular: $1 + 2^{n-2} \equiv 1 \pmod{2^{n-2}}$, so $y$ commutes with $u$, and $H_1 = \langle u \rangle \times \langle y \rangle \cong C_{2^{n-2}} \times C_2$ ([[grp.products.internal-direct-product]]).

*$H_2$.* The element $xy$ is outside $\langle u \rangle$, conjugates $u$ to $u^r$, and $(xy)^2 = x^{1 + r + s}$ by part 5 of [[grp.pgroups.cyclic-index-p-normal-form]]. Dihedral: $1 + r + s = 0$, data $(-1, 0)$, $H_2 \cong D_{2^{n-2}}$. Quaternion: $1 + r + s = 2^{n-2}$, so $(xy)^2 = u^{2^{n-3}}$, data $(-1, 2^{n-3})$, $H_2 \cong Q_{2^{n-1}}$. Semidihedral: $1 + r + s = 2^{n-2}$ again, and $r \equiv -1 \pmod{2^{n-2}}$: data $(-1, 2^{n-3})$, $H_2 \cong Q_{2^{n-1}}$. Modular: $xy$ has the order of $x$, namely $2^{n-1} = \lvert H_2 \rvert$ ([[grp.pgroups.two-groups-of-maximal-class-data]]), so $H_2 = \langle xy \rangle$ is cyclic.

(For $n = 4$ the groups $D_{2^{n-2}}$ and $Q_{2^{n-1}}$ are $D_4$ and $Q_8$.)

**Techniques.** [[tech.lift-from-a-quotient]]: the subgroups of index $2$ are found in the quotient $G/\langle x^2 \rangle \cong V_4$ and pulled back. [[tech.take-an-outside-element-and-find-its-relations]]: each $H_i$ is identified from the action and the square of an element outside its cyclic subgroup $\langle x^2 \rangle$.

**Where else.** [[grp.pgroups.eg-four-groups-of-order-16-with-element-of-order-8]]; [[grp.pgroups.maximal-subgroup-count]], which predicts three maximal subgroups for any $2$-group needing two generators; [[grp.pgroups.order-16-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.04 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 4.** Let $n \ge 4$. Prove that $G/G'$ has order $4$ when $G$ is the dihedral, generalised quaternion or semidihedral group of order $2^n$, and order $2^{n-1}$ when $G = M_{2^n}$. Identify $G/G'$ in each case, and deduce, without counting involutions, that $M_{2^n}$ is not isomorphic to any of the other three.

<details>
<summary>Solution</summary>

Let $(r, s)$ be the data and $N = 2^{n-1}$. As in part 6 of [[grp.pgroups.cyclic-index-p-normal-form]], $G' = \langle x^{r-1} \rangle$: the element $x^{r-1} = [y, x]$ is a commutator, the subgroup it generates is normal, and modulo it the generators $x$ and $y$ commute.

*Dihedral, quaternion, semidihedral.* Here $r - 1$ is $-2$ or $-2(1 - 2^{n-3})$, twice an odd number, so $\langle x^{r-1} \rangle = \langle x^2 \rangle$, of order $N/2 = 2^{n-2}$, and $\lvert G/G' \rvert = 2^n / 2^{n-2} = 4$. The quotient is abelian of order $4$. It is not cyclic: if $G/G'$ were cyclic then the $2$-group $G$ would be cyclic ([[grp.pgroups.cyclic-iff-one-maximal]]), and $G$ is not abelian. So $G/G' \cong V_4$.

*Modular.* Here $r - 1 = 2^{n-2}$, so $G' = \lbrace e, z \rbrace$ and $\lvert G/G' \rvert = 2^{n-1}$. In $G/G'$ the image $\bar{x}$ of $x$ has order $2^{n-2}$ (the powers of $x$ in $G'$ are those of $x^{2^{n-2}}$), the image $\bar{y}$ has order $2$ and is not in $\langle \bar{x} \rangle$ (else $y \in \langle x \rangle G' = \langle x \rangle$). So $G/G' = \langle \bar{x} \rangle \times \langle \bar{y} \rangle \cong C_{2^{n-2}} \times C_2$ ([[grp.products.internal-direct-product]]).

*Consequence.* An isomorphism $G \to H$ carries $G'$ onto $H'$ and so induces an isomorphism $G/G' \to H/H'$. Since $2^{n-1} \ge 8 > 4$, $M_{2^n}$ is not isomorphic to any of the other three. $\blacksquare$

**Techniques.** [[tech.abelianise]]: the groups are compared through $G/G'$. [[tech.distinguish-by-an-invariant]].

**Where else.** [[grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre]], which separates all four; [[grp.pgroups.non-abelian-order-p-cubed-shape]], where $G/G'$ has order $p^2$; [[grp.nilpotent.dihedral-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false? Give a proof or a witness.

- (a) Every subgroup of the modular group $M_{p^n}$ is normal.
- (b) Every subgroup of $Q_{2^n}$ ($n \ge 3$) is cyclic or generalised quaternion.
- (c) For $n \ge 4$, the four groups of order $2^n$ have four different numbers of elements of order $4$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True.

*(a)* The subgroup $\langle y \rangle$ is not normal. From $y x y^{-1} = x^r$ with $r = 1 + p^{n-2}$ we get $y x^{-1} y^{-1} = x^{-r}$, so

$$x y x^{-1} = x\,(y x^{-1} y^{-1})\,y = x^{1 - r}\, y = w^{-1} y, \qquad w = x^{p^{n-2}} \ne e .$$

If $w^{-1} y$ were in $\langle y \rangle$, then $w$ would be in $\langle y \rangle \cap \langle x \rangle = \lbrace e \rbrace$. (Every subgroup of $M_{p^n}$ that contains $w$ is normal, because $M' = \langle w \rangle$; the statement fails only for subgroups like $\langle y \rangle$ that avoid $w$.)

*(b)* Let $H \le Q = Q_{2^n}$ and $A = \langle x \rangle$. If $H \le A$ then $H$ is cyclic. Otherwise choose $g \in H \setminus A$, and put $B = H \cap A$, a cyclic group. Since $H \not\le A$ and $A$ has index $2$, $HA = Q$, and $[H : B] = [HA : A] = 2$ ([[grp.cosets.product-formula]]). Every element outside $A$ has square $z$ and inverts every element of $A$ ([[grp.pgroups.two-groups-of-maximal-class-data]], and $r = -1$). So $g^2 = z \in B$, and $B$ has even order $2^{k-1}$ with $k \ge 2$; let $u$ generate $B$. If $k = 2$, then $\lvert H \rvert = 4$ and $g$ has order $4$, so $H = \langle g \rangle$ is cyclic. If $k \ge 3$, then $H$ has order $2^k$, $u$ has order $2^{k-1}$, $g \notin \langle u \rangle$, $g u g^{-1} = u^{-1}$, and $g^2 = z$ is the only involution of $\langle u \rangle$, namely $u^{2^{k-2}}$. So $(u, g)$ is a pair of $H$ with data $(-1, 2^{k-2})$, and $H \cong Q_{2^k}$ by part 3 of [[grp.pgroups.cyclic-index-p-normal-form]].

*(c)* The cyclic group $\langle x \rangle$, of order $2^{n-1} \ge 8$, has two elements of order $4$. Outside it, by [[grp.pgroups.two-groups-of-maximal-class-data]]: none in the dihedral group; all $2^{n-1}$ in the quaternion group; the $2^{n-2}$ elements $x^c y$ with $c$ odd in the semidihedral group; and in the modular group the $x^c y$ with $x^c$ of order $4$, two elements. The totals are $2$, $2^{n-1} + 2$, $2^{n-2} + 2$ and $4$, and for $n \ge 4$ these satisfy $2 < 4 < 2^{n-2} + 2 < 2^{n-1} + 2$.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]] in (b). [[tech.count-elements-by-order]] in (c). Part (a) uses none from the registry: it computes one conjugate.

**Where else.** [[grp.cosets.dedekind-group]] for groups in which every subgroup is normal ($Q_8$ is one, $M_{p^n}$ is not); [[grp.pgroups.every-abelian-subgroup-cyclic]]; [[grp.pgroups.order-16-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.06 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 6.** Let $M = M_{p^n}$. Prove that $M$ has exactly $p + 1$ maximal subgroups, that exactly $p$ of them are cyclic, and that any two different maximal subgroups meet in $Z(M)$.

<details>
<summary>Solution</summary>

*All maximal subgroups contain $Z(M)$.* A maximal subgroup $H$ is normal of index $p$ ([[grp.pgroups.maximal-subgroups]]), so $g^p \in H$ for every $g \in M$. In particular $x^p \in H$, and $Z(M) = \langle x^p \rangle$ by [[grp.pgroups.modular-group-properties]]. So $Z(M) \le H$.

*There are $p + 1$.* The quotient $M/Z(M)$ has order $p^2$. It is not cyclic, since $M$ is not abelian ([[grp.cosets.quotient-by-centre-cyclic]]), so it is $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]), which has $p + 1$ subgroups of order $p$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]). The subgroups of index $p$ of $M$ all contain $Z(M)$, so they correspond to the subgroups of index $p$, that is of order $p$, of $M/Z(M)$ ([[grp.homs.correspondence]]). There are $p + 1$.

*Two of them meet in $Z(M)$.* If $H_1 \ne H_2$ are maximal, then $H_1 H_2$ is a subgroup (both are normal) strictly containing $H_1$, so it is $M$, and $\lvert H_1 \cap H_2 \rvert = p^{n-1} p^{n-1} / p^n = p^{n-2}$ ([[grp.cosets.product-formula]]). The intersection contains $Z(M)$, which has the same order. So $H_1 \cap H_2 = Z(M)$.

*Exactly $p$ are cyclic.* A maximal subgroup is cyclic exactly when it is generated by an element of order $p^{n-1}$. By part 4 of [[grp.pgroups.modular-group-properties]], $M$ has $p^n - p^{n-1}$ elements of order $p^{n-1}$. A cyclic group of order $p^{n-1}$ has $p^{n-1} - p^{n-2}$ generators, and two different cyclic subgroups share no generator. So the number of cyclic subgroups of order $p^{n-1}$ is

$$\frac{p^{n-1}(p - 1)}{p^{n-2}(p - 1)} = p .$$

The remaining maximal subgroup is $\langle x^p, y \rangle = Z(M) \langle y \rangle$, which is abelian and contains the non-cyclic group $\langle w, y \rangle$, so it is not cyclic. $\blacksquare$

**Techniques.** [[tech.lift-from-a-quotient]]: the maximal subgroups are counted in $M/Z(M)$. [[tech.count-elements-by-order]]: the cyclic ones are counted through their generators.

**Where else.** [[grp.pgroups.maximal-subgroup-count]]; Exercise 3, where the three maximal subgroups of $M_{2^n}$ are named; [[grp.pgroups.subgroups-of-order-p-squared-group]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** A *complement* to a normal subgroup $A$ of $G$ is a subgroup $H$ with $H \cap A = \lbrace e \rbrace$ and $HA = G$. How many complements does $\langle x \rangle$ have in each of: $D_{2^{n-1}}$ and $Q_{2^n}$ for $n \ge 3$; $SD_{2^n}$ and $M_{2^n}$ for $n \ge 4$; $M_{p^n}$ for $p$ odd and $n \ge 3$?

<details>
<summary>Solution</summary>

**Answer.** $2^{n-1}$, $0$, $2^{n-2}$, $2$, and $p$.

Let $A = \langle x \rangle$, of index $p$. If $H$ is a complement then $\lvert H \rvert = \lvert G \rvert / \lvert A \rvert = p$ ([[grp.cosets.product-formula]]), so $H = \langle g \rangle$ with $g$ of order $p$ and $g \notin A$. Conversely, if $g \notin A$ has order $p$, then $\langle g \rangle \cap A$ is a proper subgroup of a group of prime order, so it is trivial, and $\langle g \rangle A$ is a subgroup strictly larger than $A$, so it is $G$. So the complements are the subgroups generated by an element of order $p$ outside $A$; each has $p - 1$ generators, all outside $A$.

*$p = 2$.* Each complement has one generator, so the number of complements is the number of involutions outside $A$. By [[grp.pgroups.two-groups-of-maximal-class-data]] (and its last sentence for $n = 3$) this is $2^{n-1}$ for the dihedral group, $0$ for the quaternion group, $2^{n-2}$ for the semidihedral group and $2$ for $M_{2^n}$.

*$p$ odd.* By part 3 of [[grp.pgroups.modular-group-properties]] there are $p^2$ elements with $g^p = e$, of which $p$ (the powers of $w$) lie in $A$. So there are $p^2 - p$ elements of order $p$ outside $A$, and $(p^2 - p)/(p - 1) = p$ complements: the subgroups $\langle w^i y \rangle$ with $0 \le i < p$.

**Techniques.** [[tech.count-elements-by-order]]: complements are counted through elements of order $p$ outside $A$. [[tech.rule-out-a-complement-by-element-orders]] for $Q_{2^n}$.

**Where else.** [[grp.pgroups.false-cyclic-index-p-always-splits]]; [[grp.pgroups.false-q8-is-split]]; [[grp.products.complement]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims that for $n \ge 3$ a group $G$ of order $2^n$ with an element $x$ of order $2^{n-1}$ and an element $y \notin \langle x \rangle$ with $y x y^{-1} = x^{-1}$ is always dihedral. Exactly one step is wrong. Which, and why?

1. $y^2$ lies in $\langle x \rangle$, say $y^2 = x^s$. Since $y$ commutes with $y^2$ and inverts every element of $\langle x \rangle$, $x^s = x^{-s}$, so $s \equiv 0$ or $s \equiv 2^{n-2} \pmod{2^{n-1}}$.
2. If $s \equiv 0$, then $y^2 = e$ and $G$ is dihedral. Suppose $s \equiv 2^{n-2}$.
3. For every integer $c$, the element $x^c y$ lies outside $\langle x \rangle$ and conjugates $x$ to $x^{-1}$.
4. For every integer $c$, $(x^c y)^2 = x^c\,(y x^c y^{-1})\,y^2 = x^c \cdot x^c \cdot x^s = x^{2c + s}$.
5. Take $c = 2^{n-3}$. Then $2c + s = 2^{n-1} \equiv 0$, so $y' = x^c y$ satisfies $y'^2 = e$.
6. By steps 3 and 5, $x$ and $y'$ satisfy the dihedral relations, so $G$ is dihedral.

<details>
<summary>Solution</summary>

**Answer.** Step 4. Since $y$ inverts the elements of $\langle x \rangle$, $y x^c y^{-1} = x^{-c}$, not $x^c$. The correct computation is $(x^c y)^2 = x^c \cdot x^{-c} \cdot x^s = x^s$: every outside element has the same square as $y$, and no choice of $c$ changes it. Steps 1, 2 and 3 are correct, and steps 5 and 6 follow correctly from step 4 as written. The conclusion is false: $Q_{2^n}$ satisfies the hypotheses and has one involution, while $D_{2^{n-1}}$ has $2^{n-1} + 1$.

In terms of the power formula: replacing $y$ by $x^c y$ changes $s$ to $c\sigma + s$ with $\sigma = 1 + r$, and here $r = -1$ gives $\sigma = 0$. For $r = 1 + 2^{n-2}$ or $r = -1 + 2^{n-2}$ the sum $\sigma$ is not $0$, and a correction of this kind does succeed.

**Techniques.** [[tech.change-the-presentation]], misapplied: the step tries to replace the generator $y$ by $x^c y$ so as to simplify a relation, and the replacement has no effect on the relation.

**Where else.** [[grp.pgroups.pair-d8-and-q16]]; [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]], where $(a^i b)^2 = b^2$ separates $D_4$ from $Q_8$; case (iii) of [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]], where the same correction works.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $p$ be odd and let $G$ be a non-abelian group of order $p^n$ with an element $x$ of order $p^{n-1}$. The lines below, in the right order, prove that $G \cong M_{p^n}$. Two lines do not belong. Put the others in order.

- **A.** Writing $y_1^p = x^{s_1}$: since $y_1$ commutes with $y_1^p$, $s_1 p^{n-2} \equiv 0 \pmod{p^{n-1}}$, so $s_1 = pt$ for an integer $t$.
- **B.** Since $r \not\equiv 1$ and $r^p \equiv 1 \pmod{p^{n-1}}$, $r \equiv 1 + kp^{n-2}$ with $p \nmid k$.
- **C.** The element $y = x^{-t} y_1$ is outside $\langle x \rangle$, conjugates $x$ to $x^{1 + p^{n-2}}$ and has $y^p = e$; so $G \cong M_{p^n}$.
- **D.** The subgroup $\langle x \rangle$ has index $p$, so it is normal; choose $y_0 \notin \langle x \rangle$ and write $y_0 x y_0^{-1} = x^r$.
- **E.** Since $r^p \equiv 1$, $r \equiv 1$ or $r \equiv -1 \pmod{p^{n-1}}$.
- **F.** With $jk \equiv 1 \pmod p$, the element $y_1 = y_0^j$ is outside $\langle x \rangle$ and $y_1 x y_1^{-1} = x^{1 + p^{n-2}}$.
- **G.** Because $y_0^p \in \langle x \rangle$ commutes with $x$, $r^p \equiv 1 \pmod{p^{n-1}}$; because $G$ is not abelian, $r \not\equiv 1$.
- **H.** Replacing $y_1$ by a further power $y_1^i$ with $p \nmid i$ makes $y_1^p = e$ without changing the action on $x$.
- **I.** Since $1 + (1 + p^{n-2}) + \cdots + (1 + p^{n-2})^{p-1} \equiv p \pmod{p^{n-1}}$, $(x^c y_1)^p = x^{p(c + t)}$ for every integer $c$.

<details>
<summary>Solution</summary>

**Answer.** D, G, B, F, A, I, C. Lines E and H do not belong.

Line E is false for odd $p$ and $n \ge 3$: the solutions of $r^p \equiv 1$ are the $p$ residues $1 + kp^{n-2}$, and $-1$ is not among them, since $(-1)^p = -1$. (It is the list of solutions of $r^2 \equiv 1$ modulo $4$.) Line H is false: by part 5 of [[grp.pgroups.cyclic-index-p-normal-form]] the power $y_1^i$ acts by $x \mapsto x^{r_1^i}$, which is the action of $y_1$ only if $i \equiv 1 \pmod p$, and its $p$-th power is $x^{i s_1}$, which is $e$ only if $y_1^p$ already was.

The order is forced. D introduces $y_0$ and $r$. G derives the two facts about $r$ that B combines. F needs $k$ from B and introduces $y_1$. A needs $y_1$ and its action from F, and introduces $t$. I uses $t$. C uses the formula of I with $c = -t$.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]] (lines D, G, B) and [[tech.change-the-presentation]] (lines F and C, which replace the outside element twice: by a power to normalise the action, then by a multiple to normalise the $p$-th power).

**Where else.** [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]], which these lines are; [[grp.pgroups.non-abelian-order-p-cubed-odd.proof-extend-a-normal-subgroup-of-order-p-squared]], the case $n = 3$; [[grp.classification.order-2p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find each of the following, or show that none exists.

- (a) A non-abelian $2$-group with exactly $3$ involutions and an element of order $8$.
- (b) A $2$-group with exactly $5$ involutions and centre of order $2$.
- (c) A non-abelian group of order $16$ with an element of order $8$ and exactly $7$ involutions.

<details>
<summary>Solution</summary>

**Answer.** (a) $M_{16}$. (b) $D_4$, or $SD_{16}$. (c) None.

*(a)* $M_{16}$ is not abelian, $x$ has order $8$, and its involutions are $z = x^4$, $y$ and $zy$ ([[grp.pgroups.two-groups-of-maximal-class-data]] with $n = 4$). More generally every $M_{2^n}$ with $n \ge 4$ is an example. (The abelian group $C_8 \times C_2$ also has $3$ involutions, which is why "non-abelian" is part of the question.)

*(b)* $D_4$ has the involutions $x^2$ and the four reflections, and centre $\lbrace e, x^2 \rbrace$. $SD_{16}$ has $2^{n-2} + 1 = 5$ involutions and centre $\lbrace e, z \rbrace$. (For $n \ge 5$ the semidihedral group has $2^{n-2} + 1 \ge 9$ involutions.)

*(c)* A non-abelian group of order $16$ with an element of order $8$ has a cyclic subgroup of index $2$, so by [[grp.pgroups.cyclic-maximal-subgroup]] it is $D_8$, $Q_{16}$, $SD_{16}$ or $M_{16}$, with $9$, $1$, $5$ or $3$ involutions. None has $7$.

**Techniques.** [[tech.search-the-small-groups-first]] for (a) and (b). For (c), none from the registry: the solution quotes the classification and reads off the four counts.

**Where else.** [[grp.pgroups.order-16-invariants]]; [[grp.pgroups.counting-elements-of-order-p]], which explains why every count here is odd; [[grp.classification.eg-order-16-families]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.11 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 11.** Let $n \ge 4$ and let $G$ be the dihedral, the generalised quaternion or the semidihedral group of order $2^n$. Prove that $G/Z(G)$ is the dihedral group of order $2^{n-1}$. What is $G/Z(G)$ for $G = D_4$ and $G = Q_8$?

<details>
<summary>Solution</summary>

Let $N = 2^{n-1}$, let $(r, s)$ be the data of $(x, y)$, and $Z = Z(G) = \lbrace e, z \rbrace$ with $z = x^{N/2}$ ([[grp.pgroups.two-groups-of-maximal-class-data]]). Write $\bar{g}$ for the image of $g$ in $\bar{G} = G/Z$, a group of order $2^{n-1}$.

*$\bar{x}$ has order $N/2 = 2^{n-2}$.* $x^a \in Z$ exactly when $N/2$ divides $a$.

*$\bar{y}$ is not in $\langle \bar{x} \rangle$.* Otherwise $y \in \langle x \rangle Z = \langle x \rangle$.

*The relations.* $\bar{y} \bar{x} \bar{y}^{-1} = \bar{x}^r$, and in all three families $r \equiv -1 \pmod{2^{n-2}}$: for the semidihedral group $r = -1 + 2^{n-2}$. Since $\bar{x}$ has order $2^{n-2}$, $\bar{y} \bar{x} \bar{y}^{-1} = \bar{x}^{-1}$. And $\bar{y}^2$ is the image of $x^s$ with $s \in \lbrace 0, N/2 \rbrace$, so $\bar{y}^2 = \bar{e}$.

So $(\bar{x}, \bar{y})$ is a pair of the group $\bar{G}$ of order $2^{n-1}$ with data $(-1, 0)$, and by part 3 of [[grp.pgroups.cyclic-index-p-normal-form]] (applied with $n - 1 \ge 3$ in place of $n$) $\bar{G}$ is isomorphic to the dihedral group $D_{2^{n-2}}$ of order $2^{n-1}$.

*Order $8$.* For $D_4$ and $Q_8$ the same computation gives a group of order $4$ generated by $\bar{x}$ and $\bar{y}$, both of order $2$ and different: $G/Z(G) \cong V_4$. $\blacksquare$

So the three families cannot be told apart by their central quotients, although their numbers of involutions are different.

**Techniques.** [[tech.work-in-a-quotient]]: the difference between the three families ($y^2 = e$ or $z$, and the term $2^{n-2}$ in $r$) lies in $Z(G)$ or disappears modulo $2^{n-2}$, so it vanishes in $G/Z(G)$. [[tech.take-an-outside-element-and-find-its-relations]].

**Where else.** [[grp.pgroups.pair-d8-and-q16]], the case $n = 4$; [[grp.pgroups.false-central-quotient-centreless]]; [[grp.nilpotent.dihedral-nilpotent]], which computes the lower central series of the same groups.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $G$ be a finite $p$-group in which every subgroup other than $G$ itself is cyclic. Prove that $G$ is cyclic, or $G \cong C_p \times C_p$, or $G \cong Q_8$. Check that each of these has the property.

<details>
<summary>Solution</summary>

Let $\lvert G \rvert = p^n$.

*$n \le 2$.* A group of order $1$ or $p$ is cyclic, and a group of order $p^2$ is $C_{p^2}$ or $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]).

*$n \ge 3$, $G$ abelian.* Suppose $G$ is not cyclic. An abelian $p$-group with only one subgroup of order $p$ is cyclic ([[grp.abelian.unique-subgroup-of-order-p-cyclic]]), so $G$ has two different subgroups $P_1, P_2$ of order $p$. They meet in $\lbrace e \rbrace$, and $P_1 P_2 \cong C_p \times C_p$ is a subgroup of order $p^2 < p^n$ that is not cyclic, against the hypothesis. So $G$ is cyclic.

*$n \ge 3$, $G$ not abelian.* A maximal subgroup of $G$ has index $p$ ([[grp.pgroups.maximal-subgroups]]) and is cyclic by hypothesis. So [[grp.pgroups.cyclic-maximal-subgroup]] applies, and $G$ is $M_{p^n}$, or a dihedral, generalised quaternion or semidihedral $2$-group.

- $M_{p^n}$ contains $\langle w, y \rangle \cong C_p \times C_p$ ([[grp.pgroups.modular-group-properties]]), of order $p^2 < p^n$.
- The dihedral group of order $2^n$ ($n \ge 3$) and the semidihedral group ($n \ge 4$) contain the involutions $z$ and $y$, which commute because $z$ is central; $\langle z, y \rangle \cong V_4$ has order $4 < 2^n$.
- $Q_{2^n}$ with $n \ge 4$ contains $\langle x^2, y \rangle$, of index $2$; it is not abelian, because $y$ inverts $x^2$ and $x^2$ has order $2^{n-2} \ge 4$, so $x^{-2} \ne x^2$. A group that is not abelian is not cyclic.

In each of these cases $G$ has a proper subgroup that is not cyclic. The only group left is $Q_8$.

*The three kinds have the property.* Every subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]). The proper subgroups of $C_p \times C_p$ have order $1$ or $p$. The proper subgroups of $Q_8$ have order $1$, $2$ or $4$, and one of order $4$ that is not cyclic would contain three involutions, while $Q_8$ has one ([[grp.pgroups.false-all-proper-subgroups-cyclic]]). $\blacksquare$

**Techniques.** None from the registry. The solution passes to a maximal subgroup, which the hypothesis makes cyclic, quotes the classification, and inspects each group on its list.

**Where else.** [[grp.pgroups.unique-subgroup-of-order-p]], which finds the $p$-groups with one subgroup of order $p$ by the same reduction; [[grp.pgroups.every-abelian-subgroup-cyclic]]; [[grp.pgroups.order-16-with-element-of-order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** Identify, up to isomorphism, a Sylow $2$-subgroup of $GL_2(\mathbb{F}_3)$ and a Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$. You may start from the matrix $g = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix}$.

<details>
<summary>Solution</summary>

**Answer.** $SD_{16}$ and $Q_8$.

*Orders.* $\lvert GL_2(\mathbb{F}_3) \rvert = (9 - 1)(9 - 3) = 48 = 16 \cdot 3$ ([[grp.linear.order-of-gl]]), so its Sylow $2$-subgroups have order $16$. The determinant maps $GL_2(\mathbb{F}_3)$ onto $\lbrace 1, 2 \rbrace$, so $SL_2(\mathbb{F}_3)$ has order $24$ and its Sylow $2$-subgroups have order $8$.

*An element of order $8$.* Computing modulo $3$,

$$g^2 = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}, \qquad g^3 = g^2 g = \begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix}, \qquad g^4 = (g^2)^2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} = -I .$$

So $g^4 \ne I$ and $g^8 = I$: $g$ has order $8$.

*An outside involution.* Let $y = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$, so $y^2 = I$. Conjugating by this diagonal matrix multiplies the two off-diagonal entries by $2 = -1$:

$$y g y^{-1} = \begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix} = g^3 .$$

The only involution in $\langle g \rangle$ is $g^4 = -I \ne y$, so $y \notin \langle g \rangle$. Since $y$ normalises $\langle g \rangle$, $P = \langle g \rangle \langle y \rangle$ is a subgroup, of order $8 \cdot 2 = 16$. It is a Sylow $2$-subgroup of $GL_2(\mathbb{F}_3)$, and $(g, y)$ is a pair of $P$ with data $(3, 0) = (-1 + 2^{2},\ 0)$ modulo $8$. So $P \cong SD_{16}$. All Sylow $2$-subgroups are conjugate ([[grp.sylow.conjugacy]]), so each is isomorphic to $SD_{16}$.

*Inside $SL_2$.* $\det g = 1 - 2 = -1$ and $\det y = -1$, so $\det(g^a y^b) = (-1)^{a + b}$, and $P \cap SL_2(\mathbb{F}_3)$ consists of the eight elements $g^a y^b$ with $a + b$ even. It is the subgroup $\langle g^2, gy \rangle$ of index $2$ in $P$, and by Exercise 3 it is the quaternion one; directly, $u = g^2$ has order $4$, $v = gy \notin \langle u \rangle$, $v u v^{-1} = g\,(y g^2 y^{-1})\,g^{-1} = g^6 = u^{-1}$, and $v^2 = g^{1 + 3} y^2 = g^4 = u^2$. So $(u, v)$ has data $(-1, 2)$ modulo $4$: $P \cap SL_2(\mathbb{F}_3) \cong Q_8$. It has order $8$, so it is a Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$.

(The check script finds that $SL_2(\mathbb{F}_3)$ has only $8$ elements of $2$-power order, so this Sylow subgroup is the only one, and it is normal.)

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]: the Sylow subgroup is recognised from an element of order $8$, an element outside the subgroup it generates, and the two relations between them.

**Where else.** [[grp.zoo.gl2-f3]] and [[grp.zoo.sl2-f3]]; [[grp.sylow.sylow-of-gl]], where the Sylow $p$-subgroups in the defining characteristic are unitriangular, in contrast with these; Exercise 3.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $G$ be an abelian group of order $p^n$, $n \ge 1$, with a cyclic subgroup of index $p$. Prove that $G \cong C_{p^n}$ or $G \cong C_{p^{n-1}} \times C_p$.

<details>
<summary>Solution</summary>

Let $A = \langle x \rangle$ have order $N = p^{n-1}$. If $n = 1$ then $G$ has order $p$ and is $C_p$. Let $n \ge 2$ and choose $y \in G \setminus A$. The quotient $G/A$ has order $p$, so $y^p \in A$: $y^p = x^s$ for some integer $s$.

*If $p \nmid s$.* Then $x^s$ generates $A$ and has order $p^{n-1}$ ([[grp.foundations.order-of-power]]). Since $y \ne e$ lies in a $p$-group, the order of $y$ is $p$ times the order of $y^p$, that is $p^n$. So $G = \langle y \rangle \cong C_{p^n}$.

*If $p \mid s$.* Write $s = pt$ and put $y' = x^{-t} y$. Because $G$ is abelian, $y'^p = x^{-tp} y^p = x^{-s} x^s = e$. And $y' \notin A$, since $y \notin A$. So $y'$ has order $p$, $\langle y' \rangle \cap A = \lbrace e \rbrace$, and $A \langle y' \rangle$ has order $p^n$, so it is $G$. In an abelian group both subgroups are normal, so $G = A \times \langle y' \rangle \cong C_{p^{n-1}} \times C_p$ ([[grp.products.internal-direct-product]]). $\blacksquare$

In the language of the lesson, the data is $(1, s)$, $\sigma = p$, and replacing $y$ by $x^c y$ changes $s$ to $s + cp$: the residue of $s$ modulo $p$ cannot be changed, and it decides between the two groups. For $n \ge 2$ the two groups are different, since only the first has an element of order $p^n$.

**Techniques.** [[tech.change-the-presentation]]: the generator $y$ is replaced by $x^{-t} y$ so that the relation $y^p = x^s$ becomes $y'^p = e$. [[tech.recognise-a-product-from-inside]].

**Where else.** [[grp.pgroups.abelian-order-p-cubed.proof-split-off-an-element-of-largest-order]]; [[grp.abelian.finite-structure]], of which this is a special case; Step 2 of [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.15 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 15.** Let $n \ge 4$. Prove that the dihedral group of order $2^n$ is generated by two involutions, and that none of $Q_{2^n}$, $SD_{2^n}$, $M_{2^n}$ is generated by involutions at all.

<details>
<summary>Solution</summary>

*Dihedral.* $y$ and $xy$ are involutions, and $(xy)\,y = x$. So $\langle y, xy \rangle$ contains $x$ and $y$, and is the whole group.

*The others.* In each case all the involutions lie in one proper subgroup, so they generate at most that subgroup. By [[grp.pgroups.two-groups-of-maximal-class-data]]:

- in $Q_{2^n}$ the only involution is $z$, and it generates a group of order $2$;
- in $SD_{2^n}$ the involutions are $z$ and the $x^c y$ with $c$ even, and all of them lie in $\langle x^2, y \rangle$, of index $2$;
- in $M_{2^n}$ the involutions are $z$, $y$ and $zy$, and they lie in $\langle z, y \rangle$, of order $4$. $\blacksquare$

The same argument shows that $D_4$ is generated by two involutions and $Q_8$ is not.

**Techniques.** [[tech.reach-a-known-generating-set]] for the dihedral group: from $y$ and $xy$ one builds the known generators $x$ and $y$. For the others, none from the registry: the involutions are listed and seen to lie in a proper subgroup.

**Where else.** [[grp.zoo.dn]] and [[grp.zoo.infinite-dihedral]], where being generated by two involutions characterises the dihedral groups; [[grp.pgroups.burnside-basis]], by which two elements generate a $2$-group exactly when their images generate $G/\Phi(G)$; Exercise 21(b).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** For each of the four groups of order $32$:

- (a) count the subgroups of order $2$ and the subgroups of order $4$, separating the subgroups of order $4$ into cyclic ones and those isomorphic to $V_4$;
- (b) say what the counts have in common, and which general fact about $p$-groups they illustrate;
- (c) three of the four groups have the same number of subgroups of order $4$. Find a reason, and state and prove the general count for order $2^n$, $n \ge 4$.

<details>
<summary>Solution</summary>

**(a)** Here $n = 5$, $N = 16$ and $z = x^8$.

| | $D_{16}$ | $Q_{32}$ | $SD_{32}$ | $M_{32}$ |
|---|---|---|---|---|
| subgroups of order $2$ | $17$ | $1$ | $9$ | $3$ |
| cyclic subgroups of order $4$ | $1$ | $9$ | $5$ | $2$ |
| subgroups isomorphic to $V_4$ | $8$ | $0$ | $4$ | $1$ |
| subgroups of order $4$ | $9$ | $9$ | $9$ | $3$ |

*Order $2$.* A subgroup of order $2$ is an involution together with $e$, so the first row is the number of involutions, $2^{n-1} + 1$, $1$, $2^{n-2} + 1$, $3$ ([[grp.pgroups.two-groups-of-maximal-class-data]]).

*Cyclic of order $4$.* Each has two generators, so their number is half the number of elements of order $4$, which is $2$, $2^{n-1} + 2$, $2^{n-2} + 2$, $4$ (Exercise 5(c)): this gives $1$, $9$, $5$, $2$.

*Klein four-groups.* Let $V \le G$ be isomorphic to $V_4$. Since $\lvert V \langle x \rangle \rvert \le 2^n$, $V \cap \langle x \rangle$ has at least $4 \cdot 2^{n-1} / 2^n = 2$ elements ([[grp.cosets.product-formula]]), and at most $2$, because $\langle x \rangle$ has one involution. So $V = \lbrace e, z, g, zg \rbrace$ with $g$ an involution outside $\langle x \rangle$. Conversely, for an involution $g \notin \langle x \rangle$, the set $\lbrace e, z, g, zg \rbrace$ is a subgroup isomorphic to $V_4$, because $z$ is central in all four groups. Each such subgroup contains exactly two outside involutions, $g$ and $zg$. So the number of subgroups isomorphic to $V_4$ is half the number of involutions outside $\langle x \rangle$: half of $2^{n-1}$, $0$, $2^{n-2}$, $2$.

**(b)** Every count of all subgroups of a given order is odd: $17, 1, 9, 3$ and $9, 9, 9, 3$. This is the theorem that in a group of order $p^n$ the number of subgroups of each order is congruent to $1$ modulo $p$ ([[grp.pgroups.counting-subgroups]]). The separate counts of cyclic subgroups and of Klein four-groups need not be odd.

**(c)** *Claim.* For $n \ge 4$ the dihedral, quaternion and semidihedral groups of order $2^n$ each have $2^{n-2} + 1$ subgroups of order $4$, and $M_{2^n}$ has $3$.

*Proof for the first three.* In these groups every element $g$ outside $\langle x \rangle$ has $g^2 \in \lbrace e, z \rbrace$, and $z$ is central. So $\langle g, z \rangle = \lbrace e, z, g, zg \rbrace$ is a subgroup of order $4$ (cyclic if $g^2 = z$, a Klein four-group if $g^2 = e$), and it contains exactly two outside elements, $g$ and $zg$. So the $2^{n-1}$ outside elements are sorted into $2^{n-2}$ pairs $\lbrace g, zg \rbrace$, each spanning with $z$ one subgroup of order $4$, and different pairs give different subgroups. Conversely a subgroup $H$ of order $4$ not inside $\langle x \rangle$ meets $\langle x \rangle$ in a subgroup of order $2$ (by the count used in (a)), which is $\lbrace e, z \rbrace$; so $H = \lbrace e, z, g, zg \rbrace$ for an outside $g$. Inside $\langle x \rangle$ there is exactly one subgroup of order $4$. Total: $2^{n-2} + 1$. The three families differ in how the $2^{n-2}$ outside subgroups split into cyclic ones and Klein four-groups ($0 + 2^{n-2}$, $2^{n-2} + 0$, $2^{n-3} + 2^{n-3}$), but not in their number.

*Proof for $M_{2^n}$.* The arguments of (a) were made for general $n$: $M_{2^n}$ has $4$ elements of order $4$, so $4/2 = 2$ cyclic subgroups of order $4$, and $2$ involutions outside $\langle x \rangle$, so $2/2 = 1$ Klein four-group: three in all. Here some outside elements have order greater than $4$, so the pairing above does not apply. $\blacksquare$

A reader might go on to count the subgroups of order $8$, or to compare the subgroups of $M_{2^n}$ with those of $C_{2^{n-1}} \times C_2$, order by order.

**Techniques.** [[tech.tabulate-and-guess]]. [[tech.count-elements-by-order]]: cyclic subgroups are counted through their generators. [[tech.partition-and-compare-sizes]] in (c): the outside elements are split into pairs $\lbrace g, zg \rbrace$.

**Where else.** [[grp.pgroups.counting-subgroups]]; [[grp.pgroups.counting-elements-of-order-p]]; [[grp.pgroups.order-16-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.17 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 17.** Find the number of conjugacy classes of each of the four groups of order $2^n$ ($n \ge 4$) and of $M_{p^n}$ for odd $p$ ($n \ge 3$), with proof.

<details>
<summary>Solution</summary>

**Answer.** $2^{n-2} + 3$ for the dihedral, quaternion and semidihedral groups; $p^{n-1} + p^{n-2} - p^{n-3}$ for $M_{p^n}$, for every $p$ (so $5 \cdot 2^{n-3}$ for $M_{2^n}$).

*The modular group.* By [[grp.pgroups.modular-group-properties]] the centre of $M = M_{p^n}$ has order $p^{n-2}$ and index $p^2$. When $[G : Z(G)] = p^2$, every class outside the centre has exactly $p$ elements ([[grp.pgroups.central-quotient-of-order-p-squared]]). So the number of classes is

$$p^{n-2} + \frac{p^n - p^{n-2}}{p} = p^{n-2} + p^{n-1} - p^{n-3} .$$

This is the largest number of classes that a non-abelian group of order $p^n$ can have ([[grp.pgroups.class-number-congruence]]).

*The other three families.* Let $N = 2^{n-1}$ and let $(r, s)$ be the data. We find the classes directly.

Classes inside $A = \langle x \rangle$: an element $x^a y^b$ conjugates $x^m$ to $x^{m r^b}$, so the class of $x^m$ is $\lbrace x^m, x^{mr} \rbrace$. It has one element when $x^m$ is central, that is for $e$ and $z$, and two otherwise. So $A$ is the union of $2 + (2^{n-1} - 2)/2 = 2^{n-2} + 1$ classes.

Classes outside $A$: by the product rule, $x\,(x^c y)\,x^{-1} = x^{c + 1 - r}\, y$ and $y\,(x^c y)\,y^{-1} = x^{rc}\, y$. In all three families $1 - r$ is twice an odd number ($2$, or $2 - 2^{n-2} = 2(1 - 2^{n-3})$), so $x^{1-r}$ generates $\langle x^2 \rangle$, and conjugating by powers of $x$ carries $x^c y$ to every $x^{c'} y$ with $c' \equiv c \pmod 2$. Conjugation by $x$ and by $y$ does not change the parity of the exponent $c$ ($1 - r$ is even and $r$ is odd), and $x$, $y$ generate $G$; so the parity of $c$ is the same throughout a class. Hence there are exactly two classes outside $A$, each with $2^{n-2}$ elements.

Total: $2^{n-2} + 1 + 2 = 2^{n-2} + 3$. $\blacksquare$

For $n = 4$ this gives $7$, $7$, $7$ and $10$. The same count for $D_4$ and $Q_8$ gives $2 + 1 + 2 = 5$.

**Techniques.** [[tech.act-by-conjugation-on-elements]]: classes are found as orbits, by conjugating a general element by the two generators. For $M_{p^n}$, [[tech.class-equation]]: the number of classes is read off the centre and the common size of the other classes.

**Where else.** [[grp.pgroups.class-number-congruence]], whose bound $M_{p^n}$ attains; [[grp.pgroups.non-abelian-order-p-cubed-shape]], the count $p^2 + p - 1$ at order $p^3$; [[grp.actions.orbit-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.18 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 18.** Fill in the missing step of this proof that $5^{2^j} = 1 + 2^{j+2} u_j$ with $u_j$ odd, for every $j \ge 0$.

1. For $j = 0$: $5 = 1 + 2^2 \cdot 1$.
2. Suppose $5^{2^j} = 1 + 2^{j+2} u$ with $u$ odd.
3. ...
4. Since $u$ is odd and $2^{j+1} u^2$ is even, $u + 2^{j+1} u^2$ is odd. So the claim holds for $j + 1$.

Then deduce the order of $5$ modulo $64$.

<details>
<summary>Solution</summary>

**Answer.** Step 3: square both sides. $5^{2^{j+1}} = (1 + 2^{j+2} u)^2 = 1 + 2^{j+3} u + 2^{2j+4} u^2 = 1 + 2^{j+3}\,(u + 2^{j+1} u^2)$, since $2j + 4 = (j + 3) + (j + 1)$.

*The order modulo $64 = 2^6$.* With $j = 4$: $5^{16} = 1 + 2^6 u_4 \equiv 1 \pmod{64}$. With $j = 3$: $5^8 = 1 + 2^5 u_3$ with $u_3$ odd, so $5^8 \equiv 33 \not\equiv 1 \pmod{64}$. The order of $5$ divides $16$ and does not divide $8$, so it is $16 = 2^{6-2}$.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]]: $5 = 1 + 4$ is raised to a power by expanding, and the quadratic term is included to verify the parity of the new coefficient.

**Where else.** [[grp.pgroups.units-mod-prime-power.proof-binomial-expansion-of-1-plus-p]]; the definition of $C_{p^2} \rtimes C_p$ in [[grp.pgroups.order-p-cubed-models]], where $(1 + p)^p \equiv 1 \pmod{p^2}$; Exercise 19.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.19 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 19.** Let $p$ be an odd prime, $m \ge 2$, and $r$ an integer with $r^p \equiv 1 \pmod{p^m}$. Prove, without using that the group of units modulo $p^m$ is cyclic, that $r \equiv 1 \pmod{p^{m-1}}$. Where does your argument break down for $p = 2$?

<details>
<summary>Solution</summary>

By Fermat's theorem $r^p \equiv r \pmod p$ ([[grp.cosets.fermat-euler]]), so $r \equiv r^p \equiv 1 \pmod p$. If $r = 1$ there is nothing to prove. Otherwise write $r = 1 + p^j u$ with $j \ge 1$ and $p \nmid u$. By the binomial theorem

$$r^p = 1 + p^{j+1} u + \sum_{i=2}^{p-1} \binom{p}{i} p^{ij} u^i + p^{pj} u^p .$$

For $2 \le i \le p - 1$ the binomial coefficient is divisible by $p$, so the term is divisible by $p^{1 + 2j}$, and $1 + 2j \ge j + 2$ because $j \ge 1$. The last term is divisible by $p^{pj}$, and $pj \ge 3j \ge j + 2$ because $p \ge 3$ and $j \ge 1$. So

$$r^p \equiv 1 + p^{j+1} u \pmod{p^{j+2}} ,$$

and since $p \nmid u$, $r^p - 1$ is divisible by $p^{j+1}$ and not by $p^{j+2}$. As $p^m$ divides $r^p - 1$, $m \le j + 1$, that is $j \ge m - 1$, and $r = 1 + p^j u \equiv 1 \pmod{p^{m-1}}$. $\blacksquare$

*For $p = 2$.* The initial step still gives $r \equiv 1 \pmod 2$. The failure is in the binomial expansion: for $r = 1 + 2^j u$ the expansion is $r^2 = 1 + 2^{j+1} u + 2^{2j} u^2$, and when $j = 1$ the last term is not divisible by $2^{j+2} = 8$: it is as large as the middle term. For example $r = 3 = 1 + 2$ has $r^2 = 9 = 1 + 8$, divisible by $2^3$, not just by $2^2$. Indeed $r = -1$ satisfies $r^2 \equiv 1$ modulo every $2^m$ and is not $\equiv 1 \pmod{2^{m-1}}$ for $m \ge 3$. For $j \ge 2$ the argument does work for $p = 2$: if $r \equiv 1 \pmod 4$ and $r^2 \equiv 1 \pmod{2^m}$, then $r \equiv 1 \pmod{2^{m-1}}$.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** [[grp.pgroups.units-mod-prime-power.proof-solve-x-squared-equals-one]], the companion argument for $p = 2$; Proofs A and B of [[grp.pgroups.non-abelian-order-p-cubed-odd]], where the case $m = 2$ is done with Fermat's theorem alone; [[grp.extensions.coprime-automorphism-of-cyclic-p-group]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.20 form=compute marking=rule level=4 check=attacked,script -->
**Exercise 20.** Let $n \ge 4$. Find the order of the automorphism group of each of the four groups of order $2^n$.

<details>
<summary>Solution</summary>

**Answer.** $\lvert \operatorname{Aut}(D_{2^{n-1}}) \rvert = \lvert \operatorname{Aut}(Q_{2^n}) \rvert = 2^{2n-3}$, $\ \lvert \operatorname{Aut}(SD_{2^n}) \rvert = 2^{2n-4}$, $\ \lvert \operatorname{Aut}(M_{2^n}) \rvert = 2^n$. (For $n = 4$: $32$, $32$, $16$, $16$.)

*Automorphisms are pairs.* Let $G$ be one of the groups, with its pair $(x, y)$ of data $(r, s)$, and $N = 2^{n-1}$. An automorphism $\varphi$ carries $(x, y)$ to a pair $(\varphi(x), \varphi(y))$ with the same data, since orders, membership of $\langle x \rangle$ and the two relations are preserved; and $\varphi$ is determined by this pair, because $x$ and $y$ generate $G$. Conversely, if $(x', y')$ is any pair of $G$ with data $(r, s)$, then by part 3 of [[grp.pgroups.cyclic-index-p-normal-form]], with $G_1 = G_2 = G$, the map $x^a y^b \mapsto x'^a y'^b$ is an automorphism. So $\lvert \operatorname{Aut}(G) \rvert$ is the number of pairs $(x', y')$ of $G$ with data $(r, s)$: pairs with $x'$ of order $N$, $y' \notin \langle x' \rangle$, $y' x' y'^{-1} = x'^r$ and $y'^2 = x'^s$.

*Dihedral, quaternion, semidihedral.* Elements outside $\langle x \rangle$ have order at most $4 < N$, so $x'$ must be one of the $N/2$ generators of $\langle x \rangle$, and then $\langle x' \rangle = \langle x \rangle$. Every outside element $y' = x^c y$ conjugates each element of $\langle x \rangle$ to its $r$-th power, so $y' x' y'^{-1} = x'^r$ holds for all $N$ of them. It remains to count the outside elements with the right square, by [[grp.pgroups.two-groups-of-maximal-class-data]].

- Dihedral: $y'^2 = e$ for all $N$ outside elements. $\lvert \operatorname{Aut} \rvert = \frac{N}{2} \cdot N = 2^{2n-3}$.
- Quaternion: $x'^s = x'^{N/2} = z$, the only involution of $\langle x \rangle$, and $y'^2 = z$ for all $N$ outside elements. $\lvert \operatorname{Aut} \rvert = 2^{2n-3}$.
- Semidihedral: $y'^2 = e$ exactly when $c$ is even, $N/2$ elements. $\lvert \operatorname{Aut} \rvert = \frac{N}{2} \cdot \frac{N}{2} = 2^{2n-4}$.

*Modular.* By part 4 of [[grp.pgroups.modular-group-properties]], $M_{2^n}$ has $2^n - 2^{n-1} = 2^{n-1}$ elements of order $N$: the $x^a y^b$ with $a$ odd. Fix one, $x' = x^a y^b$. Its square lies in $\langle x \rangle$, so the involution $x'^{N/2} = (x'^2)^{N/4}$ of $\langle x' \rangle$ lies in $\langle x \rangle$ and is $z$. The element $y'$ must be an involution outside $\langle x' \rangle$; the involutions of $M_{2^n}$ are $z$, $y$, $zy$, so $y' \in \lbrace y, zy \rbrace$ (neither lies in $\langle x' \rangle$, whose only involution is $z$). The required relation is $y' x' y'^{-1} = x'^{1 + N/2} = x' z$. Since $z$ is central, $zy$ and $y$ act in the same way, and

$$y\, x' \,y^{-1} = (y x^a y^{-1})\, y^b = x^{a(1 + N/2)}\, y^b = z^a\, x^a y^b = z\, x',$$

because $a$ is odd. So both choices of $y'$ work for each of the $2^{n-1}$ choices of $x'$, and $\lvert \operatorname{Aut}(M_{2^n}) \rvert = 2^{n-1} \cdot 2 = 2^n$.

So in every case the automorphism group is a $2$-group. (For $Q_8$ this fails: $\lvert \operatorname{Aut}(Q_8) \rvert = 24$, because in $Q_8$ the outside elements have the same order as $x$ and $x'$ has six candidates.)

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] with [[tech.count-by-successive-choices]]: automorphisms are counted as the admissible images of the two generators, first $x'$, then $y'$.

**Where else.** [[grp.pgroups.aut-of-small-p-groups]], where $\operatorname{Aut}(D_4)$ and $\operatorname{Aut}(Q_8)$ are found by the same count; Exercise 13 of [[lesson.grp.pgroups.order-p-cubed]]; [[grp.products.holomorph]], which contains the dihedral case as a subgroup of the holomorph of $C_{2^{n-1}}$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.cyclic-maximal-subgroup.21 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 21.** True or false? Give a proof or a witness.

- (a) For $n \ge 3$, $Q_{2^n}$ is the semidirect product of two of its subgroups, each different from $\lbrace e \rbrace$.
- (b) For $n \ge 4$, the dihedral group of order $2^n$ has a quotient isomorphic to $Q_8$.
- (c) For $n \ge 4$, $Q_{2^n}$ has a quotient isomorphic to $D_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

*(a)* If $Q_{2^n} = H \rtimes K$ then $H \cap K = \lbrace e \rbrace$. But a subgroup other than $\lbrace e \rbrace$ of a $2$-group has even order, so it contains an involution ([[grp.actions.cauchy]]), and the only involution of $Q_{2^n}$ is $z$. So $z \in H \cap K$ whenever $H$ and $K$ are both non-trivial.

*(b)* The dihedral group $G$ is generated by the involutions $y$ and $xy$ (Exercise 15). If $\pi \colon G \to Q_8$ were a surjective homomorphism, $Q_8$ would be generated by $\pi(y)$ and $\pi(xy)$, each of which has square the identity and so is the identity or the one involution of $Q_8$. These lie in a subgroup of order $2$, so they do not generate $Q_8$.

*(c)* By Exercise 11, $Q_{2^n}/Z(Q_{2^n})$ is dihedral of order $2^{n-1}$, and the quotient of a dihedral group of order $2^k \ge 16$ by its centre is dihedral of order $2^{k-1}$. Starting from $Q_{2^n}$ and dividing by the centre $n - 3$ times, we reach the dihedral group of order $8$. A composite of surjective homomorphisms is a surjective homomorphism, so $D_4$ is a quotient of $Q_{2^n}$ ([[grp.homs.first-isomorphism]]). For $n = 4$ one step is enough: $Q_{16}/Z(Q_{16}) \cong D_4$.

**Techniques.** (a): [[tech.rule-out-a-complement-by-element-orders]]. (b): none from the registry; the image of a generating set generates the image, and the images are too small. (c): [[tech.work-in-a-quotient]], repeated.

**Where else.** [[grp.pgroups.false-q8-is-split]]; [[grp.pgroups.false-cyclic-index-p-always-splits]]; [[grp.nilpotent.dihedral-nilpotent]].

</details>

## Techniques in this lesson

**[[tech.take-an-outside-element-and-find-its-relations]]: with $\langle x \rangle$ normal of small index, pick $y$ outside it and pin down its action and its power.** This is the frame of the whole lesson: part 1 of the normal-form theorem, Proofs A and B of the classification, and Exercises 3, 5(b), 9, 11 and 13. Where else: [[grp.pgroups.non-abelian-order-p-cubed-odd.proof-extend-a-normal-subgroup-of-order-p-squared]]; [[grp.classification.order-2p]]; [[grp.sylow.order-pq]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: what is known about $\operatorname{Aut}(H)$ limits how the rest of the group can act on $H$.** Used in Proof A of the classification: the action of $y_0$ on $\langle x \rangle$ is an element of order $p$ of the group of units modulo $p^{n-1}$, and the theorem on units lists those. Where else: [[grp.homs.n-over-c]]; [[grp.pgroups.normal-of-order-p-central]]; [[grp.pgroups.unique-subgroup-of-order-p]].

**[[tech.change-the-presentation]]: replace a generator by another one so that a relation becomes simpler.** Used twice in Proof A ($y_0 \mapsto y_0^j$ to normalise the action, then $y_1 \mapsto x^{-t} y_1$ to normalise the $p$-th power), once in Proof B, and in Exercises 9 and 14; Exercise 8 is a failed attempt at it. Where else: [[grp.pgroups.non-abelian-order-p-cubed-odd.proof-kernel-of-the-p-th-power-map]]; [[grp.sylow.order-pq]]; [[grp.zoo.dn]].

**[[tech.rewrite-to-a-normal-form]]: push every element into the shape $x^a y^b$ and compute there.** Used in parts 2, 3 and 5 of the normal-form theorem, in the proof of the data of the four families and in Exercise 2. Where else: [[grp.pgroups.heisenberg-recognition]]; [[grp.pgroups.c-p-squared-by-c-p-recognition]]; [[grp.free.heisenberg-presentation]].

**[[tech.build-a-semidirect-product]]: get a group with a wanted action from a homomorphism into an automorphism group.** Used in part 4 of the normal-form theorem, followed by a quotient by a central subgroup to force $y^p = x^s$, and in the definitions of $M_{p^n}$ and $SD_{2^n}$. Where else: [[grp.pgroups.order-p-cubed-models]]; [[grp.products.semidirect-product]]; [[grp.classification.order-2p]].

**[[tech.expand-one-plus-nilpotent-binomially]]: expand $(1 + pt)^k$ and discard the terms divisible by a high power of $p$.** Used in Proof A of the theorem on units, in the definition of $M_{p^n}$, in Step 1 of Proof A of the classification, in Proof B of the properties of the modular group, and in Exercises 18 and 19. Where else: [[grp.pgroups.order-p-cubed-models]]; [[grp.linear.false-unitriangular-has-exponent-p]]; [[grp.pgroups.pair-unitriangular-over-f3-and-f2]].

**[[tech.compute-with-central-commutators]]: when commutators are central, $(uv)^m = u^m v^m [v, u]^{m(m-1)/2}$.** Used in Proof A of the properties of the modular group and, through the $p$-th power map, in Proof B of the classification. Where else: [[grp.pgroups.class-two-identities]]; [[grp.pgroups.p-th-power-map-class-two]]; [[grp.pgroups.extraspecial-classification]].

**[[tech.separate-existence-completeness-distinctness]]: a classification is three claims.** Existence is part 4 of the normal-form theorem, completeness is Proof A (or B), distinctness is the count of involutions. Where else: [[grp.pgroups.order-p-cubed]]; [[grp.pgroups.order-p-squared-classification]]; [[grp.classification.order-8]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves.** Used in the proof of distinctness (involutions, order of the centre) and in Exercise 4 (the order of $G/G'$); the false statement on order statistics shows an invariant that does not separate. Where else: [[grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity]]; [[grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p]].

**[[tech.count-elements-by-order]]: sort the elements by order.** Used in the pair, in the data of the four families, in part 4 of the theorem on the modular group and in Exercises 5(c), 6, 7 and 16. Where else: [[grp.pgroups.order-p-cubed-invariants]]; [[grp.pgroups.order-16-invariants]].

**[[tech.lift-from-a-quotient]] and [[tech.work-in-a-quotient]].** The maximal subgroups are found in $G/\langle x^2 \rangle$ or $M/Z(M)$ and pulled back (the example of order $16$, Exercises 3 and 6); the difference between the dihedral, quaternion and semidihedral groups disappears in $G/Z(G)$ (the pair, Exercises 11 and 21(c)). Where else: [[grp.pgroups.maximal-subgroup-count]]; [[grp.pgroups.subgroups-of-every-order]]; [[grp.homs.correspondence]].

**[[tech.abelianise]].** Used in Exercise 4. Where else: [[grp.pgroups.cyclic-iff-one-maximal]]; [[grp.solvable.derived-subgroup]].

**[[tech.rule-out-a-complement-by-element-orders]].** Used in [[grp.pgroups.false-cyclic-index-p-always-splits]] and Exercises 7 and 21(a): the only involution of $Q_{2^n}$ lies in every non-trivial subgroup. Where else: [[grp.pgroups.false-q8-is-split]]; [[grp.products.complement]].

**[[tech.recognise-a-product-from-inside]].** Used in part 3 of the theorem on the modular group and in Exercise 14. Where else: [[grp.products.internal-direct-product]]; [[grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p]].

**[[tech.realise-inside-a-concrete-group]].** The generalised quaternion groups are realised by complex matrices (the pair and the definition). Where else: [[grp.zoo.q8]]; [[grp.zoo.gl2-f3]].

**[[tech.reach-a-known-generating-set]].** Used in Exercise 15. Where else: [[grp.zoo.dn]]; [[grp.pgroups.burnside-basis]].

**[[tech.act-by-conjugation-on-elements]] and [[tech.class-equation]].** Used in Exercise 17. Where else: [[grp.pgroups.class-number-congruence]]; [[grp.pgroups.centre-nontrivial.proof-class-equation]].

**[[tech.pin-down-a-map-by-generator-images]] and [[tech.count-by-successive-choices]].** Used in Exercise 20. Where else: [[grp.pgroups.aut-of-small-p-groups]]; [[grp.homs.aut-of-cyclic]].

**[[tech.tabulate-and-guess]] and [[tech.partition-and-compare-sizes]].** Used in Exercise 16. Where else: [[grp.pgroups.order-16-invariants]]; [[grp.pgroups.counting-subgroups]].

**[[tech.search-the-small-groups-first]].** Used in Exercise 10. Where else: [[grp.pgroups.false-q8-is-split]]; [[grp.pgroups.false-all-proper-subgroups-cyclic]] is one more statement whose smallest witness is $Q_8$.

Exercises 1, 12 and parts of 5, 10, 15 and 21 use none of these techniques; each says so in its solution.

## Connections

- **What the lesson uses.** The classification rests on three things. First, that a subgroup of index $p$ of a $p$-group is normal ([[grp.pgroups.maximal-subgroups]]). Secondly, that the automorphisms of a cyclic group are the maps $x \mapsto x^r$ with $r$ a unit ([[grp.homs.aut-of-cyclic]]); in the language of [[grp.homs.n-over-c]], $G/C_G(A)$ embeds in $\operatorname{Aut}(A)$, and for a non-abelian $G$ with $A$ cyclic of index $p$ this is the statement that an outside element gives an element of order $p$ of the group of units. Thirdly, the arithmetic of [[grp.pgroups.units-mod-prime-power]], which uses that the units of a finite field form a cyclic group ([[grp.abelian.finite-subgroup-of-field-cyclic]]). Proof B for odd $p$ also uses the lesson on class two ([[grp.pgroups.class-two-identities]], [[grp.pgroups.p-th-power-map-class-two]]).
- **What it generalises.** At $n = 3$ the theorem gives the non-abelian groups of order $p^3$ that have an element of order $p^2$: $C_{p^2} \rtimes C_p$ for odd $p$ ([[grp.pgroups.non-abelian-order-p-cubed-odd]]) and $D_4$, $Q_8$ for $p = 2$ ([[grp.classification.nonabelian-order-8]], where every non-abelian group of order $8$ has an element of order $4$). Proof A is Proof B of the odd case of order $p^3$ carried to every $n$, and Proof B here is Proof A there.
- **What uses it.** The $p$-groups with exactly one subgroup of order $p$ are found by reducing to this theorem ([[grp.pgroups.unique-subgroup-of-order-p]]); so are the groups of order $16$ with an element of order $8$ ([[grp.pgroups.order-16-with-element-of-order-8]], [[grp.pgroups.order-16-list]]). The dihedral, quaternion and semidihedral groups are $2$-groups of maximal class; their lower central series are computed in [[grp.nilpotent.dihedral-nilpotent]]. Extensions with a cyclic quotient in general are the subject of [[grp.extensions.h2-of-cyclic]]; the pair $(r, s)$ with its two congruences is the case at hand, and the freedom to replace $y$ by $x^c y$ is the equivalence studied there.
- **What it is easily confused with.** A cyclic subgroup of index $2$ does not make a group dihedral or quaternion ([[grp.pgroups.false-dihedral-or-quaternion-only]]), and outside $2$-groups the list of possible actions is longer still ([[grp.pgroups.false-index-two-cyclic-outside-2-groups]], [[grp.classification.false-index-two-cyclic-means-dihedral]]). The four families are four groups only from order $16$ on ([[grp.pgroups.false-four-families-at-order-8]]). The modular group has the same numbers of elements of each order as an abelian group ([[grp.pgroups.false-modular-distinguished-by-order-statistics]]), as happens already at order $p^3$ ([[grp.pgroups.false-order-statistics-determine-p-cubed]]). The unit group modulo $2^m$ is not cyclic ([[grp.pgroups.false-units-mod-2-power-cyclic]]), which is the arithmetic reason for all the differences between $p = 2$ and odd $p$ in this lesson, together with $\sigma = 0$ for $r = -1$.
- Outside group theory, part 1 of the theorem on units is the first step in describing the units of the $p$-adic integers. No other connection outside group theory was looked for.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the group construction, the classification, the power formulas, and the exercise solutions. [SageMath checks](../../audit/cas/sage/pgroups-11.py) enumerate the finite families independently, check nilpotency and automorphism orders, and recompute the unit congruences and the matrix example.

**Script.** `checks/cyclic_maximal_subgroup.py` is plain Python and runs in about fifteen seconds. It builds every group of the lesson from the product rule of the normal-form theorem, $(a, b) = x^a y^b$, and compares this model with independent ones through explicit isomorphisms: the dihedral groups as permutations of the vertices of a polygon, the generalised quaternion groups as $2 \times 2$ matrices over $\mathbb{F}_{97}$ (which contains roots of unity of order $2^{n-1}$ for $n \le 6$; the complex matrices of the text are not used), and the Sylow $2$-subgroups of $GL_2(\mathbb{F}_3)$ and $SL_2(\mathbb{F}_3)$ as matrices. A line of its output starting `ok` names a unit whose concrete claims were asserted; a line starting `instances` names a general statement that was only tested on the cases listed.

Units marked `script`, and what is asserted:

- the pair: both sets of relations, the squares of all outside elements, the element orders, the centres and the central quotients of $D_8$ and $Q_{16}$;
- the theorem on units: the two congruences of part 1 for $p = 3, 5, 7$ with $j \le 4$ and for $5^{2^j}$ with $j \le 6$; cyclicity, the order of $1 + p$ and the list of elements of order $p$ for $p = 3, 5, 7$ and $m \le 5$; the decomposition $\langle -1 \rangle \times \langle 5 \rangle$ and the three involutions for $3 \le m \le 9$. The general statement is not asserted;
- the two definitions: orders, the relations, and for $Q_{2^n}$ and $D_{2^{n-1}}$ the isomorphism between the model and the matrices or permutations, for $n \le 6$ and $(p, n) = (3,3), (3,4), (3,5), (5,3)$;
- the classification: that each listed group is non-abelian of the right order with $x$ of the right order, and that the involution counts differ, for $(p, n) = (2, 3), \dots, (2, 6), (3, 3), (3, 4), (5, 3)$. As instances only: every admissible $(r, s)$ with $r \ne 1$ at orders $8, 16, 32, 27, 81, 125$ gives a group that matches exactly one row; and the steps of Proof A were followed for each outside element of each listed group at those orders. For other orders the theorem rests on the proofs;
- the data of the four families for $n = 4, 5, 6$ (and $D_4$, $Q_8$), and the properties of the modular group for $(p, n) = (3,3), (3,4), (3,5), (5,3), (2,4), (2,5), (2,6)$;
- the three examples and the seven false statements: the element orders, counts, centres, derived subgroups, class numbers and named subgroups stated in them;
- Exercises 1 to 8, 10 to 13 and 15 to 21: the stated answers, in the cases named in the script's output (for general $n$, the values $n = 4, 5, 6$ or $n = 4, 5$; for Exercise 20 the count of automorphisms was made for $n = 4$ in two independent ways and for $n = 5$ as the number of pairs with the same data).

Units without a `script` mark: all nine proofs (the script prints a line for Proof B of the theorem on units, whose four square roots of $1$ it asserts for $3 \le m \le 9$, and `instances` lines for four other proofs, but a proof is an argument and none is marked `script`); the normal-form theorem (tested as instances: the product rule is associative for all admissible data at orders $8$ to $125$, the power formula, the formulas for the centre and the derived subgroup, the change of data under $y \mapsto x^c y$ and $y \mapsto y^j$, and the construction of part 4 at orders $8$, $16$, $27$); Exercise 9 (an ordering of lines, with nothing to compute) and Exercise 14 (tested as instances at orders $8$ to $125$).

**What a checker should look at first.** The lesson is marked hard in the plan. The places where an error would do most damage are: part 4 of the normal-form theorem (the central quotient of the semidirect product); the inequalities on exponents in part 1 of the theorem on units and in Exercise 19; cases (ii) and (iii) of Proof A at $p = 2$, with the sums $\sigma = 2(1 + 2^{n-3})$ and $\sigma = 2^{n-2}$; the use of $n \ge 4$ for the modular group at $p = 2$; and the counts of Exercises 16(c), 17 and 20, which are proved for all $n$ but scripted only for small $n$.
