---
id: lesson.grp.pgroups.order-p-cubed
title: The groups of order p³
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.non-abelian-order-p-cubed-shape
    reason: Proof A places the commutator of two non-commuting elements in the centre; the proof of the invariants and Exercise 10 use that Phi(G) = Z(G) has order p, so that there are p + 1 maximal subgroups; step 1 of Exercise 8 uses that Z(G) has order 2 and G/Z(G) is V_4 at p = 2; the example of order 27 and Exercise 17 use that there are p^2 + p - 1 conjugacy classes.
  - id: grp.pgroups.p-th-power-map-class-two
    reason: The theorem on the elements of order dividing p, and Proof A through it, use that x -> x^p is a homomorphism into the centre of a non-abelian group of order p^3 when p is odd.
  - id: grp.pgroups.centraliser-sandwich
    reason: The proof of the invariants, the theorem on the elements of order dividing p and Proof A (for the order p^2 of G/Z(G)) use that a non-abelian group of order p^3 has centre of order p; Exercise 2 counts the conjugacy classes from the p central elements and the classes of size p.
  - id: grp.pgroups.order-p-squared
    reason: The recognition theorem for H_p uses that a subgroup of order at most p^2 is abelian, so that two non-commuting elements generate a group of order p^3; Proof A uses it for G/Z(G), Proof B for the maximal subgroups, and Exercises 4(b) and 16(b) for the subgroups of order p^2.
  - id: grp.pgroups.order-p-squared-classification
    reason: Proof B identifies a non-cyclic maximal subgroup with C_p x C_p; the theorem on the elements of order dividing p and the proof of the invariants identify a group of order p^2 and exponent p in the same way.
  - id: grp.pgroups.subgroups-of-order-p-squared-group
    reason: Exercise 11 uses that C_p x C_p has p + 1 subgroups of order p.
  - id: grp.pgroups.omega-and-p-th-powers
    reason: The proof of the invariants and Exercises 11 and 13 use that the elements of order dividing p in C_(p^2) x C_p form a subgroup of order p^2.
  - id: grp.pgroups.maximal-subgroups
    reason: Proofs A and B, the proof of the invariants and Exercise 14 use that a subgroup of index p is maximal and normal; Proof B also uses that every proper subgroup lies in a maximal one.
  - id: grp.pgroups.maximal-subgroup-count
    reason: The proof of the invariants counts the subgroups of order p^2 of a non-abelian group of order p^3 as (p^2 - 1)/(p - 1) maximal subgroups.
  - id: grp.pgroups.elementary-abelian
    reason: Proof B treats C_p x C_p as a plane over F_p and an automorphism of it as an invertible linear map.
  - id: grp.pgroups.elementary-abelian-classification
    reason: The first proof of the abelian case identifies an abelian group of order p^3 and exponent p with C_p^3.
  - id: grp.pgroups.elementary-abelian-subgroup-count
    reason: The proof of the invariants and Exercise 2 count the subgroups of C_p^3 by Gaussian binomials.
  - id: grp.pgroups.elementary-abelian-automorphisms
    reason: Exercise 13 identifies Aut(C_p^3) with GL_3(F_p).
  - id: grp.pgroups.burnside-basis
    reason: Exercise 17 counts generating pairs of the Heisenberg group through its Frattini quotient.
  - id: grp.abelian.finite-structure
    reason: The second proof of the abelian case reads the three abelian groups off the partitions of 3.
  - id: grp.products.internal-direct-product
    reason: The first proof of the abelian case recognises C_(p^2) x C_p from two subgroups meeting trivially.
  - id: grp.products.semidirect-product
    reason: The definition of C_(p^2) x| C_p is an external semidirect product.
  - id: grp.products.internal-semidirect-product
    reason: The false statements about splitting and Exercises 4 and 14 recognise a group as a semidirect product of a normal subgroup and a subgroup meeting it trivially.
  - id: grp.homs.aut-of-cyclic
    reason: The definition of C_(p^2) x| C_p, Proofs A and B and Exercises 6 and 13 use that the automorphisms of C_(p^2) are the maps x -> x^r with r prime to p.
  - id: grp.homs.first-isomorphism
    reason: The theorem on the elements of order dividing p computes the order of a kernel from the order of the image.
  - id: grp.cosets.fermat-euler
    reason: Proofs A and B and Exercise 6 use r^p = r modulo p to get r = 1 modulo p from r^p = 1 modulo p^2.
  - id: grp.solvable.commutator
    reason: Commutators are [x, y] = x y x^-1 y^-1 throughout; both recognition theorems are stated with one.
  - id: grp.pgroups.subgroups-of-every-order
    reason: Exercise 4(b) takes a subgroup of order p^2 in a group of order p^3.
  - id: grp.products.semidirect-isomorphism-criterion
    reason: The false statement on the p - 1 semidirect products explains its failure by the criterion for two semidirect products of the same factors to be isomorphic.
  - id: grp.cosets.lagrange
    reason: Every proof limits the orders of subgroups and elements to powers of p dividing p^3.
  - id: grp.cosets.index-two-normal
    reason: The proof at p = 2 and Exercise 15(a) use that a subgroup of index 2 is normal.
  - id: grp.foundations.exponent-two-abelian
    reason: The proof at p = 2 uses that a group of exponent 2 is abelian, to find an element of order 4.
  - id: grp.foundations.order-of-power
    reason: The proof of the invariants and Proof A count elements of given order in a cyclic group, and Proofs A and B use that conjugation preserves the order of an element.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The proof of the invariants and Exercise 4 use that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.zoo.heisenberg-p
    reason: The Heisenberg group of upper unitriangular 3 x 3 matrices over F_p is one of the five groups.
  - id: grp.zoo.d4
    reason: The proof at p = 2 identifies one of the two non-abelian groups of order 8 with D_4 through r and s.
  - id: grp.zoo.q8
    reason: The proof at p = 2 identifies the other with Q_8 through the matrices A and B.
  - id: grp.actions.orbit-counting
    reason: Exercise 17 counts commuting pairs as the order of the group times the number of classes.
  - id: grp.linear.order-of-gl
    reason: Exercises 7 and 13 use the order of GL_3(F_p).
  - id: grp.sylow.sylow-of-gl
    reason: Exercise 7 uses that the unitriangular matrices form a Sylow p-subgroup of GL_3(F_p).
  - id: grp.sylow.conjugacy
    reason: Exercise 7 uses that all Sylow p-subgroups are conjugate, hence isomorphic.
techniques: [tech.separate-existence-completeness-distinctness, tech.split-cases-by-largest-element-order, tech.split-off-an-element-of-maximal-order, tech.compute-with-central-commutators, tech.rewrite-to-a-normal-form, tech.take-an-outside-element-and-find-its-relations, tech.change-the-presentation, tech.expand-one-plus-nilpotent-binomially, tech.do-linear-algebra-over-fp, tech.distinguish-by-an-invariant, tech.count-elements-by-order, tech.recognise-a-product-from-inside, tech.rule-out-a-complement-by-element-orders, tech.pin-down-a-map-by-generator-images, tech.count-by-successive-choices, tech.realise-inside-a-concrete-group, tech.search-the-small-groups-first, tech.ask-what-the-proof-used, tech.tabulate-and-guess]
connections:
  - from: grp.pgroups.order-p-cubed
    rel: uses
    to: grp.pgroups.non-abelian-order-p-cubed-shape
    reason: Proof A of the odd case takes from it that the commutator of two non-commuting elements is central; the invariants take Phi(G) = Z(G) of order p.
  - from: grp.pgroups.omega-of-order-p-cubed
    rel: uses
    to: grp.pgroups.p-th-power-map-class-two
    reason: The elements of order dividing p form the kernel of the p-th power map, which is a homomorphism only because p is odd.
  - from: grp.pgroups.abelian-order-p-cubed
    rel: specialises
    to: grp.abelian.finite-structure
    reason: The three abelian groups of order p^3 are the three partitions 3, 2 + 1, 1 + 1 + 1 of the exponent, and the proof by hand is the splitting step of the structure theorem done once.
  - from: grp.classification.order-8
    rel: specialises
    to: grp.pgroups.order-p-cubed
    reason: The five groups of order 8 are the case p = 2 of the theorem.
  - from: grp.pgroups.extraspecial-classification
    rel: generalises
    to: grp.pgroups.non-abelian-order-p-cubed-odd
    reason: A non-abelian group of order p^3 is extraspecial (Z = G' = Phi of order p), and the two extraspecial groups of order p^(1+2n) for odd p, told apart by exponent, are at n = 1 the two groups of this theorem.
  - from: grp.pgroups.non-abelian-order-p-cubed-odd.proof-extend-a-normal-subgroup-of-order-p-squared
    rel: same-idea-as
    to: grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup
    reason: Both take a cyclic subgroup of index p, write the action of an outside element on it as x -> x^r, cut r down by r^p = 1, and then adjust the outside element to make its p-th power small.
  - from: grp.pgroups.false-order-statistics-determine-p-cubed
    rel: contrasts-with
    to: grp.pgroups.order-p-squared-classification
    reason: At order p^2 the number of elements of order p decides the group; at order p^3 it no longer does.
  - from: grp.nilpotent.eg-order-p-cubed
    rel: uses
    to: grp.pgroups.order-p-cubed
    reason: The example reads the nilpotency class of each group of order p^3 off this list.
checks:
  scripts: [checks/order_p_cubed.py]
  attack: {date: 2026-12-05, objections: 11, open: 0, note: "one round: round 1 read the whole lesson"}
---

# The groups of order p³

Throughout, $p$ is a prime and groups are written multiplicatively with identity $e$. Commutators are $[x, y] = x y x^{-1} y^{-1}$ ([[grp.solvable.commutator]]), so that $xy = [x, y]\, yx$ and $[y, x] = [x, y]^{-1}$. $Z(G)$ is the centre, $G'$ the derived subgroup, $\Phi(G)$ the Frattini subgroup. The *exponent* of a finite group is the least common multiple of the orders of its elements; an isomorphism carries elements to elements of the same order, so the exponent, the number of elements of each order, the number of subgroups of each order and commutativity are all preserved by isomorphisms.

Elements of the Heisenberg group are written as in the earlier lessons of this cluster: $(a, b, c)$ is the $3 \times 3$ upper triangular matrix with ones on the diagonal, $a$ in place $(1,2)$, $b$ in place $(2,3)$ and $c$ in place $(1,3)$.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-unitriangular-over-f3-and-f2 check=attacked,script -->
**One recipe, two primes.**

*Case 1: the unitriangular matrices over $\mathbb{F}_3$.* Let $U$ be the group of $3 \times 3$ upper triangular matrices over $\mathbb{F}_3$ with ones on the diagonal. Its elements are the $(a, b, c)$ with $a, b, c \in \mathbb{F}_3$, so it has $27$ elements, and multiplying matrices gives

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b') .$$

It is not abelian: $(1, 0, 0)(0, 1, 0) = (1, 1, 1)$ but $(0, 1, 0)(1, 0, 0) = (1, 1, 0)$. Write an element as $g = I + N$, where $N$ is the matrix with $a$, $b$, $c$ above the diagonal and zeros elsewhere. Then $N^2$ has the single entry $ab$ in place $(1,3)$, and $N^3 = 0$. The matrices $I$ and $N$ commute, so the binomial theorem applies:

$$g^3 = I + 3N + 3N^2 + N^3 = I ,$$

because $3 = 0$ in $\mathbb{F}_3$. So all $26$ elements other than $I$ have order $3$.

*Case 2: the same matrices over $\mathbb{F}_2$.* Now there are $8$ elements and the same multiplication rule, read modulo $2$. Squaring gives

$$g^2 = I + 2N + N^2 = I + N^2 ,$$

which is $I$ unless $ab = 1$, that is $a = b = 1$. So the two elements $(1, 1, 0)$ and $(1, 1, 1)$ have order $4$: for instance $(1, 1, 0)^2 = (0, 0, 1)$. The other five elements different from the identity $(0, 0, 0)$ have order $2$. In all: one element of order $1$, five of order $2$, two of order $4$.

Put $u = (1, 1, 0)$ and $v = (1, 0, 0)$. Then $u$ has order $4$, with powers $(0,0,0), (1,1,0), (0,0,1), (1,1,1)$, and $v$ has order $2$ and is not among them. Since $v^{-1} = v$, $vu = (0, 1, 1)$ and $(0, 1, 1) v = (1, 1, 1) = u^3 = u^{-1}$, we get $v u v^{-1} = u^{-1}$. These are the rules of the quarter turn $r$ and a reflection $s$ in $D_4$ ([[grp.zoo.d4]]), with $u$ in the place of $r$ and $v$ in the place of $s$: this group of order $8$ is $D_4$.

**Prompt.** Both groups come from the same recipe and both are non-abelian of order $p^3$. In both, which elements are central? Which step of the computation of $g^p$ depends on $p$, and how? For $p = 3$, the group has no element of order $9$; for $p = 2$, it has elements of order $4$. Is there, for $p = 2$, a non-abelian group of order $8$ with no element of order $4$?

<details>
<summary>What the two cases share</summary>

In both, $(a, b, c)$ commutes with every element exactly when $a = b = 0$ (compare the two products $(a,b,c)(a',b',c')$ and $(a',b',c')(a,b,c)$: they differ only in the last entry, by $ab' - a'b$). So the centre is $\lbrace (0, 0, c) \rbrace$, of order $p$, in both.

The power $g^p = (I + N)^p$ is $I + pN + \binom{p}{2} N^2$, since $N^3 = 0$. The term $pN$ vanishes for every $p$. The term $\binom{p}{2} N^2$ vanishes exactly when $p$ divides $\binom{p}{2} = p(p-1)/2$, that is, when $(p-1)/2$ is a whole number: when $p$ is odd. So for every odd $p$ the recipe gives a non-abelian group of order $p^3$ and exponent $p$, and for $p = 2$ it gives $D_4$, of exponent $4$.

No non-abelian group of order $8$ has exponent $2$: a group in which every element squares to $e$ is abelian ([[grp.foundations.exponent-two-abelian]]). This is the first sign that the prime $2$ behaves differently in this lesson. For every prime there turn out to be exactly five groups of order $p^3$, three abelian and two not. For odd $p$ the two non-abelian groups are told apart by their exponent, $p$ or $p^2$. For $p = 2$ the slot "exponent $p$" is empty, both non-abelian groups have exponent $4$, and they are told apart by their number of elements of order $2$: they are $D_4$, which we have just met, and $Q_8$.

</details>

## Statements

<!-- unit: kind=definition id=grp.pgroups.order-p-cubed-models check=attacked,script -->
**Definition (five groups of order $p^3$).** Let $p$ be a prime.

1. *The abelian ones:* $C_{p^3}$, $C_{p^2} \times C_p$ and $C_p^3 = C_p \times C_p \times C_p$.
2. *The Heisenberg group* $H_p$ ([[grp.zoo.heisenberg-p]]): the $3 \times 3$ upper triangular matrices over $\mathbb{F}_p$ with ones on the diagonal, with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')$. Put $X = (1, 0, 0)$, $Y = (0, 1, 0)$, $Z = (0, 0, 1)$. Then
   $$X^a Y^b Z^c = (a, b, ab + c) \quad (a, b, c \in \mathbb{Z}), \qquad [X, Y] = Z ,$$
   $Z$ commutes with every element, and $X$, $Y$, $Z$ have order $p$. Indeed $X^a = (a, 0, 0)$ and $Z^c = (0, 0, c)$ by induction, $(a, 0, 0)(0, b, 0) = (a, b, ab)$ and $(a, b, ab)(0, 0, c) = (a, b, ab + c)$. For the commutator, $XY = (1, 1, 1)$, $XYX^{-1} = (1,1,1)(-1,0,0) = (0, 1, 1)$, and $(0,1,1)Y^{-1} = (0,1,1)(0,-1,0) = (0, 0, 1)$. Finally $(0,0,c)(a',b',c') = (a', b', c + c') = (a',b',c')(0,0,c)$.
3. *The group $C_{p^2} \rtimes C_p$.* Put $r = 1 + p$. By the binomial theorem $(1 + p)^p = 1 + p \cdot p + \binom{p}{2} p^2 + \cdots$, and every term after the first is divisible by $p^2$; so $r^p \equiv 1 \pmod{p^2}$, while $r \not\equiv 1$. So multiplication by $r$ is an automorphism of $\mathbb{Z}/p^2$ of order exactly $p$ ([[grp.homs.aut-of-cyclic]]), and $b \mapsto (\text{multiplication by } r^b)$ is a homomorphism from $\mathbb{Z}/p$ to $\operatorname{Aut}(\mathbb{Z}/p^2)$. The external semidirect product ([[grp.products.semidirect-product]]) for this homomorphism has elements the pairs $(a, b)$ with $a \in \mathbb{Z}/p^2$ and $b \in \mathbb{Z}/p$, and product
   $$(a, b)(c, d) = (a + r^b c,\ b + d) ,$$
   where $r^b$ is well defined modulo $p^2$ because $r^p \equiv 1$. Put $x = (1, 0)$ and $y = (0, 1)$. Then $x$ has order $p^2$, $y$ has order $p$, $x^a y^b = (a, b)$, and $y x y^{-1} = (r, 1)(0, -1) = (r, 0) = x^{1+p}$. The group is not abelian, since $x^{1+p} \ne x$. For odd $p$ this group is the modular group $M_{p^3}$ of [[grp.pgroups.modular-group]], with $n = 3$; for $p = 2$ the same recipe gives $D_4$ ([[grp.pgroups.eg-recipes-coincide-at-p-equals-2]]).
4. *The two non-abelian groups of order $8$.* $D_4$ ([[grp.zoo.d4]]) and $Q_8$ ([[grp.zoo.q8]]). Each contains an element $a$ of order $4$ and an element $b \notin \langle a \rangle$ with $b a b^{-1} = a^{-1}$; in $D_4$ take $a = r$, $b = s$, and then $b^2 = e$; in $Q_8$ take $a = A$, $b = B$, and then $b^2 = a^2 = -I$.

Every exponent of $x$, $y$, $X$, $Y$, $Z$ may be read modulo the order of that element.

<!-- unit: kind=theorem id=grp.pgroups.order-p-cubed check=attacked,script -->
**Theorem (the groups of order $p^3$).** Let $p$ be a prime. Every group of order $p^3$ is isomorphic to exactly one of five groups:

- if $p$ is odd: $C_{p^3}$, $C_{p^2} \times C_p$, $C_p^3$, $H_p$ and $C_{p^2} \rtimes C_p$;
- if $p = 2$: $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$ and $Q_8$.

The first three are abelian and the last two are not. For odd $p$, $H_p$ has exponent $p$ and $C_{p^2} \rtimes C_p$ has exponent $p^2$. For $p = 2$, $D_4$ and $Q_8$ both have exponent $4$; $D_4$ has five elements of order $2$ and $Q_8$ has one.

<!-- unit: kind=theorem id=grp.pgroups.abelian-order-p-cubed check=attacked -->
**Theorem (the abelian groups of order $p^3$).** An abelian group of order $p^3$ is isomorphic to exactly one of $C_{p^3}$, $C_{p^2} \times C_p$ and $C_p^3$. Their exponents are $p^3$, $p^2$ and $p$.

<!-- unit: kind=theorem id=grp.pgroups.heisenberg-recognition check=attacked -->
**Theorem (recognising the Heisenberg group).** Let $G$ be a group of order $p^3$, and let $x, y \in G$ be such that $z = [x, y]$ is not $e$, commutes with $x$ and with $y$, and

$$x^p = y^p = z^p = e .$$

Then every element of $G$ can be written as $x^a y^b z^c$ with $0 \le a, b, c < p$ in exactly one way, products are given by

$$(x^a y^b z^c)(x^{a'} y^{b'} z^{c'}) = x^{a + a'}\, y^{b + b'}\, z^{c + c' - a'b} \qquad (\text{exponents read modulo } p),$$

and there is an isomorphism $G \to H_p$ with $x \mapsto X$ and $y \mapsto Y$. This holds for every prime $p$, $2$ included.

<!-- unit: kind=theorem id=grp.pgroups.c-p-squared-by-c-p-recognition check=attacked -->
**Theorem (recognising $C_{p^2} \rtimes C_p$).** Let $G$ be a group of order $p^3$ containing an element $x$ of order $p^2$ and an element $y$ of order $p$ with

$$y x y^{-1} = x^{1 + p} .$$

Then $y \notin \langle x \rangle$, every element of $G$ can be written as $x^a y^b$ with $0 \le a < p^2$ and $0 \le b < p$ in exactly one way, and there is an isomorphism $G \to C_{p^2} \rtimes C_p$ with $x \mapsto (1, 0)$ and $y \mapsto (0, 1)$. This holds for every prime $p$, $2$ included.

<!-- unit: kind=theorem id=grp.pgroups.omega-of-order-p-cubed check=attacked -->
**Theorem (the elements of order dividing $p$).** Let $p$ be odd and let $G$ be a non-abelian group of order $p^3$. The set

$$K = \lbrace g \in G : g^p = e \rbrace$$

is a normal subgroup of $G$ containing $Z(G)$: it is the kernel of the homomorphism $g \mapsto g^p$ from $G$ to $Z(G)$. Either $\lvert K \rvert = p^3$, and $G$ has exponent $p$; or $\lvert K \rvert = p^2$, $K \cong C_p \times C_p$, and $G$ has exponent $p^2$.

That $K$ is a normal subgroup of order $p^2$ or $p^3$ is already part 3 of [[grp.pgroups.p-th-power-map-class-two]]; what this theorem adds is that the two orders correspond to the two exponents, and the structure of $K$ in the second case.

Both hypotheses are needed. For $p = 2$ the six elements of $D_4$ with $g^2 = e$ do not form a subgroup ([[grp.pgroups.false-elements-of-order-p-form-subgroup]]). For odd $p$ and order $p^4$ the conclusion fails as well ([[grp.pgroups.false-omega-subgroup-beyond-order-p-cubed]]).

<!-- unit: kind=theorem id=grp.pgroups.non-abelian-order-p-cubed-odd check=attacked -->
**Theorem (the non-abelian groups of order $p^3$, $p$ odd).** Let $p$ be odd and let $G$ be a non-abelian group of order $p^3$. If $G$ has exponent $p$ then $G \cong H_p$; otherwise $G$ has exponent $p^2$ and $G \cong C_{p^2} \rtimes C_p$, the semidirect product in which a generator $y$ of $C_p$ acts on a generator $x$ of $C_{p^2}$ by $x \mapsto x^{1 + p}$. The two cases exclude each other, so $G$ is isomorphic to exactly one of $H_p$ and $C_{p^2} \rtimes C_p$.

<!-- unit: kind=theorem id=grp.pgroups.order-p-cubed-invariants check=attacked,script -->
**Theorem (invariants of the groups of order $p^3$).** For odd $p$:

| group | exponent | order of the centre | elements of order $p$ | elements of order $p^2$ | subgroups of order $p$ | subgroups of order $p^2$ |
|---|---|---|---|---|---|---|
| $C_{p^3}$ | $p^3$ | $p^3$ | $p - 1$ | $p^2 - p$ | $1$ | $1$ |
| $C_{p^2} \times C_p$ | $p^2$ | $p^3$ | $p^2 - 1$ | $p^3 - p^2$ | $p + 1$ | $p + 1$ |
| $C_p^3$ | $p$ | $p^3$ | $p^3 - 1$ | $0$ | $p^2 + p + 1$ | $p^2 + p + 1$ |
| $H_p$ | $p$ | $p$ | $p^3 - 1$ | $0$ | $p^2 + p + 1$ | $p + 1$ |
| $C_{p^2} \rtimes C_p$ | $p^2$ | $p$ | $p^2 - 1$ | $p^3 - p^2$ | $p + 1$ | $p + 1$ |

In $C_{p^3}$ the remaining $p^3 - p^2$ elements have order $p^3$. For $p = 2$:

| group | elements of order $2$ | of order $4$ | of order $8$ | subgroups of order $2$ | subgroups of order $4$ |
|---|---|---|---|---|---|
| $C_8$ | $1$ | $2$ | $4$ | $1$ | $1$ |
| $C_4 \times C_2$ | $3$ | $4$ | $0$ | $3$ | $3$ |
| $C_2^3$ | $7$ | $0$ | $0$ | $7$ | $7$ |
| $D_4$ | $5$ | $2$ | $0$ | $5$ | $3$ |
| $Q_8$ | $1$ | $6$ | $0$ | $1$ | $3$ |

## Proofs

<!-- unit: kind=proof id=grp.pgroups.abelian-order-p-cubed.proof-split-off-an-element-of-largest-order of=grp.pgroups.abelian-order-p-cubed check=attacked -->
**Proof of the abelian case, by hand: split off an element of largest order.**

*Idea.* Sort by the exponent. In the middle case, an element $a$ of order $p^2$ and any element outside $\langle a \rangle$, corrected by a power of $a$, give a complement of order $p$.

Let $A$ be abelian of order $p^3$. By Lagrange's theorem ([[grp.cosets.lagrange]]) every element has order $1$, $p$, $p^2$ or $p^3$, so the exponent is $p$, $p^2$ or $p^3$.

*Exponent $p^3$.* Some element has order $p^3$ and generates $A$, so $A \cong C_{p^3}$.

*Exponent $p$.* $A$ is elementary abelian of order $p^3$, so $A \cong C_p^3$ ([[grp.pgroups.elementary-abelian-classification]]).

*Exponent $p^2$.* Choose $a$ of order $p^2$ and put $N = \langle a \rangle$, of index $p$. Choose $b \notin N$. The quotient $A/N$ has order $p$, so $b^p \in N$. Also $(b^p)^p = b^{p^2} = e$ because the exponent is $p^2$, so $b^p$ lies in the unique subgroup of order $p$ of $N$, which is $\langle a^p \rangle$ ([[grp.foundations.subgroups-of-cyclic]]): $b^p = a^{pj}$ for some $j$. Put $c = b a^{-j}$. Since $A$ is abelian, $c^p = b^p a^{-pj} = e$. And $c \notin N$, because $b = c a^j$ and $b \notin N$. So $c$ has order $p$, and $\langle c \rangle \cap N$ is a subgroup of $\langle c \rangle$ other than $\langle c \rangle$, hence $\lbrace e \rbrace$. The product $N \langle c \rangle$ is a subgroup (in an abelian group every product of subgroups is one) with $p^2 \cdot p / 1 = p^3$ elements, so it is $A$. Both subgroups are normal, so $A$ is the internal direct product of $N \cong C_{p^2}$ and $\langle c \rangle \cong C_p$ ([[grp.products.internal-direct-product]]).

*Exactly one.* $C_{p^3}$, $C_{p^2} \times C_p$ and $C_p^3$ have exponents $p^3$, $p^2$ and $p$: in $C_{p^2} \times C_p$ the element $(1, 0)$ has order $p^2$ and every element $(u, v)$ satisfies $p^2 (u, v) = (0, 0)$. Isomorphic groups have the same exponent. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.pgroups.elementary-abelian-classification]], [[grp.foundations.subgroups-of-cyclic]], [[grp.products.internal-direct-product]].
*Packaging.* A case split on the exponent; direct in each case.

<!-- unit: kind=proof id=grp.pgroups.abelian-order-p-cubed.proof-partitions-of-three of=grp.pgroups.abelian-order-p-cubed check=attacked -->
**Second proof of the abelian case: quote the structure theorem.**

*Idea.* A finite abelian $p$-group is a product of cyclic groups whose orders are determined; for order $p^3$ the exponents form a partition of $3$.

By the structure theorem ([[grp.abelian.finite-structure]]), an abelian group of order $p^3$ is isomorphic to $C_{p^{a_1}} \times \cdots \times C_{p^{a_k}}$ with $a_1 \ge \cdots \ge a_k \ge 1$, and the list $(a_1, \ldots, a_k)$ is determined by the group. Since the order is $p^{a_1 + \cdots + a_k} = p^3$, the list is a partition of $3$: $(3)$, $(2, 1)$ or $(1, 1, 1)$. These give $C_{p^3}$, $C_{p^2} \times C_p$ and $C_p^3$, and the uniqueness part of the theorem says that the three are pairwise non-isomorphic. $\blacksquare$

*Uses.* [[grp.abelian.finite-structure]].
*Packaging.* Direct.

**Comparing the two proofs.** They are one idea. The proof by hand is the inductive step of the structure theorem, carried out once: an element of largest order has a complement. What it shows that the quotation hides is the one point where work is needed, the correction $c = b a^{-j}$, which makes the $p$-th power of the outside element vanish; Proof B of the non-abelian case below makes the same correction in a group that is not abelian, and there it works only for odd $p$. The quotation is shorter and is what one uses for larger orders.

<!-- unit: kind=proof id=grp.pgroups.heisenberg-recognition.proof-normal-form of=grp.pgroups.heisenberg-recognition check=attacked -->
**Proof of the recognition theorem for $H_p$: a normal form.**

*Idea.* Because $z$ is central, moving a power of $y$ past a power of $x$ costs only a power of $z$. So every product can be rewritten as $x^a y^b z^c$; counting shows that these $p^3$ words are $p^3$ different elements; and the rule for multiplying them uses only the hypotheses, which $H_p$ satisfies too.

*$x$ and $y$ generate $G$.* The subgroup $\langle x, y \rangle$ is not abelian, since $xy = z\, yx \ne yx$. Groups of order $1$ and $p$ are cyclic and groups of order $p^2$ are abelian ([[grp.pgroups.order-p-squared]]), so by Lagrange's theorem $\langle x, y \rangle$ has order $p^3$ and equals $G$. Since $z$ commutes with both generators, it commutes with every element of $G$.

*Moving $y$ past $x$.* From $z = x y x^{-1} y^{-1}$ we get $xy = z\, yx$, so $yx = z^{-1} xy$. By induction on $a \ge 0$, $y x^a = z^{-a} x^a y$: the case $a = 0$ is $y = y$, and $y x^{a+1} = (y x^a) x = z^{-a} x^a (yx) = z^{-a} x^a z^{-1} x y = z^{-(a+1)} x^{a+1} y$, using that $z$ is central. Then by induction on $b \ge 0$,

$$y^b x^a = z^{-ab} x^a y^b ,$$

since $y^{b+1} x^a = y (z^{-ab} x^a y^b) = z^{-ab} (y x^a) y^b = z^{-ab} z^{-a} x^a y^{b+1}$.

*The normal form.* Let $S$ be the set of elements $x^a y^b z^c$ with $0 \le a, b, c < p$. For two of them,

$$(x^a y^b z^c)(x^{a'} y^{b'} z^{c'}) = x^a (y^b x^{a'}) y^{b'} z^{c + c'} = x^{a + a'} y^{b + b'} z^{c + c' - a'b} ,$$

and since $x^p = y^p = z^p = e$ each exponent may be reduced modulo $p$, so the product lies in $S$. A non-empty finite subset of a group that is closed under multiplication is a subgroup (for $g$ in it, $g^k = e$ for some $k \ge 1$, so $g^{-1} = g^{k-1}$ is in it). So $S$ is a subgroup containing $x$ and $y$, and $S = G$. There are $p^3$ triples $(a, b, c)$ and $p^3$ elements of $G$, and every element is reached, so each element is reached by exactly one triple.

*The isomorphism.* The elements $X$ and $Y$ of $H_p$ satisfy the same hypotheses: $[X, Y] = Z \ne e$ commutes with everything, and $X^p = Y^p = Z^p = e$ ([[grp.pgroups.order-p-cubed-models]]). So everything above holds in $H_p$ as well. Define $\varphi(x^a y^b z^c) = X^a Y^b Z^c$ for $0 \le a, b, c < p$. It is well defined and bijective because the normal form is unique on both sides, and it respects products because the product of two normal forms is given by the same formula, with the same reduction modulo $p$, in $G$ and in $H_p$. It sends $x$ to $X$ and $y$ to $Y$. $\blacksquare$

*Uses.* [[grp.pgroups.order-p-squared]], [[grp.cosets.lagrange]], [[grp.pgroups.order-p-cubed-models]].
*Packaging.* Direct: a normal form, then an explicit bijection; two inductions for the exchange rule.

<!-- unit: kind=proof id=grp.pgroups.c-p-squared-by-c-p-recognition.proof-normal-form of=grp.pgroups.c-p-squared-by-c-p-recognition check=attacked -->
**Proof of the recognition theorem for $C_{p^2} \rtimes C_p$: a normal form.**

*Idea.* As for $H_p$: conjugation by $y$ raises $x$ to the power $r = 1 + p$, so every product can be rewritten as $x^a y^b$, and the rule for multiplying these words is the rule of the model.

Put $r = 1 + p$. *$y \notin \langle x \rangle$:* every element of $\langle x \rangle$ commutes with $x$, but $y x y^{-1} = x^r \ne x$ because $x$ has order $p^2$ and $r - 1 = p$ is not divisible by $p^2$.

*Moving $y$ past $x$.* Conjugation by $y$ is a homomorphism, so $y x^a y^{-1} = (y x y^{-1})^a = x^{ar}$, that is $y x^a = x^{ar} y$; by induction on $b \ge 0$, $y^b x^a = x^{a r^b} y^b$.

*The normal form.* Let $S$ be the set of $x^a y^b$ with $0 \le a < p^2$, $0 \le b < p$. Then

$$(x^a y^b)(x^c y^d) = x^{a + c r^b} y^{b + d} ,$$

and since $x^{p^2} = y^p = e$ the exponents may be reduced modulo $p^2$ and $p$; so $S$ is closed under multiplication, hence a subgroup, as in the previous proof. It contains $\langle x \rangle$, of order $p^2$, and $y \notin \langle x \rangle$, so its order is a power of $p$ (Lagrange) larger than $p^2$: it is $p^3$, and $S = G$. Counting $p^2 \cdot p = p^3$ pairs against $p^3$ elements shows the pairs give different elements.

*The isomorphism.* In the model, $x_0 = (1, 0)$ and $y_0 = (0, 1)$ satisfy the same hypotheses ([[grp.pgroups.order-p-cubed-models]]), so the same normal form and the same product rule hold there. The map $x^a y^b \mapsto x_0^a y_0^b = (a, b)$ is a bijection that respects the product rule, hence an isomorphism. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.pgroups.order-p-cubed-models]].
*Packaging.* Direct: a normal form, then an explicit bijection.

<!-- unit: kind=proof id=grp.pgroups.omega-of-order-p-cubed.proof-kernel-of-a-homomorphism-into-the-centre of=grp.pgroups.omega-of-order-p-cubed check=attacked -->
**Proof of the theorem on the elements of order dividing $p$.**

*Idea.* For odd $p$ the $p$-th power map is a homomorphism into the centre, which has order $p$; a kernel is a normal subgroup, and its index is the order of the image.

Let $\pi(g) = g^p$. Since $p$ is odd and $G$ is non-abelian of order $p^3$, $\pi$ is a homomorphism from $G$ to $Z(G)$ ([[grp.pgroups.p-th-power-map-class-two]]). Its kernel is $K$, so $K$ is a normal subgroup. The centre has order $p$ ([[grp.pgroups.centraliser-sandwich]]), so every central element $z$ has $z^p = e$ and $Z(G) \le K$. The image of $\pi$ is a subgroup of $Z(G)$, of order $1$ or $p$, and $\lvert G \rvert = \lvert K \rvert \cdot \lvert \pi(G) \rvert$ ([[grp.homs.first-isomorphism]]), so $\lvert K \rvert$ is $p^3$ or $p^2$.

$G$ is not cyclic, since it is not abelian, so no element has order $p^3$ and the exponent is $p$ or $p^2$. If $\lvert K \rvert = p^3$, every element satisfies $g^p = e$ and the exponent is $p$. If $\lvert K \rvert = p^2$, some element lies outside $K$ and has order $p^2$, so the exponent is $p^2$; and $K$ is a group of order $p^2$ in which every element satisfies $g^p = e$, so $K \cong C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). $\blacksquare$

*Uses.* [[grp.pgroups.p-th-power-map-class-two]], [[grp.pgroups.centraliser-sandwich]], [[grp.homs.first-isomorphism]], [[grp.pgroups.order-p-squared-classification]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.non-abelian-order-p-cubed-odd.proof-kernel-of-the-p-th-power-map of=grp.pgroups.non-abelian-order-p-cubed-odd check=attacked -->
**Proof A of the odd case: the kernel of the $p$-th power map.**

*Idea.* The kernel $K$ of $g \mapsto g^p$ is a subgroup of order $p^3$ or $p^2$. If it is everything, two non-commuting elements and their commutator satisfy the hypotheses of the recognition theorem for $H_p$. If it has order $p^2$, it supplies an element of order $p$ outside a cyclic subgroup of order $p^2$, and replacing that element by a power makes it act by $x \mapsto x^{1+p}$.

By [[grp.pgroups.omega-of-order-p-cubed]], $K = \lbrace g : g^p = e \rbrace$ is a subgroup, and either $\lvert K \rvert = p^3$ and $G$ has exponent $p$, or $\lvert K \rvert = p^2$ and $G$ has exponent $p^2$.

*Exponent $p$.* Choose $x, y \in G$ with $xy \ne yx$, and put $z = [x, y] \ne e$. The quotient $G/Z(G)$ has order $p^2$ ([[grp.pgroups.centraliser-sandwich]]), so it is abelian ([[grp.pgroups.order-p-squared]]); hence $xZ \cdot yZ = yZ \cdot xZ$, that is $z \in Z(G)$ (this is part of [[grp.pgroups.non-abelian-order-p-cubed-shape]]). So $z$ commutes with $x$ and $y$, and $x^p = y^p = z^p = e$ because the exponent is $p$. By [[grp.pgroups.heisenberg-recognition]], $G \cong H_p$.

*Exponent $p^2$.* Choose $x$ of order $p^2$ and put $N = \langle x \rangle$. It has index $p$, so it is a maximal subgroup and normal ([[grp.pgroups.maximal-subgroups]]). The elements $g$ of the cyclic group $N$ with $g^p = e$ are the $p$ elements of $\langle x^p \rangle$ ([[grp.foundations.order-of-power]]), so $K \cap N$ has $p$ elements and $K \setminus N$ has $p^2 - p > 0$. Choose $y_0 \in K \setminus N$; it is not $e$, so it has order $p$.

Conjugation by $y_0$ maps $N$ to itself and preserves orders, so $y_0 x y_0^{-1}$ is a generator of $N$: $y_0 x y_0^{-1} = x^r$ with $r$ prime to $p$ ([[grp.homs.aut-of-cyclic]]). Applying this $p$ times, $x = y_0^p x y_0^{-p} = x^{r^p}$, so $r^p \equiv 1 \pmod{p^2}$. Fermat's theorem ([[grp.cosets.fermat-euler]]) gives $r^p \equiv r \pmod p$, so $r \equiv 1 \pmod p$: $r = 1 + kp$ with $0 \le k < p$. If $k = 0$ then $y_0$ commutes with $x$; then $N \langle y_0 \rangle$, a subgroup since $N$ is normal, strictly contains the maximal subgroup $N$, so it is $G$, and $G$ would be abelian. So $1 \le k \le p - 1$.

Choose $m$ with $1 \le m \le p - 1$ and $mk \equiv 1 \pmod p$, and put $y = y_0^m$. It has order $p$, since $p \nmid m$. By the binomial theorem $(1 + kp)^m \equiv 1 + mkp \pmod{p^2}$, so

$$y x y^{-1} = x^{(1 + kp)^m} = x^{1 + mkp} = x^{1 + p} .$$

By [[grp.pgroups.c-p-squared-by-c-p-recognition]], $G \cong C_{p^2} \rtimes C_p$.

*Exactly one.* $H_p$ has exponent $p$ and $C_{p^2} \rtimes C_p$ has exponent $p^2$, since $(1, 0)$ has order $p^2$; isomorphic groups have the same exponent. $\blacksquare$

*Uses.* [[grp.pgroups.omega-of-order-p-cubed]] (and through it [[grp.pgroups.p-th-power-map-class-two]], the one place where $p$ odd is used), [[grp.pgroups.centraliser-sandwich]], [[grp.pgroups.order-p-squared]], [[grp.pgroups.heisenberg-recognition]], [[grp.pgroups.maximal-subgroups]], [[grp.foundations.order-of-power]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.fermat-euler]], [[grp.pgroups.c-p-squared-by-c-p-recognition]].
*Packaging.* A case split on the exponent; direct in each case.

<!-- unit: kind=proof id=grp.pgroups.non-abelian-order-p-cubed-odd.proof-extend-a-normal-subgroup-of-order-p-squared of=grp.pgroups.non-abelian-order-p-cubed-odd check=attacked -->
**Proof B of the odd case: extend a normal subgroup of order $p^2$.**

*Idea.* Every maximal subgroup $N$ has order $p^2$, is abelian and is normal. Sort by whether some $N$ is cyclic. If one is, an outside element acts on it by $x \mapsto x^{1+kp}$; adjust it, first by a power and then by a factor from $N$, until it has order $p$ and acts by $x \mapsto x^{1+p}$. If none is, every element has order $p$, and the action of an outside element on $N \cong \mathbb{F}_p^2$ is a shear.

The maximal subgroups of $G$ have index $p$, so order $p^2$, and are normal ([[grp.pgroups.maximal-subgroups]]); being of order $p^2$ they are abelian ([[grp.pgroups.order-p-squared]]).

*Case 1: some maximal subgroup $N = \langle x \rangle$ is cyclic.* Choose $b \notin N$. As in Proof A, $b x b^{-1} = x^r$ with $r$ prime to $p$. Since $G/N$ has order $p$, $b^p \in N$, and $N$ is abelian, so conjugation by $b^p$ fixes $x$: $x = b^p x b^{-p} = x^{r^p}$, and $r^p \equiv 1 \pmod{p^2}$. As in Proof A, $r = 1 + kp$ with $1 \le k \le p - 1$ (if $k = 0$, $G = N\langle b \rangle$ would be abelian), and $b_1 = b^m$, with $mk \equiv 1 \pmod p$, satisfies $b_1 x b_1^{-1} = x^{1+p}$. Also $b_1 \notin N$, because $b_1 N = (bN)^m$ and $bN$ has order $p$ in $G/N$, which does not divide $m$.

Now $b_1$ need not have order $p$; we correct it. Put $r = 1 + p$ from here on. The element $b_1^p$ lies in $N$ and commutes with $b_1$, so $b_1^p = x^i$ with $x^{ir} = b_1 x^i b_1^{-1} = x^i$, that is $p^2 \mid ip$, so $p \mid i$: $b_1^p = x^{pj}$ for some $j$. For any integer $s$, using $b_1 x^t = x^{tr} b_1$ repeatedly, induction on $n$ gives

$$(x^s b_1)^n = x^{s(1 + r + r^2 + \cdots + r^{n-1})}\, b_1^n ,$$

since $(x^s b_1)^{n+1} = x^s b_1 \cdot x^{s(1 + \cdots + r^{n-1})} b_1^n = x^{s} x^{s r (1 + \cdots + r^{n-1})} b_1^{n+1}$. For $n = p$, reduce the sum modulo $p^2$: $r^i = (1 + p)^i \equiv 1 + ip$, so

$$\sum_{i=0}^{p-1} r^i \equiv p + p \cdot \frac{p(p-1)}{2} \equiv p \pmod{p^2} ,$$

where the last step uses that $p$ is odd, so that $(p-1)/2$ is a whole number and $p^2 (p-1)/2$ is a multiple of $p^2$. Hence $(x^s b_1)^p = x^{sp} x^{pj}$. Take $s = -j$ and $y = x^{-j} b_1$: then $y^p = e$, $y \notin N$ (since $b_1 \notin N$), so $y$ has order $p$, and $y x y^{-1} = x^{-j} (b_1 x b_1^{-1}) x^{j} = x^{1+p}$ because $N$ is abelian. By [[grp.pgroups.c-p-squared-by-c-p-recognition]], $G \cong C_{p^2} \rtimes C_p$.

*Case 2: no maximal subgroup is cyclic.* Then every maximal subgroup is abelian of order $p^2$ and not cyclic, so it is isomorphic to $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). Every element $g$ lies in a maximal subgroup, because $\langle g \rangle \ne G$ ($G$ is not cyclic) and every proper subgroup lies in a maximal one ([[grp.pgroups.maximal-subgroups]]). So $g^p = e$ for every $g$.

Fix a maximal subgroup $N$ and $y \notin N$; $y$ has order $p$. Write $N$ additively and regard it as a plane over $\mathbb{F}_p$ ([[grp.pgroups.elementary-abelian]]). Conjugation by $y$ is an automorphism of $N$, hence an invertible linear map $A$, with $A^p = \mathrm{id}$ because $y^p = e$. Also $A \ne \mathrm{id}$, for otherwise $y$ would commute with $N$ and $G = N \langle y \rangle$ would be abelian. Put $T = A - \mathrm{id} \ne 0$. Since $A$ and $\mathrm{id}$ commute, the binomial theorem gives $T^p = A^p - \mathrm{id} = 0$, because the binomial coefficients $\binom{p}{i}$ with $0 < i < p$ are divisible by $p$ and $p$ times any linear map of $N$ is $0$. A non-zero linear map $T$ of a plane with $T^p = 0$ has $T^2 = 0$: its kernel is not $0$ (else $T$ would be invertible) and not $N$, so its image $T(N)$ is a line; $T(T(N)) \subseteq T(N)$, and equality would give $T^k(N) = T(N) \ne 0$ for all $k \ge 1$, so $T(T(N))$ is a proper subspace of a line, which is $0$. Choose $u$ with $w = T(u) \ne 0$. Then $T(w) = T^2(u) = 0$, and $u, w$ are linearly independent ($w$ is a non-zero vector in the kernel of $T$ and $u$ is not in it), so they form a basis of $N$, and

$$A(u) = u + w, \qquad A(w) = w .$$

Back in multiplicative notation: $y u y^{-1} = u w$ and $y w y^{-1} = w$. So $[y, u] = y u y^{-1} u^{-1} = u w u^{-1} = w$, which is not $e$, commutes with $y$, and commutes with $u$ because $N$ is abelian; and $y^p = u^p = w^p = e$. By [[grp.pgroups.heisenberg-recognition]] applied to the pair $y, u$, $G \cong H_p$.

The two cases are decided by whether $G$ has an element of order $p^2$ (such an element generates a cyclic subgroup of index $p$, which is maximal), that is, by the exponent; and the two groups have different exponents. $\blacksquare$

*Uses.* [[grp.pgroups.maximal-subgroups]], [[grp.pgroups.order-p-squared]], [[grp.pgroups.order-p-squared-classification]], [[grp.homs.aut-of-cyclic]], [[grp.cosets.fermat-euler]], [[grp.pgroups.elementary-abelian]], [[grp.pgroups.c-p-squared-by-c-p-recognition]], [[grp.pgroups.heisenberg-recognition]]. It does not use the lesson on class two ([[grp.pgroups.non-abelian-order-p-cubed-shape]], [[grp.pgroups.p-th-power-map-class-two]]).
*Packaging.* A case split on whether a maximal subgroup is cyclic; direct in each case.

**Comparing the two proofs.** The ideas differ in where the element of order $p$ outside $\langle x \rangle$ comes from. Proof A gets it for free: the $p$-th power map is a homomorphism, its kernel has order at least $p^2$, and so it sticks out of $\langle x \rangle$. Proof B makes it by hand, by the correction $y = x^{-j} b_1$, which is the non-abelian version of the correction in the abelian case. The cost is the same in both, and it is paid in the same place: the binomial coefficient $\binom{p}{2}$ must be divisible by $p$. In Proof A it is hidden inside [[grp.pgroups.p-th-power-map-class-two]], where $(xy)^p = x^p y^p [y, x]^{p(p-1)/2}$; in Proof B it is the sum $1 + r + \cdots + r^{p-1} \equiv p$. At $p = 2$ that sum is $1 + 3 = 4 \equiv 0 \pmod 4$, the correction cannot change $b_1^2$, and $Q_8$ is what is left (Exercise 15).

Proof B's Case 2 uses linear algebra in place of the commutator calculus, and it does not need the lesson on class two at all. It also shows where $H_p$ sits: it is $C_p^2 \rtimes C_p$ with the generator acting by a shear (Exercise 14). Proof B generalises to groups of order $p^n$ with a cyclic subgroup of index $p$ ([[grp.pgroups.cyclic-maximal-subgroup]]), where the same three steps (find $r$, cut it down, correct the outside element) are made. Proof A generalises in the other direction, to groups of class two: the exponent, read through the $p$-th power map, is what tells apart the two extraspecial groups of each order for odd $p$ ([[grp.pgroups.extraspecial-classification]]).

<!-- unit: kind=proof id=grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4 of=grp.pgroups.order-p-cubed check=attacked -->
**Proof of the theorem at $p = 2$: the non-abelian groups of order $8$.**

*Idea.* A non-abelian group of order $8$ has an element $a$ of order $4$, since exponent $2$ forces commutativity. $\langle a \rangle$ is normal, an outside element $b$ must invert $a$, and $b^2$ is $e$ or $a^2$. These two cases are $D_4$ and $Q_8$.

This proof covers the part of the theorem for $p = 2$ only: it classifies the non-abelian groups of order $8$, and the abelian ones come from [[grp.pgroups.abelian-order-p-cubed]].

Let $G$ be non-abelian of order $8$. By Lagrange's theorem its elements have order $1$, $2$, $4$ or $8$. None has order $8$, else $G$ would be cyclic. Not all have order at most $2$, else $G$ would be abelian ([[grp.foundations.exponent-two-abelian]]). So some $a$ has order $4$. Put $N = \langle a \rangle$; it has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). Choose $b \notin N$. The two cosets of $N$ are $N$ and $bN = Nb$, so the eight elements of $G$ are $a^i b^j$ with $0 \le i < 4$, $0 \le j < 2$, each once.

*$b$ inverts $a$.* $b a b^{-1}$ lies in $N$ and has order $4$, so it is $a$ or $a^3$. If it were $a$, then $b$ would commute with $a$, every $a^i b^j$ would commute with every other, and $G$ would be abelian. So $b a b^{-1} = a^{-1}$, and therefore $b a^i b^{-1} = a^{-i}$ for all $i$.

*$b^2$ is $e$ or $a^2$.* $G/N$ has order $2$, so $b^2 N = (bN)^2 = N$ and $b^2 = a^k$ for some $k$. Now $b$ commutes with $b^2$, so $b\, b^2\, b^{-1} = b^2$; and $b$ inverts every element of $N$, so $b\, b^2\, b^{-1} = (b^2)^{-1}$. Hence $a^k = a^{-k}$, $2k \equiv 0 \pmod 4$, and $k \in \lbrace 0, 2 \rbrace$.

*The multiplication is determined.* From $b a^u = a^{-u} b$, for every integer $u$,

$$(a^i b^j)(a^u b^l) = a^{i + (-1)^j u}\, b^{j + l} ,$$

and when $j + l = 2$ the factor $b^2$ is replaced by $e$ or by $a^2$. So the whole multiplication of $G$ is fixed by which of the two cases holds. In $D_4$ the elements $r, s$ satisfy all the same conditions with $s^2 = e$, and in $Q_8$ the elements $A, B$ satisfy them with $B^2 = A^2$ ([[grp.pgroups.order-p-cubed-models]], item 4); the coset argument above applies there too, so each of $D_4$ and $Q_8$ consists of the eight elements $a^i b^j$ multiplied by the same rule. Hence $a^i b^j \mapsto r^i s^j$ is an isomorphism $G \to D_4$ in the first case and $a^i b^j \mapsto A^i B^j$ an isomorphism $G \to Q_8$ in the second.

*They are different.* For every $i$, $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^i a^{-i} b^2 = b^2$. In $D_4$ the four elements $a^i b$ are therefore involutions, and with $a^2$ there are five elements of order $2$. In $Q_8$ each $a^i b$ squares to $a^2 \ne e$, so the only element of order $2$ is $a^2$. So $D_4 \not\cong Q_8$.

With [[grp.pgroups.abelian-order-p-cubed]] for the abelian groups, this proves the theorem at $p = 2$: the five groups of order $8$ are $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$ and $Q_8$, pairwise non-isomorphic (abelian against non-abelian, then by exponent, then by involutions). $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.foundations.exponent-two-abelian]], [[grp.cosets.index-two-normal]], [[grp.pgroups.order-p-cubed-models]], [[grp.zoo.d4]], [[grp.zoo.q8]], [[grp.pgroups.abelian-order-p-cubed]].
*Packaging.* Direct, with a two-way case split on $b^2$. The full data sheet of the groups of order $8$ belongs to [[grp.classification.order-8]].

<!-- unit: kind=proof id=grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity of=grp.pgroups.order-p-cubed check=attacked -->
**Proof of the theorem for every $p$: existence, completeness, distinctness.**

*Idea.* Check the three claims separately: the five groups exist and have order $p^3$; every group of order $p^3$ is one of them, by the abelian case, the odd case and the case $p = 2$; and no two are isomorphic, because commutativity, the exponent and the number of involutions are invariants that separate them.

*Existence.* Each of the five groups in [[grp.pgroups.order-p-cubed-models]] has $p^3$ elements. The three products of cyclic groups are abelian. $H_p$ is not, since $XY = Z\, YX \ne YX$; $C_{p^2} \rtimes C_p$ is not, since $y x y^{-1} = x^{1+p} \ne x$; and $D_4$, $Q_8$ are not, since $b a b^{-1} = a^{-1} \ne a$ for an element $a$ of order $4$.

*Completeness.* Let $G$ have order $p^3$. If $G$ is abelian, it is one of the three abelian groups by [[grp.pgroups.abelian-order-p-cubed]]. If $G$ is not abelian and $p$ is odd, it is $H_p$ or $C_{p^2} \rtimes C_p$ by [[grp.pgroups.non-abelian-order-p-cubed-odd]]. If $G$ is not abelian and $p = 2$, it is $D_4$ or $Q_8$ by [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]].

*Distinctness.* An abelian group is not isomorphic to a non-abelian one. The three abelian groups have exponents $p^3$, $p^2$ and $p$ ([[grp.pgroups.abelian-order-p-cubed]]). For odd $p$, $H_p$ has exponent $p$ and $C_{p^2} \rtimes C_p$ has exponent $p^2$ ([[grp.pgroups.order-p-cubed-invariants]]). For $p = 2$, $D_4$ has five elements of order $2$ and $Q_8$ one. $\blacksquare$

*Uses.* [[grp.pgroups.order-p-cubed-models]], [[grp.pgroups.abelian-order-p-cubed]], [[grp.pgroups.non-abelian-order-p-cubed-odd]], [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]], [[grp.pgroups.order-p-cubed-invariants]].
*Packaging.* Three claims, each direct.

**Comparing the two proofs of the theorem.** They do not compete: one assembles the theorem from its parts, and the other is the part for $p = 2$, which the odd case cannot supply. They split the non-abelian groups in different ways. For odd $p$ the split is by the exponent, $p$ or $p^2$, and in both halves the group is a semidirect product. At $p = 2$ the exponent is always $4$, and the split is by the square of an element outside a cyclic subgroup of order $4$; one half, $Q_8$, is not a semidirect product of any two non-trivial subgroups ([[grp.pgroups.false-q8-is-split]]). The proof at $p = 2$ uses less (no lesson on class two, no linear algebra) but does not generalise: for odd $p$ no element of a $p$-group inverts a non-identity element. Indeed, if $b x b^{-1} = x^{-1}$ and $b$ has order $p^k$, then conjugating by $b$ a total of $p^k$ times, an odd number of times, gives $x = x^{-1}$; so $x^2 = e$, and an element of odd order with $x^2 = e$ is $e$. Proof B of the odd case, read at $p = 2$, recovers it (Exercise 15).

<!-- unit: kind=proof id=grp.pgroups.order-p-cubed-invariants.proof-count-in-each-model of=grp.pgroups.order-p-cubed-invariants check=attacked -->
**Proof of the table of invariants.**

*Idea.* Count elements of order $p$ through the subgroup they form, when they form one; divide by $p - 1$ to count subgroups of order $p$; count subgroups of order $p^2$ as cyclic ones plus elementary ones, or as maximal subgroups.

*Subgroups of order $p$.* In any group, a subgroup of order $p$ consists of $e$ and $p - 1$ elements of order $p$, each of which generates it, and two different ones meet only in $e$ (Lagrange). So the number of subgroups of order $p$ is the number of elements of order $p$ divided by $p - 1$. This gives the column of subgroups of order $p$ (and of order $2$) from the column of elements of order $p$ (and of order $2$).

*$C_{p^3}$.* A cyclic group of order $n$ has exactly one subgroup of each order $d$ dividing $n$, and exactly $\varphi(d)$ elements of order $d$ ([[grp.foundations.subgroups-of-cyclic]], [[grp.foundations.order-of-power]]). With $\varphi(p^k) = p^k - p^{k-1}$ this gives $p - 1$, $p^2 - p$, $p^3 - p^2$ elements of orders $p$, $p^2$, $p^3$, one subgroup of order $p$ and one of order $p^2$. For $p = 2$: $1$, $2$, $4$.

*$C_{p^2} \times C_p$.* Its elements of order dividing $p$ form a subgroup $\Omega_1$ of order $p^2$, by part 4 of [[grp.pgroups.omega-and-p-th-powers]] (two cyclic factors). So it has $p^2 - 1$ elements of order $p$, and the other $p^3 - p^2$ have order $p^2$, the exponent. A subgroup of order $p^2$ is $C_{p^2}$ or $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). Each cyclic one contains $p^2 - p$ elements of order $p^2$, each element of order $p^2$ generates exactly one, so there are $(p^3 - p^2)/(p^2 - p) = p$ of them. One isomorphic to $C_p \times C_p$ consists of elements of order dividing $p$, so it lies in $\Omega_1$ and, having the same order, equals it: there is exactly one. In all $p + 1$. For $p = 2$: $3$ involutions, $4$ elements of order $4$, $3$ subgroups of order $4$.

*$C_p^3$.* Every element other than $e$ has order $p$. The numbers of subgroups of orders $p$ and $p^2$ are the Gaussian binomials $\binom{3}{1}_p = \binom{3}{2}_p = p^2 + p + 1$ ([[grp.pgroups.elementary-abelian-subgroup-count]]).

*The non-abelian groups for odd $p$.* Each has centre of order $p$ ([[grp.pgroups.centraliser-sandwich]]). $H_p$ has exponent $p$: an element is $I + N$ with $N$ strictly upper triangular, $N^3 = 0$, and $(I + N)^p = I + pN + \binom{p}{2} N^2 = I$ because $p$ divides $\binom{p}{2} = p \cdot \frac{p-1}{2}$ for odd $p$. So all $p^3 - 1$ non-identity elements have order $p$. In $C_{p^2} \rtimes C_p$ the element $(1, 0)$ has order $p^2$, so by [[grp.pgroups.omega-of-order-p-cubed]] the elements of order dividing $p$ form a subgroup of order $p^2$: there are $p^2 - 1$ elements of order $p$, and the remaining $p^3 - p^2$ have order $p^2$ (none has order $p^3$, the group not being cyclic). In both groups a subgroup of order $p^2$ has index $p$ and so is maximal ([[grp.pgroups.maximal-subgroups]]); $\Phi(G) = Z(G)$ has order $p$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]]), so $G/\Phi(G)$ has order $p^2$, and the number of maximal subgroups is $(p^2 - 1)/(p - 1) = p + 1$ ([[grp.pgroups.maximal-subgroup-count]]).

*$D_4$ and $Q_8$.* In the notation of the proof at $p = 2$, the powers of $a$ contribute one element of order $2$ ($a^2$) and two of order $4$ ($a$, $a^3$), and each $a^i b$ squares to $b^2$. In $D_4$, $b^2 = e$: the four $a^i b$ are involutions, giving $5$ elements of order $2$ and $2$ of order $4$. In $Q_8$, $b^2 = a^2 \ne e$ and $(a^2)^2 = e$: the four $a^i b$ have order $4$, giving $1$ element of order $2$ and $6$ of order $4$. Both have $\Phi = Z$ of order $2$, hence $3$ subgroups of order $4$, by the same count as for odd $p$.

*$C_2^3$.* Seven involutions; $\binom{3}{1}_2 = \binom{3}{2}_2 = 7$. $\blacksquare$

*Uses.* [[grp.foundations.subgroups-of-cyclic]], [[grp.foundations.order-of-power]], [[grp.pgroups.omega-and-p-th-powers]], [[grp.pgroups.order-p-squared-classification]], [[grp.pgroups.elementary-abelian-subgroup-count]], [[grp.pgroups.centraliser-sandwich]], [[grp.pgroups.omega-of-order-p-cubed]], [[grp.pgroups.maximal-subgroups]], [[grp.pgroups.non-abelian-order-p-cubed-shape]], [[grp.pgroups.maximal-subgroup-count]].
*Packaging.* Direct, group by group.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-groups-of-order-27 check=attacked,script -->
**Example (the five groups of order $27$).** With $p = 3$ the table of invariants, together with the number of conjugacy classes ($27$ for an abelian group, $p^2 + p - 1 = 11$ for a non-abelian one by [[grp.pgroups.non-abelian-order-p-cubed-shape]]), reads:

| group | exponent | order of centre | order $3$ | order $9$ | order $27$ | subgroups of order $3$ | subgroups of order $9$ (cyclic) | classes |
|---|---|---|---|---|---|---|---|---|
| $C_{27}$ | $27$ | $27$ | $2$ | $6$ | $18$ | $1$ | $1$ ($1$) | $27$ |
| $C_9 \times C_3$ | $9$ | $27$ | $8$ | $18$ | $0$ | $4$ | $4$ ($3$) | $27$ |
| $C_3^3$ | $3$ | $27$ | $26$ | $0$ | $0$ | $13$ | $13$ ($0$) | $27$ |
| $H_3$ | $3$ | $3$ | $26$ | $0$ | $0$ | $13$ | $4$ ($0$) | $11$ |
| $C_9 \rtimes C_3$ | $9$ | $3$ | $8$ | $18$ | $0$ | $4$ | $4$ ($3$) | $11$ |

The columns "order $3$", "order $9$", "order $27$" count elements. Two pairs agree in every column about elements: $H_3$ and $C_3^3$, and $C_9 \rtimes C_3$ and $C_9 \times C_3$. The second pair agrees even in the numbers of subgroups of orders $3$ and $9$, and of cyclic subgroups of order $9$; only commutativity (the centre, the classes) separates them.

<!-- unit: kind=example id=grp.pgroups.eg-groups-of-order-8 check=attacked,script -->
**Example (the five groups of order $8$).** At $p = 2$:

| group | exponent | order of centre | order $2$ | order $4$ | order $8$ | subgroups of order $2$ | subgroups of order $4$ |
|---|---|---|---|---|---|---|---|
| $C_8$ | $8$ | $8$ | $1$ | $2$ | $4$ | $1$ | $1$ |
| $C_4 \times C_2$ | $4$ | $8$ | $3$ | $4$ | $0$ | $3$ | $3$ |
| $C_2^3$ | $2$ | $8$ | $7$ | $0$ | $0$ | $7$ | $7$ |
| $D_4$ | $4$ | $2$ | $5$ | $2$ | $0$ | $5$ | $3$ |
| $Q_8$ | $4$ | $2$ | $1$ | $6$ | $0$ | $1$ | $3$ |

The list has the same length as for odd $p$, three abelian and two not, but the non-abelian pair is of a different kind. There is no non-abelian group of exponent $2$. Both non-abelian groups have exponent $4$, and they differ in the number of involutions. Unlike order $27$, at order $8$ the numbers of elements of each order already tell all five groups apart: no two rows agree in the columns for orders $2$, $4$, $8$. In $D_4$ the six elements with $g^2 = e$ generate the whole group, so they are not a subgroup; this is why the odd-$p$ theorem on the elements of order dividing $p$ has no analogue here.

<!-- unit: kind=example id=grp.pgroups.eg-recipes-coincide-at-p-equals-2 check=attacked,script -->
**Non-example (at $p = 2$ the two odd-$p$ recipes give one group).** For odd $p$, the Heisenberg recipe and the semidirect product $C_{p^2} \rtimes C_p$ give two non-isomorphic groups. At $p = 2$ both give $D_4$.

- $H_2 \cong D_4$: this is Case 2 of the pair, with $u = (1, 1, 0)$ of order $4$ and $v = (1, 0, 0)$ of order $2$ inverting it.
- $C_4 \rtimes C_2$, with $y x y^{-1} = x^{1+2} = x^3 = x^{-1}$: here $x$ has order $4$, $y$ has order $2$ and inverts $x$, so by the proof at $p = 2$ (the case $b^2 = e$) it is $D_4$.

So the two recipes coincide, and the second non-abelian group of order $8$, $Q_8$, comes from neither. The reason is visible in the recipes: $1 + p$ is $-1$ modulo $4$, so "act by $x \mapsto x^{1+p}$" becomes "invert", which is what the Heisenberg group does at $p = 2$ too.

<!-- unit: kind=false-statement id=grp.pgroups.false-heisenberg-exponent-p-for-all-p check=attacked,script -->
**False statement.** "For every prime $p$, the group $H_p$ of unitriangular $3 \times 3$ matrices over $\mathbb{F}_p$ has exponent $p$."

*Why it is tempting.* It is true for every odd prime, by a computation that does not appear to look at $p$: $(I + N)^p = I + pN + \binom{p}{2} N^2$, and "$p = 0$ in $\mathbb{F}_p$".

*Witness.* $p = 2$: the element $(1, 1, 0)$ satisfies $(1, 1, 0)^2 = (0, 0, 1) \ne I$, so it has order $4$, and $H_2 \cong D_4$ has exponent $4$.

*Where the argument fails.* The term $\binom{p}{2} N^2$ vanishes only when $p$ divides $\binom{p}{2} = p(p-1)/2$, which needs $(p-1)/2$ to be a whole number. At $p = 2$, $\binom{2}{2} = 1$ and $N^2$ survives whenever $ab \ne 0$. For larger matrices the same failure comes back for every $p$: the $n \times n$ unitriangular group has exponent larger than $p$ as soon as $n > p$ ([[grp.linear.false-unitriangular-has-exponent-p]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-order-statistics-determine-p-cubed check=attacked,script -->
**False statement.** "Two groups of order $p^3$ with the same number of elements of each order are isomorphic."

*Why it is tempting.* At order $p^2$ it is true: $C_{p^2}$ has $p - 1$ elements of order $p$ and $C_p \times C_p$ has $p^2 - 1$ ([[grp.pgroups.order-p-squared-classification]]). At order $8$ it is true as well ([[grp.pgroups.eg-groups-of-order-8]]).

*Witness.* $H_3$ and $C_3^3$: each has one element of order $1$ and $26$ of order $3$, but one is abelian and the other is not. Likewise $C_9 \rtimes C_3$ and $C_9 \times C_3$, with $8$ elements of order $3$ and $18$ of order $9$ each. The same holds for every odd $p$ ([[grp.pgroups.order-p-cubed-invariants]]).

*Where the argument fails.* Counting elements by order sees each cyclic subgroup on its own and nothing of how elements multiply with each other. For odd $p$ the $p$-th power map of a non-abelian group of order $p^3$ is a homomorphism, exactly as in an abelian group, so the counts of solutions of $g^p = e$ come out the same as in the abelian group of the same exponent. At order $p^4$ and beyond the same failure persists; at order $16$, $M_{16}$ and $C_8 \times C_2$ are a pair ([[grp.pgroups.false-modular-distinguished-by-order-statistics]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-q8-is-split check=attacked,script -->
**False statement.** "$Q_8$ is a semidirect product $C_4 \rtimes C_2$."

*Why it is tempting.* $Q_8$ has a normal cyclic subgroup $\langle a \rangle$ of order $4$, an element $b$ outside it inverting $a$, and the quotient $Q_8 / \langle a \rangle$ has order $2$: everything that $D_4 = C_4 \rtimes C_2$ has, except one relation.

*Witness.* $Q_8$ has exactly one element of order $2$, namely $a^2 = -I$ ([[grp.pgroups.order-p-cubed-invariants]]). Its three subgroups of order $4$ are cyclic, generated by elements of order $4$, and the square of each such generator is that unique involution, so each contains it. A complement to a subgroup of order $4$ would be a subgroup of order $2$, generated by an involution, hence equal to $\lbrace e, a^2 \rbrace$, which meets the subgroup of order $4$ in two elements. And a complement to the subgroup $\lbrace e, a^2 \rbrace$ would have order $4$ and contain $a^2$. So no subgroup of $Q_8$ other than $\lbrace e \rbrace$ and $Q_8$ has a complement, and $Q_8$ is not a semidirect product of two non-trivial subgroups ([[grp.products.internal-semidirect-product]]).

*Where the argument fails.* A semidirect product $\langle a \rangle \rtimes \langle b' \rangle$ needs an outside element $b'$ of order $2$. In $Q_8$ every element outside $\langle a \rangle$ squares to $a^2$; replacing $b$ by $a^s b$ does not change that, since $(a^s b)^2 = b^2$.

<!-- unit: kind=false-statement id=grp.pgroups.false-odd-analogue-of-q8 check=attacked,script -->
**False statement.** "For odd $p$, some non-abelian group of order $p^3$ is not a semidirect product of two non-trivial subgroups."

*Why it is tempting.* At $p = 2$ it is true, with $Q_8$, and $C_{p^3}$ fails to split for every $p$. An odd analogue of $Q_8$ would be expected to play the same role.

*Witness that it is false.* Both non-abelian groups of order $p^3$ split. In $C_{p^2} \rtimes C_p$, the subgroup $\langle x \rangle$ of order $p^2$ is normal (index $p$) and meets $\langle y \rangle$, of order $p$, only in $e$ ([[grp.pgroups.c-p-squared-by-c-p-recognition]]); so the group is $\langle x \rangle \rtimes \langle y \rangle$. In $H_p$, the subgroup $N = \lbrace (0, b, c) \rbrace$ has order $p^2$ and index $p$, so it is normal, and it meets $\langle X \rangle = \lbrace (a, 0, 0) \rbrace$ only in $e$; so $H_p = N \rtimes \langle X \rangle$ (Exercise 14). The analogous statement at $p = 2$ is true, with $Q_8$; for odd $p$ it is false.

*Where the analogy fails.* What blocks a complement in $Q_8$ is that the elements of order $2$ are too few: there is one, and it lies in every non-trivial subgroup. For odd $p$, the elements of order dividing $p$ of a non-abelian group of order $p^3$ form a subgroup $K$ of order at least $p^2$ ([[grp.pgroups.omega-of-order-p-cubed]]), so there are elements of order $p$ outside any cyclic subgroup of order $p^2$; and if $K$ is everything, there are elements of order $p$ outside every subgroup of order $p^2$.

<!-- unit: kind=false-statement id=grp.pgroups.false-p-minus-1-modular-groups check=attacked,script -->
**False statement.** "For odd $p$, the $p - 1$ actions $x \mapsto x^{1 + kp}$, $k = 1, \ldots, p - 1$, of $C_p$ on $C_{p^2}$ give $p - 1$ non-isomorphic groups $C_{p^2} \rtimes C_p$."

*Why it is tempting.* The $p - 1$ maps $x \mapsto x^{1+kp}$ are different automorphisms of order $p$ of $C_{p^2}$, so the $p - 1$ homomorphisms $C_p \to \operatorname{Aut}(C_{p^2})$ sending a fixed generator to them are different, and a semidirect product is built from such a homomorphism.

*Witness.* $p = 3$, $k = 2$: in the group with $y x y^{-1} = x^{7}$ (exponents of $x$ modulo $9$), the element $y' = y^2$ has order $3$ and $y' x y'^{-1} = x^{49} = x^{4} = x^{1 + 3}$, since $49 = 5 \cdot 9 + 4$. By [[grp.pgroups.c-p-squared-by-c-p-recognition]] the group for $k = 2$ is isomorphic to the group for $k = 1$. In general every $k$ gives the same group (Exercise 6).

*Where the argument fails.* Different homomorphisms $C_p \to \operatorname{Aut}(C_{p^2})$ can give isomorphic semidirect products, because an isomorphism need not fix the chosen generator of $C_p$: here it sends $y$ to $y^m$. Changing the generator of $C_p$ composes the homomorphism with an automorphism of $C_p$, and these automorphisms permute the $p - 1$ non-trivial homomorphisms transitively ([[grp.products.semidirect-isomorphism-criterion]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-omega-subgroup-beyond-order-p-cubed check=attacked,script -->
**False statement.** "For odd $p$, in every finite $p$-group the elements $g$ with $g^p = e$ form a subgroup."

*Why it is tempting.* It holds in every abelian $p$-group ([[grp.pgroups.omega-and-p-th-powers]]) and in every group of order $p^3$ ([[grp.pgroups.omega-of-order-p-cubed]]); the only counterexamples at order $p^3$ have $p = 2$.

*Witness.* The wreath product $C_3 \wr C_3$, of order $81$, realised as permutations of $1, \ldots, 9$ generated by $s = (1\,2\,3)$ and $t = (1\,4\,7)(2\,5\,8)(3\,6\,9)$. Both have order $3$. Composing right to left, $st$ sends $1 \mapsto 4 \mapsto 7 \mapsto 2 \mapsto 5 \mapsto 8 \mapsto 3 \mapsto 6 \mapsto 9 \mapsto 1$, a $9$-cycle, of order $9$. So the elements with $g^3 = e$ include $s$ and $t$ but not their product. It is the smallest witness among $p$-groups with $p$ odd: groups of order $p$ and $p^2$ are abelian, so covered by [[grp.pgroups.omega-and-p-th-powers]]; groups of order $p^3$ are covered by the same result when abelian and by [[grp.pgroups.omega-of-order-p-cubed]] when not; and every other odd prime power below $81$ is $p$ or $p^2$.

*Where the argument fails.* The theorem for order $p^3$ rests on $(gh)^p = g^p h^p [h, g]^{p(p-1)/2}$, which needs all commutators to be central. $C_3 \wr C_3$ has class $3$: its commutators are not all central, and the $p$-th power map is not a homomorphism.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of $C_8$, $C_4 \times C_2$, $C_2^3$, $D_4$ and $Q_8$, give the number of elements of order $1$, $2$, $4$ and $8$. Do these four numbers tell the five groups apart?

<details>
<summary>Solution</summary>

**Answer.** $C_8$: $1, 1, 2, 4$. $C_4 \times C_2$: $1, 3, 4, 0$. $C_2^3$: $1, 7, 0, 0$. $D_4$: $1, 5, 2, 0$. $Q_8$: $1, 1, 6, 0$. Yes: the five lists are different.

*$C_8$.* A cyclic group of order $8$ has $\varphi(d)$ elements of order $d$ for each $d \mid 8$: $1, 1, 2, 4$.

*$C_4 \times C_2$.* Write it additively. $(u, v)$ satisfies $2(u, v) = 0$ exactly when $2u = 0$ in $\mathbb{Z}/4$, that is $u \in \lbrace 0, 2 \rbrace$, with $v$ free: four elements, so three of order $2$. Every element satisfies $4(u, v) = 0$, so the other four have order $4$.

*$C_2^3$.* Every non-zero element has order $2$.

*$D_4$ and $Q_8$.* Write each as $a^i b^j$ with $a$ of order $4$, $b a b^{-1} = a^{-1}$, and $b^2 = e$ or $a^2$. Among the powers of $a$, $a^2$ has order $2$ and $a, a^3$ order $4$. For the others, $(a^i b)^2 = a^i (b a^i b^{-1}) b^2 = a^i a^{-i} b^2 = b^2$. In $D_4$, $b^2 = e$, so four more elements of order $2$. In $Q_8$, $b^2 = a^2$, so the four $a^i b$ have square $a^2 \ne e$ and fourth power $e$: order $4$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.pgroups.order-p-cubed-invariants]], whose table for $p = 2$ this is; [[grp.pgroups.order-p-squared-classification]], where the count of elements of order $p$ decides between the two groups of order $p^2$; [[grp.pgroups.order-16-invariants]], where it no longer decides.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** For each of the five groups of order $125$, give the exponent, the order of the centre, the numbers of elements of order $5$, $25$ and $125$, the numbers of subgroups of order $5$ and of order $25$, and the number of conjugacy classes.

<details>
<summary>Solution</summary>

**Answer.**

| group | exponent | centre | order $5$ | order $25$ | order $125$ | subgroups of order $5$ | subgroups of order $25$ | classes |
|---|---|---|---|---|---|---|---|---|
| $C_{125}$ | $125$ | $125$ | $4$ | $20$ | $100$ | $1$ | $1$ | $125$ |
| $C_{25} \times C_5$ | $25$ | $125$ | $24$ | $100$ | $0$ | $6$ | $6$ | $125$ |
| $C_5^3$ | $5$ | $125$ | $124$ | $0$ | $0$ | $31$ | $31$ | $125$ |
| $H_5$ | $5$ | $5$ | $124$ | $0$ | $0$ | $31$ | $6$ | $29$ |
| $C_{25} \rtimes C_5$ | $25$ | $5$ | $24$ | $100$ | $0$ | $6$ | $6$ | $29$ |

*Method.* Put $p = 5$ in the table of [[grp.pgroups.order-p-cubed-invariants]]: $p - 1 = 4$, $p^2 - p = 20$, $p^3 - p^2 = 100$, $p^2 - 1 = 24$, $p^3 - 1 = 124$, $p + 1 = 6$, $p^2 + p + 1 = 31$. In an abelian group every element is its own class, so there are $125$ classes. A non-abelian group of order $p^3$ has $p^2 + p - 1 = 29$ classes: its centre gives $p$ classes of size $1$, and every other class has size $p$, so there are $p + (p^3 - p)/p = p^2 + p - 1$ ([[grp.pgroups.centraliser-sandwich]]).

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.pgroups.eg-groups-of-order-27]] is the same table at $p = 3$; [[grp.pgroups.class-number-congruence]], whose bound $p^2 + p - 1$ on the number of classes is attained by these two groups; [[grp.pgroups.counting-subgroups]], which predicts that every column of subgroup counts is $1$ modulo $5$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.03 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 3.** (a) Prove that for every odd prime $p$ every element $g \ne I$ of $H_p$ has order $p$, by computing $g^p$ for the matrix $g$.
(b) Give the order of each of the eight elements of $H_2$, and say which step of (a) fails.

<details>
<summary>Solution</summary>

(a) Write $g = I + N$ where $N$ has the entries $a, b, c$ of $g$ above the diagonal and zeros elsewhere. Then $N^2$ has the single entry $ab$ in place $(1, 3)$ and $N^3 = 0$. Since $I$ commutes with $N$, the binomial theorem gives

$$g^p = \sum_{i=0}^{p} \binom{p}{i} N^i = I + pN + \binom{p}{2} N^2 .$$

In $\mathbb{F}_p$, $p = 0$; and $\binom{p}{2} = p \cdot \frac{p - 1}{2}$ is a multiple of $p$ because $p - 1$ is even. So $g^p = I$, and an element $g \ne I$ has order dividing $p$ and not $1$: order $p$.

(b) At $p = 2$ the computation gives $g^2 = I + N^2$, the matrix $(0, 0, ab)$ in the notation $(a, b, c)$. So $g^2 = I$ unless $a = b = 1$. The identity $(0,0,0)$ has order $1$; $(1, 1, 0)$ and $(1, 1, 1)$ have $g^2 = (0, 0, 1) \ne I$ and $g^4 = I$, so order $4$; the other five, $(1,0,0)$, $(0,1,0)$, $(0,0,1)$, $(1,0,1)$, $(0,1,1)$, have order $2$. The step that fails is "$\binom{p}{2}$ is a multiple of $p$": $\binom{2}{2} = 1$.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]].

**Where else.** The definition [[grp.pgroups.order-p-cubed-models]], where $(1 + p)^p \equiv 1 \pmod{p^2}$ is the same expansion in $\mathbb{Z}/p^2$; [[grp.linear.false-unitriangular-has-exponent-p]], where the same computation for $n \times n$ matrices fails once $n > p$; [[grp.pgroups.false-heisenberg-exponent-p-for-all-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness.
(a) Every group of order $p^3$ is a semidirect product $N \rtimes Q$ of two subgroups $N$, $Q$ that are both different from $\lbrace e \rbrace$.
(b) Every group of order $p^3$ has an abelian subgroup of index $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) False, for every $p$. (b) True.

(a) Witness: $C_{p^3} = \langle g \rangle$. Its subgroups are $\langle g^{p^i} \rangle$ for $i = 0, 1, 2, 3$, one of each order ([[grp.foundations.subgroups-of-cyclic]]), and they form a chain. Any two subgroups other than $\lbrace e \rbrace$ both contain the subgroup $\langle g^{p^2} \rangle$ of order $p$, so they do not meet in $\lbrace e \rbrace$, and no semidirect decomposition with both factors non-trivial exists ([[grp.products.internal-semidirect-product]] requires $N \cap Q = \lbrace e \rbrace$). For $p = 2$ the group $Q_8$ is a second witness ([[grp.pgroups.false-q8-is-split]]). The other groups of order $p^3$ do split: $C_{p^2} \times C_p$ and $C_p^3$ as direct products, and the non-abelian ones for odd $p$ as in [[grp.pgroups.false-odd-analogue-of-q8]].

(b) A group of order $p^3$ has a subgroup of order $p^2$ ([[grp.pgroups.subgroups-of-every-order]]). Its index is $p$, and a group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]).

**Techniques.** [[tech.search-the-small-groups-first]] for (a): the cyclic group is the first place to look for a group that does not split. (b) uses no technique from the registry; it combines two theorems.

**Where else.** [[grp.pgroups.false-order-16-all-split]], where $Q_{16}$ fails to split for the same reason as $Q_8$; [[grp.pgroups.false-abelian-subgroup-of-index-p]], where (b) fails at higher order; [[grp.pgroups.order-p-fourth-abelian-subgroup]], what survives at order $p^4$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.05 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 5.** Let $p$ be odd. True or false: "$C_{p^2} \times C_p$ and $C_{p^2} \rtimes C_p$ have the same number of elements of each order, so they are isomorphic."

<details>
<summary>Solution</summary>

**Answer.** False. The first part is true; the conclusion is not.

Both groups have one element of order $1$, $p^2 - 1$ of order $p$ and $p^3 - p^2$ of order $p^2$ ([[grp.pgroups.order-p-cubed-invariants]]). But $C_{p^2} \times C_p$ is abelian and $C_{p^2} \rtimes C_p$ is not: there $y x y^{-1} = x^{1+p} \ne x$, since $x$ has order $p^2$. An isomorphism $\varphi$ preserves commutativity, because $\varphi(g)\varphi(h) = \varphi(gh)$ and $\varphi(h)\varphi(g) = \varphi(hg)$, and every pair of elements of the target is of the form $\varphi(g), \varphi(h)$. So the groups are not isomorphic.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** [[grp.pgroups.false-order-statistics-determine-p-cubed]]; [[grp.pgroups.false-modular-distinguished-by-order-statistics]], the same pair one order up; [[grp.pgroups.false-shape-determines-group]], where $D_4$ and $Q_8$ agree in centre, quotient and derived subgroup and are told apart by element orders instead.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** Let $p$ be an odd prime.
(a) Show that $C_{p^2}$ has exactly $p - 1$ automorphisms of order $p$, namely $x \mapsto x^{1 + kp}$ for $k = 1, \ldots, p - 1$.
(b) For each such $k$ let $G_k$ be the semidirect product $C_{p^2} \rtimes C_p$ in which a generator $y$ of $C_p$ acts by $x \mapsto x^{1 + kp}$. Show that all the $G_k$ are isomorphic.

<details>
<summary>Solution</summary>

(a) The automorphisms of $C_{p^2} = \langle x \rangle$ are the maps $x \mapsto x^r$ with $r$ prime to $p$, and composing them multiplies the exponents modulo $p^2$ ([[grp.homs.aut-of-cyclic]]). So the automorphisms of order $p$ correspond to the $r \not\equiv 1 \pmod{p^2}$ with $r^p \equiv 1 \pmod{p^2}$. If $r^p \equiv 1 \pmod{p^2}$ then also modulo $p$, and $r^p \equiv r \pmod p$ by Fermat's theorem ([[grp.cosets.fermat-euler]]), so $r \equiv 1 \pmod p$: $r = 1 + kp$ with $0 \le k < p$, and $k \ne 0$. Conversely, by the binomial theorem $(1 + kp)^p \equiv 1 + p \cdot kp \equiv 1 \pmod{p^2}$, since every later term contains $p^2$; and $1 + kp \not\equiv 1$ for $1 \le k \le p - 1$. So there are exactly $p - 1$.

(b) In $G_k$, with $x$ of order $p^2$ and $y$ of order $p$, let $m$ satisfy $1 \le m \le p - 1$ and $mk \equiv 1 \pmod p$, and put $y' = y^m$. It has order $p$, since $p \nmid m$. Conjugation by $y'$ is conjugation by $y$ done $m$ times, so

$$y' x y'^{-1} = x^{(1 + kp)^m} = x^{1 + mkp} = x^{1 + p} ,$$

using $(1 + kp)^m \equiv 1 + mkp \pmod{p^2}$ (binomial theorem again) and $mkp \equiv p \pmod{p^2}$. By [[grp.pgroups.c-p-squared-by-c-p-recognition]], $G_k \cong G_1$ for every $k$.

**Techniques.** [[tech.expand-one-plus-nilpotent-binomially]], for both congruences; [[tech.change-the-presentation]], replacing the generator $y$ by $y' = y^m$, which generates the same subgroup.

**Where else.** Proof A of [[grp.pgroups.non-abelian-order-p-cubed-odd]], which makes the same change of generator; [[grp.pgroups.false-p-minus-1-modular-groups]]; [[grp.sylow.order-pq]], where the non-abelian group of order $pq$ is unique for the same reason.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** (a) Let $A_p$ be the set of maps $t \mapsto a t + b$ from $\mathbb{Z}/p^2$ to itself with $a \equiv 1 \pmod p$ and $b \in \mathbb{Z}/p^2$. Show that $A_p$ is a group of order $p^3$ under composition, and say which of the five groups of order $p^3$ it is, for odd $p$ and for $p = 2$.
(b) Show that the matrices $\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ over $\mathbb{Z}/p^2$ with $a \equiv 1 \pmod p$ form a group isomorphic to $A_p$.
(c) Which of the five groups is a Sylow $p$-subgroup of $GL_3(\mathbb{F}_p)$? And of the group of all maps $t \mapsto at + b$ of $\mathbb{Z}/p^2$ with $a$ a unit?

<details>
<summary>Solution</summary>

**Answer.** (a) $C_{p^2} \rtimes C_p$ for odd $p$; $D_4$ for $p = 2$. (b) The map sending $t \mapsto at + b$ to the matrix with entries $a, b$ is an isomorphism. (c) $H_p$ ($D_4$ when $p = 2$) for $GL_3(\mathbb{F}_p)$; $A_p$ itself, so again $C_{p^2} \rtimes C_p$ ($D_4$ when $p = 2$), for the affine group.

(a) Write $(a, b)$ for $t \mapsto at + b$. Composing, $(a, b) \circ (c, d)$ sends $t$ to $a(ct + d) + b = act + (ad + b)$, so $(a, b)(c, d) = (ac, ad + b)$. If $a \equiv c \equiv 1 \pmod p$ then $ac \equiv 1$, so $A_p$ is closed; it contains the identity $(1, 0)$; and $(a, b)$ has inverse $(a^{-1}, -a^{-1} b)$, where $a$ is a unit and $a^{-1} \equiv 1 \pmod p$. There are $p$ values $a = 1 + kp$ ($0 \le k < p$) and $p^2$ values of $b$, so $\lvert A_p \rvert = p^3$. Let $\tau = (1, 1)$, the translation $t \mapsto t + 1$, of order $p^2$, and $\sigma = (1 + p, 0)$, of order $p$ because $1 + p$ has order $p$ modulo $p^2$ ([[grp.pgroups.order-p-cubed-models]]). Then $\sigma \tau \sigma^{-1}$ sends $t$ to $(1 + p)\big((1 + p)^{-1} t + 1\big) = t + (1 + p)$, so $\sigma \tau \sigma^{-1} = \tau^{1+p}$. By [[grp.pgroups.c-p-squared-by-c-p-recognition]], $A_p \cong C_{p^2} \rtimes C_p$, for every $p$. For $p = 2$ that group is $D_4$ ([[grp.pgroups.eg-recipes-coincide-at-p-equals-2]]).

(b) $\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}\begin{pmatrix} c & d \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} ac & ad + b \\ 0 & 1 \end{pmatrix}$, which is the rule $(a, b)(c, d) = (ac, ad + b)$ of (a). So the map is a bijective homomorphism.

(c) $\lvert GL_3(\mathbb{F}_p) \rvert = (p^3 - 1)(p^3 - p)(p^3 - p^2) = p^3 (p^3 - 1)(p^2 - 1)(p - 1)$ ([[grp.linear.order-of-gl]]), and the last three factors are prime to $p$, so a Sylow $p$-subgroup has order $p^3$. The unitriangular matrices have order $p^3$ and form one ([[grp.sylow.sylow-of-gl]]); all Sylow $p$-subgroups are conjugate ([[grp.sylow.conjugacy]]), hence isomorphic to $H_p$. The affine group has order $p(p-1) \cdot p^2 = p^3(p - 1)$, so $A_p$, of order $p^3$, is a Sylow $p$-subgroup of it.

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** [[grp.nilpotent.eg-order-p-cubed]], which uses the same model of $C_{p^2} \rtimes C_p$; [[grp.pgroups.pair-unitriangular-over-f3-and-f2]], the model of $H_p$ by matrices; [[grp.sylow.sylow-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims that every non-abelian group of order $8$ is $D_4$. Exactly one step is wrong. Which, and why?

1. Let $G$ be non-abelian of order $8$. Then $Z(G)$ has order $2$, and $G/Z(G)$ has order $4$ and is not cyclic, so it is $V_4$: every commutator and every square of $G$ lies in $Z(G)$.
2. Since commutators are central, $(xy)^2 = x^2 y^2 [y, x]$, and $[y, x]$ can be dropped; so $x \mapsto x^2$ is a homomorphism from $G$ to $Z(G)$.
3. Its kernel $K = \lbrace x : x^2 = e \rbrace$ is therefore a subgroup, and $\lvert K \rvert = 8 / \lvert \text{image} \rvert \ge 8/2 = 4$.
4. If $K = G$, every element squares to $e$ and $G$ is abelian, which it is not. So $\lvert K \rvert = 4$, and an element $x \notin K$ has $x^2 \ne e$, so it has order $4$.
5. $K \cap \langle x \rangle = \lbrace e, x^2 \rbrace$ has two elements and $K$ has four, so some $y \in K$ lies outside $\langle x \rangle$; it has order $2$.
6. $y x y^{-1}$ lies in the normal subgroup $\langle x \rangle$ and has order $4$; it is not $x$, since $G$ is not abelian; so $y x y^{-1} = x^{-1}$.
7. So $G = \langle x \rangle \rtimes \langle y \rangle \cong D_4$.

<details>
<summary>Solution</summary>

**Answer.** Step 2. The identity $(xy)^2 = x^2 y^2 [y, x]$ is right when commutators are central (here $(xy)^2 = x (yx) y = x [y, x] xy\, y = x^2 y^2 [y, x]$), but $[y, x]$ cannot be dropped: in the general formula $(xy)^p = x^p y^p [y, x]^{p(p-1)/2}$ the exponent is $p(p-1)/2 = 1$ at $p = 2$, not a multiple of $p$. In $D_4$ itself, $s$ and $sr$ both square to $e$ but $s \cdot sr = r$ has order $4$, so squaring is not a homomorphism. Step 1 is correct ([[grp.pgroups.non-abelian-order-p-cubed-shape]]), and steps 3 to 7 follow correctly from what precedes them. The conclusion is false: $Q_8$ is non-abelian of order $8$ and is not $D_4$. In $Q_8$ the set $K$ is $\lbrace e, a^2 \rbrace$, so the $y$ of step 5 does not exist.

**Techniques.** [[tech.ask-what-the-proof-used]]: the proof for odd $p$ uses that $p$ divides $p(p-1)/2$, and this step is the one that needs it.

**Where else.** [[grp.pgroups.false-p-th-power-map-homomorphism]]; [[grp.pgroups.false-elements-of-order-p-form-subgroup]]; Exercise 15, which runs the other proof at $p = 2$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.09 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 9.** Let $p$ be odd and let $G$ be non-abelian of order $p^3$ with an element of order $p^2$. The lines below, in the right order, prove $G \cong C_{p^2} \rtimes C_p$. Two lines do not belong: one is true only for $p = 2$ and one is false. Put the others in order.

- **A.** Let $x$ have order $p^2$ and $N = \langle x \rangle$; $N$ has index $p$, so it is normal.
- **B.** The map $g \mapsto g^p$ is a homomorphism from $G$ to $Z(G)$; its kernel $K$ is a subgroup, and since $x \notin K$, $\lvert K \rvert = p^2$.
- **C.** $K \cap N = \langle x^p \rangle$ has $p$ elements, so some $y_0 \in K$ lies outside $N$, and $y_0$ has order $p$.
- **D.** $y_0 x y_0^{-1} = x^r$ for some $r$ prime to $p$, and $y_0^p = e$ gives $r^p \equiv 1 \pmod{p^2}$; by Fermat's theorem $r \equiv 1 \pmod p$.
- **E.** Write $r = 1 + kp$; then $k \not\equiv 0 \pmod p$, since otherwise $y_0$ would commute with $x$ and $G = N\langle y_0 \rangle$ would be abelian.
- **F.** Choose $m$ with $mk \equiv 1 \pmod p$ and put $y = y_0^m$; then $y x y^{-1} = x^{(1+kp)^m} = x^{1+p}$.
- **G.** By the recognition theorem for $C_{p^2} \rtimes C_p$, $G \cong C_{p^2} \rtimes C_p$.
- **H.** $y_0 x y_0^{-1}$ has order $p^2$ and lies in $N$, so it equals $x$ or $x^{-1}$.
- **I.** Every element of $G$ outside $N$ has order $p^2$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F, G. Line H does not belong: an element of order $p^2$ in $N$ is $x^r$ with $r$ prime to $p$, and there are $p^2 - p$ such $r$; only for $p = 2$ is that $\lbrace x, x^{-1} \rbrace$. Line I does not belong: it is false, since $y_0$ lies outside $N$ and has order $p$.

The order is forced. B mentions $x$, introduced in A, and uses $x \notin K$, which needs $x$ of order $p^2$. C uses $N$ from A and $K$ from B. D, E and F each work with the element introduced in the line before (first $y_0$, then $r$, then $k$). G needs the relation of F.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]: lines C to F pick $y_0$ outside the cyclic normal subgroup, write its action as $x \mapsto x^r$, and cut $r$ down by arithmetic.

**Where else.** Proof A of [[grp.pgroups.non-abelian-order-p-cubed-odd]], which these lines are; the proof at $p = 2$, [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]], where line H is the right step; [[grp.pgroups.cyclic-maximal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** Count the subgroups of order $p$ and of order $p^2$ in each non-abelian group of order $p^3$: $H_p$ and $C_{p^2} \rtimes C_p$ for odd $p$, and $D_4$ and $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** $H_p$: $p^2 + p + 1$ and $p + 1$. $C_{p^2} \rtimes C_p$: $p + 1$ and $p + 1$. $D_4$: $5$ and $3$. $Q_8$: $1$ and $3$.

*Order $p$.* A subgroup of order $p$ is $e$ together with $p - 1$ elements of order $p$, and two different ones share only $e$; so the count is the number of elements of order $p$ divided by $p - 1$. $H_p$ has $p^3 - 1$ elements of order $p$, giving $p^2 + p + 1$; $C_{p^2} \rtimes C_p$ has $p^2 - 1$, giving $p + 1$; $D_4$ has $5$ involutions and $Q_8$ has $1$ ([[grp.pgroups.order-p-cubed-invariants]]).

*Order $p^2$.* These have index $p$, so they are exactly the maximal subgroups. In a non-abelian group of order $p^3$, $\Phi(G) = Z(G)$ has order $p$ ([[grp.pgroups.non-abelian-order-p-cubed-shape]]), so $G/\Phi(G)$ is a plane over $\mathbb{F}_p$ and there are $(p^2 - 1)/(p - 1) = p + 1$ maximal subgroups ([[grp.pgroups.maximal-subgroup-count]]). At $p = 2$ that is $3$, for $D_4$ and for $Q_8$.

As [[grp.pgroups.counting-subgroups]] predicts, every count is $1$ modulo $p$.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.pgroups.eg-groups-of-order-27]]; [[grp.pgroups.subgroups-of-order-p-squared-group]], the same count one order down; [[grp.pgroups.counting-elements-of-order-p]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.11 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 11.** Let $p$ be odd and let $G$ be a group of order $p^3$ that has an element of order $p^2$ and more than one subgroup of order $p$. Prove that $G$ has exactly $p + 1$ subgroups of order $p$. Does the same hold for $p = 2$?

<details>
<summary>Solution</summary>

Let $K = \lbrace g \in G : g^p = e \rbrace$. We show $K$ is a subgroup isomorphic to $C_p \times C_p$. Every subgroup of order $p$ lies in $K$, and every subgroup of order $p$ of $K$ is one of $G$, so then $G$ has as many subgroups of order $p$ as $C_p \times C_p$, which is $p + 1$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]).

$G$ is not cyclic: a cyclic group has only one subgroup of order $p$. So no element has order $p^3$, and with an element of order $p^2$ the exponent is $p^2$.

*If $G$ is abelian*, it is an abelian group of order $p^3$ and exponent $p^2$, so $G \cong C_{p^2} \times C_p$ ([[grp.pgroups.abelian-order-p-cubed]]), and $K = \Omega_1(G)$ is a subgroup of order $p^2$ by part 4 of [[grp.pgroups.omega-and-p-th-powers]] (two cyclic factors).

*If $G$ is not abelian*, $K$ is a subgroup of order $p^2$ because the exponent is $p^2$ ([[grp.pgroups.omega-of-order-p-cubed]]).

In both cases $K$ has order $p^2$ and exponent $p$, so $K \cong C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]).

*$p = 2$.* No. $D_4$ has an element of order $4$ and five subgroups of order $2$, not $3$. (The other group that qualifies, $C_4 \times C_2$, has $3$.) The proof breaks where it uses that $K$ is a subgroup: in $D_4$ the six elements with $g^2 = e$ are not one.

**Techniques.** [[tech.count-elements-by-order]].

**Where else.** [[grp.pgroups.subgroups-of-order-p-squared-group]]; [[grp.pgroups.unique-subgroup-of-order-p]], the case of exactly one subgroup of order $p$; [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]], which for odd $p$ finds a normal $C_p \times C_p$ in any non-cyclic $p$-group, as $K$ is here.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.12 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 12.** Find two non-isomorphic $p$-groups, for some odd prime $p$, with the same number of elements of each order, and of the least possible order. Show that no smaller order works.

<details>
<summary>Solution</summary>

**Answer.** Order $27$: $H_3$ and $C_3^3$ (each with $26$ elements of order $3$), or $C_9 \rtimes C_3$ and $C_9 \times C_3$ (each with $8$ of order $3$ and $18$ of order $9$). Each pair consists of an abelian and a non-abelian group, so the two are not isomorphic ([[grp.pgroups.eg-groups-of-order-27]]).

*Nothing smaller.* The odd prime powers below $27$ are $3, 5, 7, 11, 13, 17, 19, 23$ and $9, 25$. A group of prime order $p$ is cyclic, so there is only one up to isomorphism. A group of order $p^2$ is $C_{p^2}$, with $p - 1$ elements of order $p$, or $C_p \times C_p$, with $p^2 - 1$ ([[grp.pgroups.order-p-squared-classification]]); these numbers differ. So no two non-isomorphic groups of these orders have the same counts.

**Techniques.** [[tech.distinguish-by-an-invariant]]: commutativity separates groups that the element counts do not.

**Where else.** [[grp.pgroups.false-order-statistics-determine-p-cubed]]; [[grp.pgroups.false-modular-distinguished-by-order-statistics]], the smallest such pair of $2$-groups, at order $16$; [[grp.pgroups.order-16-invariants]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.13 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 13.** Find the orders of the automorphism groups of $C_{p^3}$, $C_{p^2} \times C_p$ and $C_p^3$.

<details>
<summary>Solution</summary>

**Answer.** $p^2(p - 1)$; $p^3 (p - 1)^2$; $(p^3 - 1)(p^3 - p)(p^3 - p^2)$.

*$C_{p^3}$.* Its automorphisms are the maps $x \mapsto x^r$ with $r$ a unit modulo $p^3$ ([[grp.homs.aut-of-cyclic]]); there are $p^3 - p^2 = p^2(p - 1)$ units.

*$C_p^3$.* Its automorphisms are the invertible linear maps of $\mathbb{F}_p^3$ ([[grp.pgroups.elementary-abelian-automorphisms]]), so there are $\lvert GL_3(\mathbb{F}_p) \rvert = (p^3 - 1)(p^3 - p)(p^3 - p^2)$ ([[grp.linear.order-of-gl]]).

*$C_{p^2} \times C_p$.* Let $a = (1, 0)$, of order $p^2$, and $b = (0, 1)$, of order $p$; every element is $ia + jb$ for exactly one $i$ modulo $p^2$ and $j$ modulo $p$. An automorphism $\alpha$ is determined by $a' = \alpha(a)$ and $b' = \alpha(b)$. They must satisfy: $a'$ has order $p^2$; $b'$ has order $p$; and $b' \notin \langle a' \rangle$, since otherwise the image $\langle a', b' \rangle$ would be $\langle a' \rangle$, of order $p^2$. Conversely, given such $a', b'$, the map $ia + jb \mapsto ia' + jb'$ is well defined (because $p^2 a' = 0$ and $p b' = 0$), is a homomorphism (the group is abelian), and its image $\langle a' \rangle + \langle b' \rangle$ has $p^2 \cdot p$ elements because $\langle a' \rangle \cap \langle b' \rangle = 0$ (a subgroup of $\langle b' \rangle$, of prime order, that is not all of it). So it is an automorphism.

Count the pairs. $a'$: any of the $p^3 - p^2$ elements of order $p^2$. $b'$: an element with $pb' = 0$ outside $\langle a' \rangle$. The elements with $pb' = 0$ form $\Omega_1$, of order $p^2$ ([[grp.pgroups.omega-and-p-th-powers]]), and $\Omega_1 \cap \langle a' \rangle$ is the subgroup of order $p$ of $\langle a' \rangle$; so there are $p^2 - p$ choices. In all $(p^3 - p^2)(p^2 - p) = p^3 (p - 1)^2$. For $p = 2$ this is $8$, the order of $\operatorname{Aut}(C_4 \times C_2) \cong D_4$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]; [[tech.count-by-successive-choices]].

**Where else.** [[grp.pgroups.aut-of-small-p-groups]]; [[grp.pgroups.order-of-aut-divides]], whose bound these orders meet or divide; Exercise 17, the same count for $H_p$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Prove that for every prime $p$, $H_p$ is a semidirect product $N \rtimes \langle X \rangle$ in which $N \cong C_p \times C_p$, $X = (1, 0, 0)$ has order $p$, and conjugation by $X$ acts on $N$, viewed as the plane $\mathbb{F}_p^2$, by a shear $(u, v) \mapsto (u, u + v)$. Which group of order $8$ is $H_2$?

<details>
<summary>Solution</summary>

Let $N = \lbrace (0, b, c) : b, c \in \mathbb{F}_p \rbrace$. The rule $(0, b, c)(0, b', c') = (0, b + b', c + c' + 0 \cdot b') = (0, b + b', c + c')$ shows that $N$ is a subgroup, and that $(0, b, c) \mapsto (b, c)$ is an isomorphism from $N$ to $\mathbb{F}_p^2$ under addition; so $N \cong C_p \times C_p$. It has index $p$, so it is normal ([[grp.pgroups.maximal-subgroups]]).

$X^k = (k, 0, 0)$, so $X$ has order $p$ and $\langle X \rangle \cap N = \lbrace e \rbrace$. Then $N \langle X \rangle$ has $p^2 \cdot p = p^3$ elements, so it is $H_p$, and $H_p = N \rtimes \langle X \rangle$ ([[grp.products.internal-semidirect-product]]).

The action: $X (0, b, c) = (1, b, c + b)$, and $(1, b, c + b) X^{-1} = (1, b, b + c)(-1, 0, 0) = (0, b, b + c)$. So conjugation by $X$ sends $(b, c)$ to $(b, b + c)$: a shear, fixing the line $b = 0$ (the centre) pointwise.

For $p = 2$ this gives $H_2 \cong C_2^2 \rtimes C_2$ with a shear; by the pair, $H_2 \cong D_4$. In $D_4$ this is the decomposition with $N$ one of the two Klein four-subgroups and $X$ a reflection outside it.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** Case 2 of Proof B of [[grp.pgroups.non-abelian-order-p-cubed-odd]], which finds this shear in an arbitrary group of exponent $p$; [[grp.pgroups.false-odd-analogue-of-q8]]; [[grp.linear.unitriangular-group]], where the same subgroups appear for $n \times n$ matrices.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $G$ be a non-abelian group of order $8$ and let $x \in G$ have order $4$.
(a) Show that every $b \notin \langle x \rangle$ satisfies $b x b^{-1} = x^{-1} = x^{1 + 2}$, and that $(x^s b)^2 = b^2$ for every integer $s$.
(b) Deduce that either every element outside $\langle x \rangle$ has order $2$, or every one has order $4$, and that $G \cong D_4$ in the first case and $G \cong Q_8$ in the second.
(c) For odd $p$, if $x$ has order $p^2$ in a non-abelian group of order $p^3$ and $b \notin \langle x \rangle$ acts by $x \mapsto x^{1+p}$, then $(x^s b)^p = x^{s(1 + r + \cdots + r^{p-1})} b^p$ with $r = 1 + p$, and a suitable $s$ makes $x^s b$ have order $p$. Compute $1 + r$ for $p = 2$ and explain why no choice of $s$ helps there.

<details>
<summary>Solution</summary>

(a) $\langle x \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]), and $b x b^{-1}$ is an element of order $4$ in it: $x$ or $x^3 = x^{-1}$. If it were $x$, $b$ would commute with $x$, and $G = \langle x, b \rangle$ (the subgroup generated strictly contains $\langle x \rangle$, of index $2$) would be abelian. So $b x b^{-1} = x^{-1}$, and $x^{-1} = x^3 = x^{1+2}$. Then $b x^s b^{-1} = x^{-s}$, and

$$(x^s b)^2 = x^s (b x^s b^{-1}) b^2 = x^s x^{-s} b^2 = b^2 .$$

(b) The elements outside $\langle x \rangle$ are the $x^s b$, $0 \le s < 4$, for one fixed $b$, and by (a) they all have square $b^2$. Also $b^2 \in \langle x \rangle$ (the quotient has order $2$) and $b^2$ commutes with $b$ while $b$ inverts $\langle x \rangle$, so $b^2 = b^{-2}$ and $b^2 \in \lbrace e, x^2 \rbrace$. If $b^2 = e$, all four have order $2$; if $b^2 = x^2$, all four have square $x^2 \ne e$ and order $4$. In the first case $G = \langle x \rangle \rtimes \langle b \rangle$ with $b$ inverting $x$, which is $D_4$; in the second, $G$ has the rules of $Q_8$: $x$ of order $4$, $b^2 = x^2$, $b x b^{-1} = x^{-1}$. In each case every element is $x^i b^j$ in one way, multiplied by $(x^i b^j)(x^k b^l) = x^{i + (-1)^j k} b^{j+l}$ with $b^2$ rewritten, and the same holds for $r, s$ in $D_4$ and $A, B$ in $Q_8$; matching normal forms gives the isomorphism.

(c) For $p = 2$, $r = 3$ and $1 + r = 4 \equiv 0 \pmod 4$. So $(x^s b)^2 = x^{4s} b^2 = b^2$ for every $s$: multiplying $b$ by a power of $x$ never changes its square. For odd $p$ the sum is $p$ modulo $p^2$, and $x^{sp}$ can cancel $b^p = x^{pj}$ by taking $s = -j$. At $p = 2$, if $b^2 = x^2$ the square cannot be removed, and the group is $Q_8$, which has no element of order $2$ outside $\langle x \rangle$.

**Techniques.** [[tech.take-an-outside-element-and-find-its-relations]]; [[tech.rewrite-to-a-normal-form]] in (b).

**Where else.** Case 1 of Proof B of [[grp.pgroups.non-abelian-order-p-cubed-odd]], which this exercise runs at $p = 2$; [[grp.pgroups.false-q8-is-split]]; [[grp.pgroups.dihedral-quaternion-semidihedral]], where the same alternative $y^2 = e$ or $y^2 = x^{2^{n-2}}$ appears at every order $2^n$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) For each of the five groups of order $p^3$, for odd $p$ and for $p = 2$, find the order of the subgroup generated by the elements of order $p$. Which of the groups are generated by elements of order $p$?
(b) Which of them have every proper subgroup abelian?
(c) State and prove a characterisation of the groups of order $p^3$ generated by two elements of order $p$.
(d) Does the answer to (b) say anything about groups of order $p^4$?

<details>
<summary>Solution</summary>

(a) For odd $p$: $C_{p^3}$: $p$ (its elements of order $p$ lie in its unique subgroup of order $p$); $C_{p^2} \times C_p$: $p^2$ (they lie in $\Omega_1$, of order $p^2$, and $p^2 - 1$ of them generate it); $C_p^3$: $p^3$; $H_p$: $p^3$ (exponent $p$); $C_{p^2} \rtimes C_p$: $p^2$ (they lie in the subgroup $K$ of [[grp.pgroups.omega-of-order-p-cubed]], of order $p^2$). For $p = 2$: $C_8$: $2$; $C_4 \times C_2$: $4$; $C_2^3$: $8$; $D_4$: $8$ (two reflections generate it); $Q_8$: $2$ (one involution). So the groups generated by elements of order $p$ are $C_p^3$ and $H_p$; at $p = 2$, $C_2^3$ and $D_4 = H_2$.

(b) All five. A proper subgroup has order at most $p^2$, so it is abelian ([[grp.pgroups.order-p-squared]]). The two non-abelian groups are therefore *minimal non-abelian*: non-abelian, with all proper subgroups abelian.

(c) *Claim.* For every prime $p$, a group of order $p^3$ is generated by two elements of order $p$ if and only if it is isomorphic to $H_p$. *Proof.* If $G \cong H_p$, then $G$ is generated by the images of $X = (1, 0, 0)$ and $Y = (0, 1, 0)$, which have order $p$: by [[grp.pgroups.order-p-cubed-models]] every element of $H_p$ is $X^a Y^b Z^c$ with $Z = [X, Y] \in \langle X, Y \rangle$. (At $p = 2$, in $D_4$, two reflections such as $s$ and $sr$ do the same.) Conversely, let $G = \langle u, v \rangle$ with $u, v$ of order $p$. If $G$ were abelian, every element would be $u^i v^j$, so $\lvert G \rvert \le p^2$; hence $G$ is not abelian. For odd $p$: $u$ and $v$ lie in the subgroup $K$ of elements of order dividing $p$ ([[grp.pgroups.omega-of-order-p-cubed]]), so $K = G$, $G$ has exponent $p$, and $G \cong H_p$ ([[grp.pgroups.non-abelian-order-p-cubed-odd]]). For $p = 2$: $G$ is $D_4$ or $Q_8$, and $Q_8$ has only one involution, so it is not generated by two; $G \cong D_4 \cong H_2$.

(d) It shows the property is special to order $p^3$. At order $p^4$, $C_p \times H_p$ has the non-abelian proper subgroup $\lbrace e \rbrace \times H_p$. But minimal non-abelian groups of order $p^4$ exist: for instance $M_{16} = C_8 \rtimes C_2$, with $y x y^{-1} = x^5$, is non-abelian and its three subgroups of order $8$ are abelian. A reader may go on to ask which $p$-groups are minimal non-abelian; the groups of this lesson are the smallest ones, and each of them is generated by two elements, as every minimal non-abelian group must be (a non-abelian group needs two non-commuting elements, and they already generate a non-abelian subgroup).

**Techniques.** [[tech.tabulate-and-guess]]: the table of (a) suggests the claim of (c).

**Where else.** [[grp.pgroups.eg-groups-of-order-27]]; [[grp.pgroups.modular-group]], the family that $M_{16}$ belongs to; [[grp.pgroups.false-all-proper-subgroups-cyclic]], a stronger property that only $Q_8$ has.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.17 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 17.** Let $p$ be odd. Prove that $\lvert \operatorname{Aut}(H_p) \rvert = p^2 (p^2 - 1)(p^2 - p)$, in two ways: by counting pairs of non-commuting elements, and through $H_p / \Phi(H_p)$. Does the formula hold for $p = 2$?

<details>
<summary>Solution</summary>

*Automorphisms are pairs.* An automorphism $\alpha$ is determined by $(\alpha(X), \alpha(Y))$, since $X, Y$ generate $H_p$; and since $X, Y$ do not commute, neither do $\alpha(X), \alpha(Y)$. Conversely let $u, v \in H_p$ not commute. Then $z = [u, v] \ne e$; it lies in $Z(H_p)$, because $H_p / Z(H_p)$ has order $p^2$ and so is abelian; and $u^p = v^p = z^p = e$ because $H_p$ has exponent $p$ ([[grp.pgroups.order-p-cubed-invariants]]). By [[grp.pgroups.heisenberg-recognition]] there is an isomorphism $\psi: H_p \to H_p$ with $\psi(u) = X$ and $\psi(v) = Y$, and $\psi^{-1}$ is an automorphism with $X \mapsto u$, $Y \mapsto v$. So $\lvert \operatorname{Aut}(H_p) \rvert$ is the number of ordered non-commuting pairs.

*First count.* The number of ordered commuting pairs in a finite group $G$ is $\lvert G \rvert$ times the number of conjugacy classes ([[grp.actions.orbit-counting]], for $G$ acting on itself by conjugation: the pairs $(g, h)$ with $gh = hg$ are the pairs with $h$ fixed by $g$). $H_p$ has $p^2 + p - 1$ classes ([[grp.pgroups.non-abelian-order-p-cubed-shape]]). So the number of non-commuting pairs is

$$p^6 - p^3 (p^2 + p - 1) = p^3 (p^3 - p^2 - p + 1) = p^3 (p - 1)(p^2 - 1) = p^2 (p^2 - 1)(p^2 - p) .$$

*Second count.* A pair $(u, v)$ is non-commuting exactly when it generates $H_p$: a non-commuting pair generates a non-abelian subgroup, which has order $p^3$; a generating pair cannot commute, as $H_p$ is not abelian. By Burnside's basis theorem ([[grp.pgroups.burnside-basis]]), $(u, v)$ generates exactly when its image in $V = H_p / \Phi(H_p)$, a plane over $\mathbb{F}_p$ since $\Phi(H_p) = Z(H_p)$ has order $p$, is a basis. There are $(p^2 - 1)(p^2 - p)$ ordered bases of $V$, and each element of $V$ has $p$ preimages, so there are $p^2 (p^2 - 1)(p^2 - p)$ generating pairs. The two counts agree. For $p = 3$: $9 \cdot 8 \cdot 6 = 432$.

*$p = 2$.* No: the formula gives $4 \cdot 3 \cdot 2 = 24$, but $H_2 \cong D_4$ has $8$ automorphisms ([[grp.pgroups.aut-of-small-p-groups]]). The first step fails: a non-commuting pair of $D_4$ may contain an element of order $4$, and then the hypothesis $u^2 = v^2 = e$ of the recognition theorem fails. There are $24$ non-commuting pairs, but only those $(u, v)$ that can be the image of $(X, Y)$, both of order $2$ with product of order $4$, give automorphisms: $4 \cdot 2 = 8$ of them.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]; [[tech.do-linear-algebra-over-fp]] in the second count.

**Where else.** Exercise 13; [[grp.pgroups.aut-acts-on-frattini-quotient]], which for $H_p$ gives a map $\operatorname{Aut}(H_p) \to GL_2(\mathbb{F}_p)$; by the second count it is onto, so its kernel has order $p^2$, the bound $p^{d(n-d)}$ of that theorem; [[grp.pgroups.maximal-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.order-p-cubed.18 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 18.** Fill in the missing step. Let $G$ be non-abelian of order $8$, $a \in G$ of order $4$, $b \notin \langle a \rangle$, with $b a^i b^{-1} = a^{-i}$ for all $i$, and $b^2 = a^k$ for some $k$.

1. $b$ commutes with $b^2$, so $b\, b^2\, b^{-1} = b^2$.
2. ...
3. Hence $a^k = a^{-k}$, so $2k \equiv 0 \pmod 4$ and $b^2 \in \lbrace e, a^2 \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** Step 2: since $b^2 = a^k$ lies in $\langle a \rangle$, and conjugation by $b$ inverts every element of $\langle a \rangle$, $b\, b^2\, b^{-1} = (a^k)^{-1} = a^{-k}$. Together with step 1 this gives $a^k = b^2 = a^{-k}$, which is step 3; and $2k \equiv 0 \pmod 4$ means $k \equiv 0$ or $2 \pmod 4$.

**Techniques.** None from the registry. The step computes one conjugate in two ways from the two facts given.

**Where else.** [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]], where this is the step that leaves two cases; [[grp.pgroups.dihedral-quaternion-semidihedral]]; the abelian analogue in [[grp.pgroups.abelian-order-p-cubed.proof-split-off-an-element-of-largest-order]], where $b^p$ is placed in the subgroup of order $p$.

</details>

## Techniques in this lesson

**[[tech.separate-existence-completeness-distinctness]]: split a classification into three claims.** Used in [[grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity]]. Where else: [[grp.pgroups.order-p-squared-classification]]; [[grp.pgroups.extraspecial-classification]]; [[grp.classification.order-8]].

**[[tech.split-cases-by-largest-element-order]]: divide by the exponent.** Used in the first proof of the abelian case (exponent $p^3$, $p^2$, $p$), in Proof A of the odd case (exponent $p$ or $p^2$, read off the kernel of the $p$-th power map) and in the proof at $p = 2$ (no element of order $8$, not all of order $2$). Where else: [[grp.pgroups.order-p-squared-classification.proof-split-by-largest-element-order]]; [[grp.pgroups.order-16-list.proof-outline-by-largest-element-order]].

**[[tech.split-off-an-element-of-maximal-order]]: an element of largest order has a complement.** Used in the first proof of the abelian case, with the correction $c = b a^{-j}$. Where else: the proof of [[grp.abelian.finite-structure]]; [[grp.pgroups.elementary-abelian-classification.proof-split-off-a-cyclic-factor]].

**[[tech.compute-with-central-commutators]]: when commutators are central, move them to the end.** Used in the proof of [[grp.pgroups.heisenberg-recognition]] ($y^b x^a = z^{-ab} x^a y^b$), and behind Proof A of the odd case through the $p$-th power map; the flaw of Exercise 8 is a misuse of it. Where else: [[grp.pgroups.class-two-identities]]; [[grp.pgroups.extraspecial-symplectic-form]].

**[[tech.rewrite-to-a-normal-form]]: push every word into a fixed shape and count.** Used in both recognition theorems ($x^a y^b z^c$ and $x^a y^b$), in the proof at $p = 2$ and in Exercise 15(b). Where else: [[grp.free.heisenberg-presentation]]; [[grp.pgroups.cyclic-maximal-subgroup]].

**[[tech.take-an-outside-element-and-find-its-relations]]: pick an element outside a cyclic normal subgroup and pin down its action and its power.** Used in Proof A (the element $y_0$), in Case 1 of Proof B (the element $b$), in the proof at $p = 2$, and in Exercises 9 and 15. Where else: [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]]; [[grp.classification.order-2p]].

**[[tech.change-the-presentation]]: replace a generator by another one that generates the same subgroup.** Used in Proof A ($y = y_0^m$), in Case 1 of Proof B ($b_1 = b^m$), in Exercise 6 ($y' = y^m$) and in the witness of [[grp.pgroups.false-p-minus-1-modular-groups]]. Where else: [[grp.sylow.order-pq]], where the generator $b$ is replaced by $b^k$; [[grp.zoo.dn]], where $r, s$ are replaced by the two reflections $s, sr$.

**[[tech.expand-one-plus-nilpotent-binomially]]: expand $(1 + N)^k$ when $N$ is nilpotent or divisible by $p$.** Used in the pair and Exercise 3 ($(I + N)^p$ with $N^3 = 0$), in the definition ($(1 + p)^p \equiv 1 \pmod{p^2}$), in Proofs A and B ($(1 + kp)^m \equiv 1 + mkp$) and in Exercise 6. Where else: [[grp.pgroups.units-mod-prime-power.proof-binomial-expansion-of-1-plus-p]]; [[grp.linear.false-unitriangular-has-exponent-p]].

**[[tech.do-linear-algebra-over-fp]]: treat an elementary abelian group as a vector space.** Used in Case 2 of Proof B (the shear) and in the second count of Exercise 17. Where else: [[grp.pgroups.burnside-basis]]; [[grp.pgroups.extraspecial-symplectic-form]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves.** Used in every distinctness argument (commutativity, exponent, number of involutions), in the false statement on order statistics and in Exercises 5 and 12. Where else: [[grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p]]; [[grp.pgroups.extraspecial-classification]].

**[[tech.count-elements-by-order]]: sort the elements by order.** Used in the proof of the invariants and in Exercises 1, 2, 10 and 11. Where else: [[grp.pgroups.subgroups-of-order-p-squared-group.proof-count-elements-of-order-p]]; [[grp.pgroups.order-16-invariants]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup meeting it only in $e$, with product $G$.** Used in the first proof of the abelian case, in the false statement on odd analogues of $Q_8$ and in Exercise 14. Where else: [[grp.pgroups.order-p-squared.proof-two-normal-subgroups-of-order-p]]; [[grp.products.internal-semidirect-product]].

**[[tech.rule-out-a-complement-by-element-orders]]: no complement when the needed elements already lie in the normal subgroup.** Used in [[grp.pgroups.false-q8-is-split]]. Where else: [[grp.pgroups.false-order-16-all-split]]; [[grp.products.complement]].

**[[tech.pin-down-a-map-by-generator-images]] and [[tech.count-by-successive-choices]]: count automorphisms by the images of generators.** Used in Exercises 13 and 17. Where else: [[grp.pgroups.aut-of-small-p-groups]]; [[grp.pgroups.elementary-abelian-automorphisms.proof-columns-form-a-basis]].

**[[tech.realise-inside-a-concrete-group]]: model a group by matrices or affine maps.** Used in Exercise 7 (affine maps and $2 \times 2$ matrices over $\mathbb{Z}/p^2$, unitriangular $3 \times 3$ matrices). Where else: [[grp.nilpotent.eg-order-p-cubed]]; [[grp.zoo.q8]].

**[[tech.search-the-small-groups-first]].** Used in Exercise 4(a), where the cyclic group is the witness. Where else: [[grp.pgroups.false-q8-is-split]]; [[grp.pgroups.false-shape-determines-group]].

**[[tech.ask-what-the-proof-used]].** Used in Exercise 8, which locates the use of "$p$ odd". Where else: [[grp.pgroups.false-heisenberg-exponent-p-for-all-p]]; [[grp.pgroups.false-omega-subgroup-beyond-order-p-cubed]].

**[[tech.tabulate-and-guess]].** Used in Exercise 16. Where else: [[grp.pgroups.eg-groups-of-order-27]]; [[grp.pgroups.order-16-invariants]].

Exercise 18 uses none of these techniques, and Exercise 4(b) combines two theorems without one; each says so in its solution.

## Connections

- **What the classification uses.** For the abelian groups, only the splitting step of the structure theorem ([[grp.abelian.finite-structure]]), done once by hand. For the non-abelian groups with $p$ odd, Proof A uses the lesson on class two: that commutators are central ([[grp.pgroups.non-abelian-order-p-cubed-shape]]) and that the $p$-th power map is a homomorphism ([[grp.pgroups.p-th-power-map-class-two]]); Proof B uses, besides the two recognition theorems and arithmetic modulo $p^2$ (the automorphisms of $C_{p^2}$, [[grp.homs.aut-of-cyclic]], and Fermat's theorem, [[grp.cosets.fermat-euler]]), only that maximal subgroups are normal of index $p$ ([[grp.pgroups.maximal-subgroups]]), that groups of order $p^2$ are abelian and are $C_{p^2}$ or $C_p \times C_p$ ([[grp.pgroups.order-p-squared]], [[grp.pgroups.order-p-squared-classification]]), and linear algebra over $\mathbb{F}_p$ ([[grp.pgroups.elementary-abelian]]). Both end in one of two recognition theorems, which identify a group by the relations of two generators and a normal form.
- **What it specialises to and what generalises it.** The case $p = 2$ is the list of groups of order $8$ ([[grp.classification.order-8]]). The non-abelian groups of order $p^3$ are the extraspecial groups of the smallest order, and the classification of extraspecial groups ([[grp.pgroups.extraspecial-classification]]) generalises the odd case: two groups of each order $p^{1+2n}$, told apart by exponent. The groups with a cyclic subgroup of index $p$ ([[grp.pgroups.cyclic-maximal-subgroup]]) generalise $C_{p^2} \rtimes C_p$ (as $M_{p^n}$) and the pair $D_4$, $Q_8$ (as the dihedral and generalised quaternion groups); Proof B of the odd case is the first instance of that theorem's proof.
- **What uses it.** The nilpotency class of each group of order $p^3$ ([[grp.nilpotent.eg-order-p-cubed]]); the outline of the groups of order $16$ ([[grp.pgroups.order-16-list]]); the unitriangular groups ([[grp.linear.unitriangular-group]]), whose $3 \times 3$ case is $H_p$.
- **What it is easily confused with.** Equal numbers of elements of each order do not make two groups of order $p^3$ isomorphic ([[grp.pgroups.false-order-statistics-determine-p-cubed]]), though they do at orders $p^2$ and $8$. The unitriangular group has exponent $p$ only for odd $p$ ([[grp.pgroups.false-heisenberg-exponent-p-for-all-p]]). $Q_8$ has no analogue for odd $p$ ([[grp.pgroups.false-odd-analogue-of-q8]]), and the $p - 1$ semidirect products $C_{p^2} \rtimes C_p$ are one group ([[grp.pgroups.false-p-minus-1-modular-groups]]). The elements of order dividing $p$ form a subgroup in every group of order $p^3$ for odd $p$, but not always at $p = 2$ ($D_4$) and not always at order $p^4$ ([[grp.pgroups.false-omega-subgroup-beyond-order-p-cubed]]).
- No connection was looked for outside group theory.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, examined all 46 units, which are now marked `attacked`, together with the front matter, the Techniques section, the Connections and this Check record. It re-derived every proof step by step: the abelian case both ways, both recognition theorems, the theorem on the elements of order dividing $p$, Proofs A and B of the odd case in every sub-case (including $T^2 = 0$ and $1 + r + \cdots + r^{p-1} \equiv p \pmod{p^2}$), the proof at $p = 2$, the assembly of the theorem and the proof of the invariants. Its own brute force confirmed the classification for $p = 2, 3, 5$ (every cyclic extension of $C_{p^2}$ or $C_p \times C_p$ by $C_p$ is isomorphic to exactly one of the five groups), that the five are pairwise non-isomorphic, that $H_2 \cong C_4 \rtimes C_2 \cong D_4$, both tables of invariants, the examples of orders $8$, $27$ and $125$, and the concrete claims of the pair and of Exercises 3(b), 4, 6, 7, 8, 11, 13, 16(a) and 17, of $M_{16}$ against $C_8 \times C_2$, of $C_3 \wr C_3$ and of the exponent of the unitriangular group of degree $4$ over $\mathbb{F}_3$. It found no error and no gap. It raised eleven objections, about wording, notation, citations and the scope of the script; none is open and no unit is disputed.

1. `grp.pgroups.order-p-cubed.proof-distinct-by-exponent-and-commutativity`, the paragraph comparing the two proofs (unclear): "for odd $p$ the outside element need not invert anything" understates the fact. Fixed: the paragraph now says that for odd $p$ no element of a $p$-group inverts a non-identity element, and proves it (conjugating $p^k$ times, an odd number, gives $x = x^{-1}$, so $x^2 = e$ and $x = e$).
2. `grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4` (nit): the letter $k$ was both the exponent in $b^2 = a^k$ and a free exponent in the product rule. Fixed: the free exponent is now $u$.
3. The same unit (nit): it is a proof of the main theorem but proves only the part for $p = 2$, and did not say so at the start. Fixed: a sentence after the idea says that it covers the non-abelian groups of order $8$ and that the abelian ones come from [[grp.pgroups.abelian-order-p-cubed]].
4. `grp.pgroups.pair-unitriangular-over-f3-and-f2` (nit): $a$ and $b$ were first matrix entries and then two elements of the group. Fixed: the elements are now $u = (1, 1, 0)$ and $v = (1, 0, 0)$, here and in [[grp.pgroups.eg-recipes-coincide-at-p-equals-2]], which refers to them; the pair also says that $u$ and $v$ play the parts of $r$ and $s$.
5. `grp.pgroups.false-odd-analogue-of-q8` (unclear): it ended "the statement is true only at $p = 2$", though the statement begins "for odd $p$". Fixed: "the analogous statement at $p = 2$ is true, with $Q_8$; for odd $p$ it is false".
6. `grp.pgroups.false-omega-subgroup-beyond-order-p-cubed` (nit): "groups of order $p^3$ are covered by the theorem", but the theorem covers only the non-abelian ones. Fixed: the abelian ones (and the groups of order $p$ and $p^2$) are covered by [[grp.pgroups.omega-and-p-th-powers]], the non-abelian ones by [[grp.pgroups.omega-of-order-p-cubed]].
7. `x.grp.pgroups.order-p-cubed.16`, part (c) (nit): it asks for a characterisation but the solution proved one direction. Fixed: the claim is now "if and only if", with the converse that $H_p = \langle X, Y \rangle$ with $X$, $Y$ of order $p$ (in $D_4$, for instance $s$ and $sr$). The script now asserts that $H_p = \langle X, Y \rangle$ for $p = 2, 3, 5$, and that among the five groups only $H_p$ is generated by two elements of order $p$, for $p = 2, 3$.
8. Front matter `assumes` (nit): several reasons did not match the Uses lines. Fixed: [[grp.pgroups.order-p-squared]] now names the recognition theorem for $H_p$ only, Proofs A and B and Exercises 4(b) and 16(b); [[grp.pgroups.non-abelian-order-p-cubed-shape]] no longer names Exercise 2, and names step 1 of Exercise 8, the example of order $27$ and Exercise 17; [[grp.pgroups.centraliser-sandwich]] adds Proof A and Exercise 2; [[grp.pgroups.maximal-subgroups]] adds Exercise 14; [[grp.cosets.index-two-normal]] adds Exercise 15(a).
9. Techniques section, [[tech.change-the-presentation]] (nit): the entry gave $y = y_0^m$ for Proof B, where the change is $b_1 = b^m$, and its "Where else" named a unit of this lesson. Fixed: Proof A, Case 1 of Proof B, Exercise 6 and the witness of [[grp.pgroups.false-p-minus-1-modular-groups]] are listed as uses with their substitutions, and "Where else" now names [[grp.sylow.order-pq]] and [[grp.zoo.dn]].
10. Connections (nit): the first bullet said Proof B uses "only" three things, leaving out the recognition theorems, the classification of groups of order $p^2$, the automorphisms of $C_{p^2}$ and Fermat's theorem; the last bullet's "not at $p = 2$ and not at order $p^4$" read as "never". Fixed: the first bullet now lists all of these; the last says "not always at $p = 2$ ($D_4$) and not always at order $p^4$".
11. This Check record (suggestion): completeness of the classification was checked by no script for any $p$. Fixed: the script now checks it for $p = 2, 3, 5$, as described under **Script** below, and the main theorem's `script` mark now covers completeness for those three primes; for other $p$ it rests on the proofs.

**Script.** `checks/order_p_cubed.py` builds every group as a set of elements with an explicit multiplication (and checks associativity where the group is small) and prints one line per unit. A general proof is not a concrete claim; for a claim about a family indexed by $p$, the script asserts the members listed below and the rest rests on the proof, and that is what `script` means on such a unit. Checks of a general theorem on sample groups are instances and are listed separately.

- Units marked `script`, with the members asserted: the pair ($p = 3$ and $p = 2$, including the explicit isomorphism with $D_4$); the definition (that $1 + p$ has order $p$ modulo $p^2$ and the solutions of $r^p \equiv 1$ are $1 + kp$, for $p = 2, 3, 5, 7, 11$; the formulas for $X^a Y^b Z^c$, $[X, Y]$ and the centre, and the generators of $C_{p^2} \rtimes C_p$, for $p = 2, 3, 5$; the rules for $r, s$ in $D_4$ and for $A, B$ in $Q_8$, as matrices); the main theorem's concrete claims (orders, commutativity, exponents, involutions) and its completeness, both for $p = 2, 3, 5$ (see the paragraph on completeness below); the table of invariants for $p = 3, 5$ and the table for $p = 2$; the examples of order $27$ and order $8$ and the coincidence of the recipes at $p = 2$; the witnesses of all six false statements (for the order statistics and for splitting, $p = 3, 5$; for the $p - 1$ groups, the isomorphisms for $p = 3, 5$ and every $k$; the wreath product of order $81$); and Exercises 1 to 18: element and subgroup counts for orders $8$, $27$, $125$; the element orders of $H_2$; the chain of subgroups of $C_{p^3}$ and the abelian subgroups of index $p$ ($p = 2, 3, 5$); the congruences of Exercises 6 and 9 ($p = 3, 5, 7$); the affine and matrix models and the $p$-part of $\lvert GL_3(\mathbb{F}_p) \rvert$ ($p = 2, 3$); the flawed step of Exercise 8 in $D_4$; automorphism counts by brute force ($\lvert \operatorname{Aut}(C_{p^2} \times C_p) \rvert$ for $p = 2, 3$, and that $\operatorname{Aut}(C_4 \times C_2)$ is non-abelian with five involutions, hence $D_4$, $\lvert GL_3(\mathbb{F}_p) \rvert$ for $p = 2, 3$, $\lvert \operatorname{Aut}(H_3) \rvert = 432$, and $8$ automorphisms against $24$ non-commuting pairs in $D_4$); the shear in $H_p$ ($p = 2, 3, 5$); the squares in $D_4$ and $Q_8$; the subgroups generated by elements of order $p$ ($p = 2, 3, 5$), that $H_p = \langle X, Y \rangle$ ($p = 2, 3, 5$) and that no other of the five groups is generated by two elements of order $p$ ($p = 2, 3$), the subgroup $H_3$ of $C_3 \times H_3$, and the abelian subgroups of order $8$ of $M_{16}$.
- Instances only, which do not earn the mark: the two recognition theorems (all admissible pairs in the models, $p = 2, 3, 5$, and for $p = 5$ a sample of pairs); the splitting step of the abelian case in $C_{p^2} \times C_p$ ($p = 2, 3, 5$); the theorem on the elements of order dividing $p$ in $H_p$ and $C_{p^2} \rtimes C_p$ ($p = 3, 5$); Proof B, Case 1, followed for every outside element of $C_{p^2} \rtimes C_p$ ($p = 3, 5$).

*Completeness for $p = 2, 3, 5$.* Every group $G$ of order $p^3$ is built from data $(N, \varphi, n_0)$ of the following kind. $G$ has a subgroup $N$ of order $p^2$ ([[grp.pgroups.subgroups-of-every-order]]); it has index $p$, so it is normal ([[grp.pgroups.maximal-subgroups]]), and it is abelian ([[grp.pgroups.order-p-squared]]), isomorphic to $\mathbb{Z}/p^2$ or to $\mathbb{F}_p^2$ ([[grp.pgroups.order-p-squared-classification]]). Choose $b \notin N$. Since $G/N$ has order $p$ and $bN \ne N$, the cosets are $N, bN, \ldots, b^{p-1}N$, so every element is $m b^j$ for exactly one $m \in N$ and $0 \le j < p$. Conjugation by $b$ restricts to an automorphism $\varphi$ of $N$; $n_0 = b^p$ lies in $N$; $\varphi(n_0) = b\, b^p\, b^{-1} = n_0$; and $\varphi^p$ is conjugation by $n_0$, which is the identity on the abelian group $N$. Then $(m b^i)(m' b^j) = m \varphi^i(m') b^{i + j}$, and $b^{i+j} = n_0 b^{i + j - p}$ when $i + j \ge p$. So $G$ is isomorphic to the structure on the pairs $(m, j)$ given by these data, after $N$ is identified with $\mathbb{Z}/p^2$ (where $\varphi$ is multiplication by a unit, [[grp.homs.aut-of-cyclic]]) or with $\mathbb{F}_p^2$ (where $\varphi$ is an invertible matrix). The script lists every datum: $\varphi$ with $\varphi^p = 1$ and $n_0$ fixed by $\varphi$, in both cases, which gives $16$, $48$ and $190$ data for $p = 2, 3, 5$. For each it builds the structure, finds one of the five groups with the same commutativity and the same numbers of elements of each order (the five differ in these, which the script also asserts), and finds an explicit bijection from that group onto the structure that respects every product. Such a bijection carries a group law onto the structure, so each structure is a group (associativity is also checked directly for $p = 2, 3$), isomorphic to exactly one of the five. With the argument of this paragraph, this checks that every group of order $p^3$ is one of the five for $p = 2, 3, 5$. The argument itself, and every other prime, rest on the proofs. The whole script runs in about half a minute.

The recognition theorems, the odd case, the abelian case and the theorem on elements of order dividing $p$ are marked `attacked` only: they are general statements, and the script checks them only on instances. The main theorem is marked `script` for its concrete claims about the five listed groups (orders, commutativity, exponents, involutions, for $p = 2, 3, 5$) and for its completeness at $p = 2, 3, 5$, checked as just described; for every other prime its completeness rests on the proofs alone.
