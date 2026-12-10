---
id: lesson.grp.abelian.mixed-sheet
title: "Mixed sheet: abelian groups"
cluster: grp.abelian
state: draft
assumes:
  - id: grp.abelian.product-of-all-elements
    reason: Proof A of the sharp product theorem starts from it (the product of all elements is the product of the elements of order 2), and Exercises 10 and 17 use the sharp form built on it.
  - id: grp.abelian.p-group-product-of-cyclics
    reason: Proof B of the sharp product theorem and Exercise 18 use part 2, that a finite abelian group is an internal direct product of cyclic subgroups of prime power order.
  - id: grp.abelian.size-of-killed-subgroup
    reason: Proof B of the sharp product theorem and Exercises 2(e), 7, 11 and 18 use the formula for the order of G[n] in a product of cyclic groups.
  - id: grp.abelian.finite-structure
    reason: Exercises 4 and 16 read the number of cyclic factors of each size off the orders of the subgroups G[p^k] (part 2).
  - id: grp.abelian.isomorphism-criterion
    reason: The pair tells two abelian groups of order 8 apart by the number of solutions of x^2 = e; the example and Exercise 16 do the same with x^2 = e and x^4 = e.
  - id: grp.abelian.number-of-abelian-groups
    reason: Exercise 1 counts the abelian groups of order n as a product of partition numbers.
  - id: grp.abelian.invariant-factors
    reason: Exercises 1, 6 and 21 use the invariant factor form.
  - id: grp.abelian.primary-decomposition
    reason: Exercises 4, 6, 17, 18 and 21 split a finite abelian group, and its subgroups, into primary components.
  - id: grp.abelian.coprime-splitting
    reason: The missing step of Exercise 8 is part 3, the orders of G[m] and G[n] for coprime m and n.
  - id: grp.abelian.cauchy-abelian
    reason: The second argument for the missing step of Exercise 8 uses Cauchy's theorem for abelian groups.
  - id: grp.abelian.intermediate-subgroups
    reason: The existence half of Exercise 2(c) is this theorem with the larger subgroup equal to G.
  - id: grp.abelian.unique-subgroup-of-order-p-cyclic
    reason: Exercises 2(c), 6 and 17 use that a finite abelian p-group with one subgroup of order p is cyclic.
  - id: grp.abelian.subgroups-and-quotients-match
    reason: Exercises 4 and 11 use parts 2 and 3, that a finite abelian group has as many subgroups of order d as of index d, and as many subgroups K with G/K isomorphic to A as subgroups isomorphic to A.
  - id: grp.abelian.power-and-torsion-subgroups
    reason: Exercise 11 uses that the squares of a finite abelian group form a subgroup of index |G[2]|.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: The example and Exercises 16 and 21 use that the units modulo a prime form a cyclic group.
  - id: grp.abelian.eg-units-mod-16
    reason: Exercise 16 uses that the units modulo 16 form a group isomorphic to C_4 x C_2.
  - id: grp.abelian.subgroups-of-n-generated
    reason: Solution A of Exercise 14 uses that every subgroup of a finitely generated abelian group is finitely generated.
  - id: grp.abelian.torsion-subgroup
    reason: Exercises 2(d), 14 (Solution B) and 19 use that a finitely generated torsion-free abelian group is free and that homomorphisms map torsion elements to torsion elements.
  - id: grp.abelian.finitely-generated-structure
    reason: Exercises 9, 14 (Solution B), 19 and 20 write a finitely generated abelian group as a free part plus a finite torsion subgroup.
  - id: grp.abelian.rank-well-defined
    reason: Exercises 2(d), 14 (Solution B) and 19 compare ranks of free abelian groups.
  - id: grp.abelian.subgroups-of-free-abelian
    reason: Exercises 14 (Solution B) and 19 use that a subgroup of a free abelian group of rank n is free of rank at most n.
  - id: grp.abelian.surjection-onto-free-splits
    reason: Solution B of Exercise 14 splits a surjection of a free abelian group onto itself.
  - id: grp.abelian.index-is-determinant
    reason: Exercises 5, 7 and 12 read the index of a subgroup of Z^n off a determinant.
  - id: grp.abelian.smith-normal-form-unique
    reason: Exercises 7 and 12 use that the diagonal entries of the Smith normal form are quotients of gcds of minors.
  - id: grp.abelian.quotient-from-the-diagonal
    reason: Exercises 7 and 12 read the quotient of Z^n by a row subgroup off a diagonal form.
  - id: grp.abelian.prufer-group
    reason: Exercises 9, 13, 14, 15 and 20 use the Prufer groups as defined there.
  - id: grp.abelian.subgroups-of-prufer
    reason: Exercises 9, 14 and 20 use that every proper subgroup of a Prufer group is finite and cyclic, and that the group is divisible.
  - id: grp.abelian.torsion-primary-decomposition
    reason: Exercises 15 and 20 split a torsion group into its primary components.
  - id: grp.abelian.divisible-group
    reason: Exercises 13, 14 and 20 use divisible groups as defined there.
  - id: grp.cosets.lagrange
    reason: Used throughout for the order of a subgroup and for x^|G| = e, in particular in Exercises 3, 5 and 8.
  - id: grp.homs.first-isomorphism
    reason: Exercises 13 and 15 identify a quotient with the image of a homomorphism.
  - id: grp.homs.correspondence
    reason: Exercise 2(c) pulls a subgroup of G/H back to G.
  - id: grp.homs.aut-of-cyclic
    reason: The example and Exercises 16 and 18 use that the automorphism group of a cyclic group of order n is isomorphic to the group of units modulo n.
  - id: grp.products.crt
    reason: The example and Exercises 10, 16 and 21 split the units modulo mn, for coprime m and n, as the units modulo m times the units modulo n.
  - id: grp.abelian.converse-of-lagrange
    reason: Exercise 2(c) takes a subgroup of each order dividing the order of the quotient G/H.
  - id: grp.abelian.relation-matrix
    reason: Exercise 7 writes a group given by generators and relations as the quotient of Z^3 by the row subgroup of its relation matrix.
  - id: grp.abelian.eg-q-mod-z-into-prufer-groups
    reason: Exercise 15 uses the splitting of Q/Z into its Prufer subgroups.
  - id: x.grp.abelian.divisible.17
    reason: Step 2d of Exercise 20 quotes its conclusion, that an infinite abelian group all of whose proper subgroups are finite is a Prufer group.
  - id: x.grp.abelian.primary-decomposition.11
    reason: Exercises 6, 17 and 18 quote its conclusion, that a finite abelian group is cyclic exactly when each primary component is.
  - id: grp.products.internal-direct-product
    reason: The example and Exercises 6 and 21 recognise an internal direct product of two subgroups.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Exercises 3, 6, 13 and 20 use that subgroups of cyclic groups are cyclic, with one subgroup for each divisor of the order.
  - id: grp.zoo.units-mod-n
    reason: The data sheet of the unit groups. Cited for comparison only; every unit group used here is identified in the text and by the script.
techniques: [tech.pair-off-with-an-involution, tech.distinguish-by-an-invariant, tech.argue-one-prime-at-a-time, tech.count-elements-by-order, tech.count-by-successive-choices, tech.diagonalise-the-relation-matrix, tech.pass-to-the-character-group, tech.lift-from-a-quotient, tech.test-against-infinite-groups, tech.pin-down-a-map-by-generator-images, tech.recognise-a-product-from-inside, tech.compare-sizes-to-force-equality, tech.search-the-small-groups-first, tech.work-in-a-quotient, tech.identify-a-quotient-by-a-surjection, tech.separate-existence-completeness-distinctness, tech.study-the-nth-power-map, tech.squeeze-by-coprime-divisibility, tech.compute-order-as-lcm]
connections:
  - from: grp.abelian.product-of-all-elements-sharp
    rel: specialises
    to: grp.abelian.product-of-all-elements
    reason: The theorem of lesson 01 reduces the product of all elements to the product of the elements of order 2; the sharp form evaluates that product, as the one element of order 2 when there is exactly one and as e otherwise.
  - from: grp.abelian.product-of-all-elements-sharp
    rel: generalises
    to: x.grp.abelian.exponent.10
    reason: Wilson's theorem is the case of the units modulo a prime p, whose only element of order 2 is -1; Exercise 10 here settles the units modulo every n.
  - from: grp.abelian.product-of-all-elements-sharp
    rel: uses
    to: grp.abelian.size-of-killed-subgroup
    reason: Proof B counts the solutions of x^2 = e in a product of cyclic groups as 2 to the number of factors of even order.
  - from: grp.abelian.eg-units-mod-20-and-24
    rel: illuminates
    to: grp.abelian.false-finite-unit-group-of-ring-cyclic
    reason: Of the five moduli n whose unit group has order 8, none gives a cyclic group; four give C_4 x C_2 and one gives C_2 x C_2 x C_2.
  - from: grp.abelian.false-even-order-product-has-order-two
    rel: contrasts-with
    to: grp.abelian.product-of-all-elements-sharp
    reason: The false statement keeps only the hypothesis that some element of order 2 exists; the theorem needs that there is exactly one.
checks:
  scripts: [checks/mixed_sheet.py]
  attack: {date: 2026-12-10, objections: 2, open: 0, note: "first mathematical attack with SageMath"}
---

# Mixed sheet: abelian groups

This sheet closes the cluster. It has one theorem of its own, the sharp form of the theorem of lesson 01 on the product of all the elements of a finite abelian group; an example and two false statements; and then twenty-one exercises that draw on all twelve lessons of the cluster and on the clusters before it. The exercises are in no order that follows the route, and no statement says where its method comes from. Which lessons each one draws on is listed after the exercises, under Techniques and Connections.

**Notation.** Finite groups are written multiplicatively, with identity $e$, unless an exercise says otherwise; $\mathbb{Z}^n$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$ and their subgroups and quotients are written additively, with identity $0$, and each exercise that uses them says so. For an abelian group $G$ and an integer $n \ge 1$, $G[n] = \lbrace x \in G : x^n = e \rbrace$ and $G^n = \lbrace x^n : x \in G \rbrace$ (additively $nG$), both subgroups ([[grp.abelian.power-and-torsion-subgroups]]). $(\mathbb{Z}/n)^\times$ is the group of classes modulo $n$ prime to $n$, under multiplication; its order is written $\varphi(n)$. For coprime $m$ and $n$, sending a class modulo $mn$ to its classes modulo $m$ and modulo $n$ is an isomorphism $(\mathbb{Z}/mn)^\times \cong (\mathbb{Z}/m)^\times \times (\mathbb{Z}/n)^\times$ ([[grp.products.crt]]); so $\varphi(mn) = \varphi(m)\varphi(n)$, and $\varphi(p^k) = p^{k-1}(p-1)$ for a prime $p$, since the classes not prime to $p^k$ are the $p^{k-1}$ multiples of $p$. $\mathbb{Z}(p^\infty)$ is the Prüfer group ([[grp.abelian.prufer-group]]), and $T(A)$ is the torsion subgroup of $A$ ([[grp.abelian.torsion-subgroup]]).

## Two cases first

<!-- unit: kind=pair id=grp.abelian.pair-units-mod-20-and-24 check=attacked,script -->
**Two groups of units of order $8$.**

*Case 1: the units modulo $20$.* The classes prime to $20$ are $1, 3, 7, 9, 11, 13, 17, 19$. Their squares modulo $20$ are, in the same order, $1, 9, 9, 1, 1, 9, 9, 1$. So $9$, $11$ and $19$ have order $2$, and $3, 7, 13, 17$ have order $4$, each with square $9$. Multiplying all eight classes together gives $1$ modulo $20$.

*Case 2: the units modulo $24$.* The classes prime to $24$ are $1, 5, 7, 11, 13, 17, 19, 23$. Every one of them has square $1$ modulo $24$: for instance $5^2 = 25$, $7^2 = 49 = 2 \cdot 24 + 1$, $11^2 = 121 = 5 \cdot 24 + 1$. So all seven classes other than $1$ have order $2$. Multiplying all eight classes together again gives $1$ modulo $24$.

**Prompt.** Both groups are abelian of order $8$. Is either cyclic? Are they isomorphic to one another? Name a group from the list $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$ for each. Then compare the two products with the product of the units modulo $5$, which is $1 \cdot 2 \cdot 3 \cdot 4 = 24 \equiv -1$, and modulo $9$, which is $1 \cdot 2 \cdot 4 \cdot 5 \cdot 7 \cdot 8 = 2240 \equiv -1$. What decides whether the product of all the units is $1$ or $-1$?

<details>
<summary>What the two cases share</summary>

Neither group is cyclic: a cyclic group of order $8$ has four elements of order $8$, and here no element has order $8$. They are not isomorphic to one another: the equation $x^2 = 1$ has four solutions modulo $20$ and eight modulo $24$, and an isomorphism carries solutions to solutions. Of the three abelian groups of order $8$, $C_4 \times C_2$ has four solutions of $x^2 = e$ and $C_2 \times C_2 \times C_2$ has eight; so the first group is $C_4 \times C_2$ and the second is $C_2 \times C_2 \times C_2$ ([[grp.abelian.isomorphism-criterion]]). Equal order does not make two abelian groups isomorphic, and counting the solutions of $x^n = e$ does tell them apart.

In both cases the product of all the elements is the identity, although both groups have elements of order $2$. Modulo $5$ and modulo $9$ the product is $-1$, and there $-1$ is the only element of order $2$. Pairing each element with its inverse leaves the elements of order $2$ unpaired ([[grp.abelian.product-of-all-elements]]). One unpaired element survives as the product; three of them, $9 \cdot 11 \cdot 19$ modulo $20$, or seven of them, multiply to the identity. The theorem below says that this is the whole pattern.

</details>

## Statements

<!-- unit: kind=theorem id=grp.abelian.product-of-all-elements-sharp check=attacked -->
**Theorem (the product of all elements, sharp form).** Let $G$ be a finite abelian group, and let $P$ be the product of all the elements of $G$, which does not depend on the order of the factors.

1. If $G$ has no element of order $2$, then $P = e$.
2. If $G$ has exactly one element $t$ of order $2$, then $P = t$.
3. If $G$ has more than one element of order $2$, then $P = e$.

So $P \ne e$ exactly when $G$ has exactly one element of order $2$, and then $P$ is that element. In terms of a decomposition of $G$ as an internal direct product of cyclic subgroups, case 1 holds when no factor has even order, case 2 when exactly one has, and case 3 when at least two have; in case 3 the number of elements of order $2$ is $2^k - 1$, where $k \ge 2$ is the number of factors of even order.

*Hypotheses.* Commutativity is needed even to speak of "the" product: in $Q_8$, which has exactly one element of order $2$, the product of all the elements depends on the order of the factors ([[grp.abelian.false-product-of-all-elements-nonabelian]]). Case 3 is what a first guess gets wrong ([[grp.abelian.false-even-order-product-has-order-two]]).

## Proofs

<!-- unit: kind=proof id=grp.abelian.product-of-all-elements-sharp.proof-translate-by-an-involution of=grp.abelian.product-of-all-elements-sharp check=attacked -->
**Proof A: pair by inverses, then pair by a translation.**

*Idea.* Pairing $x$ with $x^{-1}$ leaves the subgroup $G[2]$. Inside $G[2]$, pair $x$ with $sx$ for one fixed $s \ne e$: every pair has product $s$, and this holds for every choice of $s$.

Let $E = G[2]$, the set of $x \in G$ with $x^2 = e$; it is a subgroup, and its elements other than $e$ are the elements of order $2$ of $G$. By [[grp.abelian.product-of-all-elements]], $P$ is the product of the elements of order $2$, which equals the product $P_E$ of all the elements of $E$, since the extra factor is $e$.

If $E = \lbrace e \rbrace$, then $P = P_E = e$: case 1. If $E = \lbrace e, t \rbrace$, then $P = P_E = t$: case 2.

Let $E$ have more than two elements, and let $s \in E$ with $s \ne e$. The map $x \mapsto sx$ sends $E$ to $E$, is its own inverse because $s(sx) = s^2 x = x$, and fixes no element because $sx = x$ would give $s = e$. So $E$ is the disjoint union of the two-element sets $\lbrace x, sx \rbrace$. In particular $|E| = 2m$ for an integer $m$, the number of these sets. The product of the two members of each set is $x \cdot sx = s x^2 = s$, since $x^2 = e$. Multiplying over the $m$ sets, which is allowed because $G$ is abelian,

$$P_E = s^m \qquad \text{for every } s \in E \text{ with } s \ne e .$$

If $m$ were odd, then $s^m = s$, because $s^2 = e$; so $P_E = s$ for every $s \ne e$ in $E$, which would make all the elements of $E$ other than $e$ equal to one another, against $|E| > 2$. So $m$ is even, $s^m = e$, and $P = P_E = e$: case 3.

The last sentences of the statement are proved in Proof B. $\blacksquare$

*Uses.* [[grp.abelian.product-of-all-elements]]; that $G[2]$ is a subgroup ([[grp.abelian.power-and-torsion-subgroups]]).

*Packaging.* Direct, by cases on the size of $G[2]$; the case of more than two elements contains a short argument by contradiction for the parity of $m$.

<!-- unit: kind=proof id=grp.abelian.product-of-all-elements-sharp.proof-coordinates-in-cyclic-factors of=grp.abelian.product-of-all-elements-sharp check=attacked -->
**Proof B: compute the product coordinate by coordinate.**

*Idea.* Write $G$ as a product of cyclic groups. In each coordinate the exponents $0, 1, \dots, n - 1$ each occur equally often, so the product of all elements has an exponent that can be written down, and it is a matter of arithmetic when that exponent kills the coordinate.

By part 2 of [[grp.abelian.p-group-product-of-cyclics]], $G$ is the internal direct product of cyclic subgroups $\langle z_1 \rangle, \dots, \langle z_r \rangle$ of orders $n_1, \dots, n_r > 1$ (with $r = 0$ if $G$ is trivial, when $P = e$ and case 1 holds). Every element of $G$ is $z_1^{a_1} \cdots z_r^{a_r}$ for exactly one choice of exponents with $0 \le a_i < n_i$. Fix $i$. Each value of $a_i$ occurs in $|G| / n_i$ elements, one for each choice of the other exponents. So, collecting the powers of $z_i$ in the product of all the elements,

$$P = z_1^{S_1} \cdots z_r^{S_r}, \qquad S_i = \frac{|G|}{n_i} \bigl( 0 + 1 + \cdots + (n_i - 1) \bigr) = \frac{|G|}{n_i} \cdot \frac{n_i (n_i - 1)}{2} = \frac{|G| (n_i - 1)}{2} .$$

Write $M_i = |G| / n_i$, the product of the $n_j$ with $j \ne i$.

*If $n_i$ is odd*, then $(n_i - 1)/2$ is an integer, so $S_i$ is a multiple of $|G|$, hence of $n_i$, and $z_i^{S_i} = e$.

*If $n_i$ is even and $M_i$ is even*, then $S_i = n_i \cdot (M_i / 2) \cdot (n_i - 1)$ is a multiple of $n_i$, and $z_i^{S_i} = e$.

*If $n_i$ is even and $M_i$ is odd*, then $S_i = (n_i / 2) \cdot M_i (n_i - 1)$, and $M_i (n_i - 1)$ is odd, say $2c + 1$. So $z_i^{S_i} = (z_i^{n_i})^c \cdot z_i^{n_i / 2} = z_i^{n_i/2}$, the element of order $2$ of $\langle z_i \rangle$.

Now $M_i$ is odd exactly when every $n_j$ with $j \ne i$ is odd. Let $k$ be the number of indices $i$ with $n_i$ even. By [[grp.abelian.size-of-killed-subgroup]], $|G[2]| = \prod_i \gcd(2, n_i) = 2^k$, so $G$ has $2^k - 1$ elements of order $2$.

- $k = 0$: every $z_i^{S_i} = e$, so $P = e$, and $G$ has no element of order $2$.
- $k = 1$, say $n_1$ even: $M_1$ is odd, so $z_1^{S_1} = z_1^{n_1/2}$, and the other factors are $e$. So $P = z_1^{n_1/2}$, which has order $2$, and it is the only element of order $2$ since $2^1 - 1 = 1$.
- $k \ge 2$: for every $i$ with $n_i$ even, some other $n_j$ is even, so $M_i$ is even and $z_i^{S_i} = e$. So $P = e$, and $G$ has $2^k - 1 \ge 3$ elements of order $2$.

The three cases of the statement are the cases $k = 0$, $k = 1$, $k \ge 2$, since they are told apart by the number $2^k - 1$ of elements of order $2$. $\blacksquare$

*Uses.* [[grp.abelian.p-group-product-of-cyclics]] (part 2), [[grp.abelian.size-of-killed-subgroup]].

*Packaging.* Direct computation, by cases on the parity of $n_i$ and of $M_i$.

*Comparing the proofs.* The two ideas differ. Proof A uses no structure theory: it needs only that $G[2]$ is a subgroup, and two pairings, by $x \mapsto x^{-1}$ on $G$ and by $x \mapsto sx$ on $G[2]$. It shows more than it set out to: the argument for the parity of $m$ proves that a finite group in which every element has square $e$, and which has more than two elements, has order divisible by $4$. Proof B rests on the existence of a decomposition into cyclic groups, which is the hard half of the structure theorem, and in return it locates the product: it is $z_i^{n_i/2}$ for the one factor of even order. Proof B also explains the three cases in the terms of lesson 06: the product is not $e$ exactly when the $2$-primary component of $G$ is cyclic and not trivial. The computation of Proof B gives other sums and products as well; for example, the sum of all the classes modulo $n$ is the class of $n(n-1)/2$, which is $0$ for odd $n$ and $n/2$ for even $n$. Proof A is the one that survives in other settings: the same translation argument shows that the sum of all the vectors of a finite vector space over the field with two elements is $0$ as soon as the space has more than two vectors.

## Examples and false neighbours

<!-- unit: kind=example id=grp.abelian.eg-units-mod-20-and-24 check=attacked,script -->
**Example (the units modulo $20$ and modulo $24$, and the other unit groups of order $8$).**

*The two groups, identified twice.* By counting, as in the pair: $(\mathbb{Z}/20)^\times$ has element orders $1, 2, 2, 2, 4, 4, 4, 4$, so $|G[2]| = 4$ and $|G[4]| = 8$, the counts of $C_4 \times C_2$; $(\mathbb{Z}/24)^\times$ has $|G[2]| = 8$, the count of $C_2 \times C_2 \times C_2$. By splitting the modulus: $(\mathbb{Z}/20)^\times \cong (\mathbb{Z}/4)^\times \times (\mathbb{Z}/5)^\times$, and $(\mathbb{Z}/4)^\times = \lbrace 1, 3 \rbrace \cong C_2$, while $(\mathbb{Z}/5)^\times$ is cyclic of order $4$, generated by $2$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]). And $(\mathbb{Z}/24)^\times \cong (\mathbb{Z}/8)^\times \times (\mathbb{Z}/3)^\times$, where $(\mathbb{Z}/8)^\times = \lbrace 1, 3, 5, 7 \rbrace$ has all squares equal to $1$, so it is $C_2 \times C_2$, and $(\mathbb{Z}/3)^\times \cong C_2$.

*As internal direct products.* In $(\mathbb{Z}/20)^\times$, $\langle 3 \rangle = \lbrace 1, 3, 9, 7 \rbrace$ has order $4$ and does not contain $11$ or $19$. So $(\mathbb{Z}/20)^\times = \langle 3 \rangle \times \langle 11 \rangle = \langle 3 \rangle \times \langle 19 \rangle$: in each case the two subgroups meet only in $1$ and their orders multiply to $8$ ([[grp.products.internal-direct-product]]). The complement of $\langle 3 \rangle$ is not unique. In $(\mathbb{Z}/24)^\times$, the eight products $5^i 7^j 13^k$ with $i, j, k \in \lbrace 0, 1 \rbrace$ are all different ($5 \cdot 7 = 11$, $5 \cdot 13 = 17$, $7 \cdot 13 = 19$, $5 \cdot 7 \cdot 13 = 23$), so $(\mathbb{Z}/24)^\times = \langle 5 \rangle \times \langle 7 \rangle \times \langle 13 \rangle$.

*As automorphism groups.* The automorphisms of a cyclic group $C_n = \langle g \rangle$ are the maps $g \mapsto g^k$ with $k$ prime to $n$, and they form a group isomorphic to $(\mathbb{Z}/n)^\times$ ([[grp.homs.aut-of-cyclic]]). So $C_{20}$ has an automorphism of order $4$, namely $g \mapsto g^3$, while every automorphism of $C_{24}$ other than the identity has order $2$.

*The product of all the elements.* In both groups it is $1$, as the theorem says for a group with more than one element of order $2$. Modulo $20$ the elements of order $2$ are $9, 11, 19$, with $9 \cdot 11 = 99 \equiv 19$ and $19 \cdot 19 = 361 \equiv 1$.

*All unit groups of order $8$.* Let $\varphi(n) = 8$. A prime $p$ dividing $n$ has $p - 1$ dividing $8$, so $p \in \lbrace 2, 3, 5 \rbrace$; and if $p^2$ divides $n$ then $p$ divides $\varphi(n) = 8$, so $p = 2$. So $n = 2^a 3^b 5^c$ with $b, c \le 1$, and $\varphi(n) = \varphi(2^a) \cdot 2^b \cdot 4^c$, where $\varphi(2^a) = 1, 1, 2, 4, 8$ for $a = 0, 1, 2, 3, 4$. This gives $n = 15, 30$ (from $b = c = 1$), $n = 20$ ($c = 1$, $b = 0$, $a = 2$), $n = 24$ ($b = 1$, $c = 0$, $a = 3$) and $n = 16$ ($b = c = 0$, $a = 4$). The groups for $n = 15, 16, 20, 30$ are all isomorphic to $C_4 \times C_2$ (for $16$ see [[grp.abelian.eg-units-mod-16]]; for $15$ and $30$, $(\mathbb{Z}/3)^\times \times (\mathbb{Z}/5)^\times \cong C_2 \times C_4$, and $(\mathbb{Z}/2)^\times$ is trivial), and the group for $n = 24$ is $C_2 \times C_2 \times C_2$. So $C_8$ is not the group of units modulo any $n$, and not the automorphism group of any cyclic group. The data sheet [[grp.zoo.units-mod-n]] gives the general structure.

<!-- unit: kind=false-statement id=grp.abelian.false-even-order-product-has-order-two check=attacked,script -->
**False statement.** *In a finite abelian group of even order, the product of all the elements has order $2$.*

*Why it is tempting.* It is what Wilson's theorem says for the units modulo an odd prime ([[x.grp.abelian.exponent.10]]), and the pairing argument seems to give it in general: a group of even order has an element $t$ of order $2$ ([[grp.abelian.cauchy-abelian]]), every $x$ with $x \ne x^{-1}$ cancels against its inverse, and $t$ is left over.

*Witness.* $C_2 \times C_2 = \lbrace e, a, b, ab \rbrace$: the product of all the elements is $a \cdot b \cdot ab = a^2 b^2 = e$. The units modulo $20$ and modulo $24$ of the pair are two more witnesses, and so is $C_4 \times C_2$.

*Where the argument fails.* At "$t$ is left over". What is left over after the pairing is every element equal to its own inverse, that is, the whole of $G[2]$, and $G[2]$ can have more than two elements. The statement is true exactly when $G$ has only one element of order $2$ (case 2 of the theorem); with more than one, the product is $e$ (case 3).

<!-- unit: kind=false-statement id=grp.abelian.false-unit-groups-of-equal-order-isomorphic check=attacked,script -->
**False statement.** *If $\varphi(m) = \varphi(n)$, then $(\mathbb{Z}/m)^\times \cong (\mathbb{Z}/n)^\times$.*

*Why it is tempting.* For prime moduli it is true: the units modulo a prime $p$ form a cyclic group of order $p - 1$, and two cyclic groups of the same order are isomorphic. It is also true for many pairs, such as $15$ and $16$.

*Witness.* $m = 20$ and $n = 24$: both groups have order $8$, and $x^2 = 1$ has four solutions modulo $20$ and eight modulo $24$.

*Where the argument fails.* At "the units form a cyclic group". That uses that $\mathbb{Z}/p$ is a field, in which $x^d = 1$ has at most $d$ solutions ([[grp.abelian.finite-subgroup-of-field-cyclic]]); $\mathbb{Z}/20$ and $\mathbb{Z}/24$ are not fields, and neither group is cyclic ([[grp.abelian.false-finite-unit-group-of-ring-cyclic]]). An abelian group of order $8$ is one of three, and the order alone does not say which.

## Exercises

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For which integers $n$ with $1 \le n \le 100$ are there, up to isomorphism, exactly five abelian groups of order $n$? For the second smallest such $n$, list the five groups.

<details>
<summary>Solution</summary>

**Answer.** $n = 16, 48, 80, 81$. For $n = 48$: $C_{16} \times C_3$, $C_8 \times C_2 \times C_3$, $C_4 \times C_4 \times C_3$, $C_4 \times C_2 \times C_2 \times C_3$, $C_2 \times C_2 \times C_2 \times C_2 \times C_3$; in invariant factor form, $C_{48}$, $C_2 \times C_{24}$, $C_4 \times C_{12}$, $C_2 \times C_2 \times C_{12}$, $C_2 \times C_2 \times C_2 \times C_6$.

Write $n = p_1^{a_1} \cdots p_k^{a_k}$. The number of abelian groups of order $n$ is $\pi(a_1) \cdots \pi(a_k)$, where $\pi(a)$ is the number of partitions of $a$: one chooses, for each prime, the orders of the cyclic factors of the primary component ([[grp.abelian.number-of-abelian-groups]]). The values are $\pi(1) = 1$, $\pi(2) = 2$, $\pi(3) = 3$, $\pi(4) = 5$, $\pi(5) = 7$, and $\pi(a) \ge 7$ for $a \ge 5$, since each partition of $a$ gives a partition of $a + 1$ by adding a part $1$. Since $5$ is prime, a product of such numbers equals $5$ exactly when one factor is $5$ and the others are $1$: one exponent is $4$ and all the others are $1$. So $n = p^4 m$ with $m$ a product of distinct primes other than $p$.

For $p = 2$: $n = 16m$ with $m$ odd, squarefree and $16 m \le 100$, so $m \in \lbrace 1, 3, 5 \rbrace$ and $n \in \lbrace 16, 48, 80 \rbrace$. For $p = 3$: $n = 81m \le 100$, so $n = 81$. For $p \ge 5$, $p^4 \ge 625$.

For $n = 48 = 2^4 \cdot 3$ the $3$-primary component is $C_3$ and the $2$-primary component runs through the five partitions $4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$, $1 + 1 + 1 + 1$. The invariant factor forms come from multiplying $3$ into the largest cyclic factor ([[grp.abelian.invariant-factors]], part 3).

**Techniques.** [[tech.argue-one-prime-at-a-time]] and [[tech.count-by-successive-choices]]: a type is chosen for each prime, and the numbers of choices multiply.

**Where else.** [[x.grp.abelian.invariant-factors.11]] asks the same for exactly four groups; [[grp.abelian.eg-order-72]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.02 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness for each.

(a) Of the $36$ ways of choosing a pair $(x, y)$ of elements of $S_3$, exactly half admit a homomorphism $f : \mathbb{Z}^2 \to S_3$ with $f(1, 0) = x$ and $f(0, 1) = y$.
(b) If $H$ and $K$ are subgroups of a finite abelian group and $|H|$ divides $|K|$, then $K$ has a subgroup isomorphic to $H$.
(c) If $H$ is a subgroup of a finite abelian group $G$ and $d$ divides $[G : H]$, then there is exactly one subgroup $K$ with $H \le K \le G$ and $[K : H] = d$.
(d) An abelian group that can be generated by two elements, and in which only the identity has finite order, is isomorphic to one of $\lbrace 0 \rbrace$, $\mathbb{Z}$, $\mathbb{Z}^2$.
(e) Every finite subgroup of $\mathbb{Q}/\mathbb{Z} \oplus \mathbb{Q}/\mathbb{Z}$ can be generated by two elements.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) True.

(a) If $f$ exists then $xy = f(1,0) f(0,1) = f(1, 1) = f(0,1) f(1,0) = yx$. Conversely, if $xy = yx$ then $f(a, b) = x^a y^b$ is a homomorphism: $x^a y^b x^c y^d = x^{a+c} y^{b+d}$ because $x$ and $y$ commute. So the pairs $(x, y)$ that admit such an $f$ are the commuting pairs. In $S_3$ there are $36$ pairs, and $18$ commute: $6$ with $x = e$; for each of the three transpositions $x$, the two $y \in \lbrace e, x \rbrace$; for each of the two $3$-cycles $x$, the three powers of $x$; that is $6 + 3 \cdot 2 + 2 \cdot 3 = 18$. So exactly half of the maps defined on the basis extend; the pair $(1\,2)$, $(2\,3)$ is one that does not. $\mathbb{Z}^2$ is free among abelian groups, not among all groups.

(b) In $C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$ take $H = \lbrace e, a^2, b, a^2 b \rbrace$ and $K = \langle a \rangle$. Both have order $4$; $K$ is cyclic and $H$ is not, and the only subgroup of $K$ of order $4$ is $K$.

(c) Existence is true and uniqueness is not. A subgroup $K$ exists by [[grp.abelian.intermediate-subgroups]] with the larger subgroup equal to $G$; directly, $G/H$ is abelian of order $[G:H]$, so it has a subgroup of order $d$ ([[grp.abelian.converse-of-lagrange]]), and that subgroup is $K/H$ for a subgroup $K$ with $H \le K \le G$ ([[grp.homs.correspondence]]), with $[K : H] = |K/H| = d$. But take $G = C_2 \times C_2$, $H = \lbrace e \rbrace$ and $d = 2$: each of the three elements of order $2$ generates a subgroup $K$ with $[K : H] = 2$. By the correspondence, the subgroups $K$ with $H \le K$ and $[K:H] = d$ match the subgroups of order $d$ of $G/H$. So $K$ is unique for every $d$ exactly when $G/H$ has one subgroup of each order dividing $|G/H|$, and that happens exactly when $G/H$ is cyclic: a cyclic group has one subgroup of each such order ([[grp.foundations.subgroups-of-cyclic]]); and if $G/H$ has only one subgroup of order $p$ for each prime $p$, each of its primary components is cyclic ([[grp.abelian.unique-subgroup-of-order-p-cyclic]]), and a product of cyclic groups of pairwise coprime orders is cyclic ([[grp.products.crt]]).

(d) Let $G$ be such a group, written additively. It is finitely generated and torsion-free, so it is free abelian of some finite rank $s$ (part 3 of [[grp.abelian.torsion-subgroup]]): $G \cong \mathbb{Z}^s$. Then $G / 2G \cong (\mathbb{Z}/2)^s$ has $2^s$ elements. But $G/2G$ is generated by the images $\bar u, \bar v$ of the two generators, and $2 \bar u = 2 \bar v = 0$, so its elements are among $0, \bar u, \bar v, \bar u + \bar v$: at most $4$. So $2^s \le 4$ and $s \le 2$.

(e) Write $U = \mathbb{Q}/\mathbb{Z}$ and let $A$ be a finite subgroup of $U \oplus U$. For a prime $p$, the elements of $U$ killed by $p$ are the $p$ classes of $0, 1/p, \dots, (p-1)/p$ (Exercise 3), so $U \oplus U$ has $p^2$ elements killed by $p$, and $|A[p]| \le p^2$. The $p$-primary component $A_p$ of $A$ is a product of $r_p$ cyclic groups of order a power of $p$, other than the trivial group, and then $|A_p[p]| = p^{r_p}$ ([[grp.abelian.primary-decomposition]], [[grp.abelian.size-of-killed-subgroup]]). So $r_p \le 2$: $A_p \cong C_{p^{a_p}} \times C_{p^{b_p}}$ with $a_p \ge b_p \ge 0$. Taking the product over the primes dividing $|A|$ and collecting the first factors and the second factors, $A \cong C_m \times C_n$ with $m = \prod_p p^{a_p}$ and $n = \prod_p p^{b_p}$ ([[grp.products.crt]]). So $A$ is generated by two elements. (With one copy of $U$ the same count gives that every finite subgroup of $U$ is cyclic, which is Exercise 3; and $C_2 \times C_2 \times C_2$, with $8 > 4$ elements killed by $2$, is not isomorphic to a subgroup of $U \oplus U$.)

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] in (a); [[tech.search-the-small-groups-first]] in (b); [[tech.lift-from-a-quotient]] in (c); [[tech.study-the-nth-power-map]] in (d), through $G/2G$; [[tech.argue-one-prime-at-a-time]] and [[tech.count-elements-by-order]] in (e).

**Where else.** (a): [[grp.abelian.false-zn-is-a-free-group]]. (d): Proof A of [[grp.abelian.rank-well-defined]] counts $F/2F$ in the same way. (e): [[x.grp.abelian.divisible.04]], on which finite abelian groups are subgroups of $(\mathbb{Q}/\mathbb{Z})^k$.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.03 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 3.** In $\mathbb{Q}/\mathbb{Z}$, written additively, $\bar r$ is the class of the rational $r$. The lines below, put in the right order, prove that every finite subgroup $H$ of $\mathbb{Q}/\mathbb{Z}$ is cyclic, and that $\mathbb{Q}/\mathbb{Z}$ has exactly one subgroup of each finite order. Two lines do not belong. Give the order and name the two lines.

- **A.** So $r = k/n$, and $x = k \cdot \overline{1/n}$ lies in the cyclic subgroup $\langle \overline{1/n} \rangle$. As $x$ was any element of $H$, $H \le \langle \overline{1/n} \rangle$.
- **B.** Since $nx = 0$ and $n$ is the order of $H$, the element $x$ has order $n$.
- **C.** Let $H$ be a subgroup of $\mathbb{Q}/\mathbb{Z}$ of finite order $n$, and let $x = \bar r \in H$.
- **D.** The subgroup $\langle \overline{1/n} \rangle$ found in the previous line has exactly $n$ elements, because $m \cdot \tfrac{1}{n}$ is an integer exactly when $n$ divides $m$.
- **E.** Therefore $H = \langle \overline{1/n} \rangle$: a set of $n$ elements inside a set of $n$ elements. So $H$ is cyclic, and it is the only subgroup of order $n$.
- **F.** Every element of $\mathbb{Q}/\mathbb{Z}$ has finite order, so $\mathbb{Q}/\mathbb{Z}$ is a finite group and Lagrange's theorem applies to it.
- **G.** By Lagrange's theorem applied to $H$, $nx = 0$; that is, $nr$ is an integer, say $nr = k$.

<details>
<summary>Solution</summary>

**Answer.** C, G, A, D, E. Lines B and F do not belong.

C names the subgroup and an element. G turns "$x$ lies in a group of order $n$" into the statement that $nr$ is an integer $k$ ([[grp.cosets.lagrange]]). A uses that $k$ to place $x$, and so all of $H$, inside $\langle \overline{1/n} \rangle$. D counts that subgroup, and refers to the line before it. E compares sizes.

Line B is false: $nx = 0$ says that the order of $x$ divides $n$, not that it equals $n$; the element $0$ of $H$ has order $1$. Line F is false: $\mathbb{Q}/\mathbb{Z}$ is infinite, because the classes $\overline{1/n}$ have different orders for different $n$; a group in which every element has finite order need not be finite.

The proof shows that the elements of $\mathbb{Q}/\mathbb{Z}$ killed by $n$ are exactly the $n$ multiples of $\overline{1/n}$. Existence of a subgroup of each order $n$ is line D.

**Techniques.** [[tech.compare-sizes-to-force-equality]], in line E.

**Where else.** Part 1 of [[grp.abelian.subgroups-of-prufer]] does the same for the layers of a Prüfer group; the roots of unity in a field are counted the same way in [[grp.abelian.finite-subgroup-of-field-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** An abelian group $G$ of order $144$ has exactly $3$ elements of order $2$, exactly $12$ elements of order $4$ and exactly $8$ elements of order $3$.

(a) Identify $G$ up to isomorphism.
(b) How many subgroups of order $18$ does $G$ have? How many of order $24$? How many of order $12$?

<details>
<summary>Solution</summary>

**Answer.** (a) $G \cong C_4 \times C_4 \times C_3 \times C_3 \cong C_{12} \times C_{12}$. (b) $3$ of order $18$, $12$ of order $24$, $28$ of order $12$.

(a) $144 = 2^4 \cdot 3^2$, so $G = G_2 \times G_3$ with $|G_2| = 16$ and $|G_3| = 9$ ([[grp.abelian.primary-decomposition]]). The counts give $|G[2]| = 1 + 3 = 4$ and $|G[4]| = 1 + 3 + 12 = 16$. In a decomposition of $G_2$ into cyclic groups, the number of factors is $\log_2 |G[2]| = 2$, and the number of factors of order at least $4$ is $\log_2 (|G[4]| / |G[2]|) = 2$ ([[grp.abelian.finite-structure]], part 2). Two factors, both of order at least $4$, with product of orders $16$: $G_2 \cong C_4 \times C_4$. (The other group of order $16$ with three elements of order $2$ is $C_8 \times C_2$, which has only $4$ elements of order $4$.) And $|G[3]| = 1 + 8 = 9 = |G_3|$, so $G_3$ has two factors: $G_3 \cong C_3 \times C_3$. Finally $C_4 \times C_3 \cong C_{12}$ ([[grp.products.crt]]).

(b) *Subgroups split.* If $H \le G$, then $H$ is the internal direct product of $H \cap G_2$ and $H \cap G_3$, its own primary components; and for $A \le G_2$, $B \le G_3$ the product $AB$ is a subgroup with $AB \cap G_2 = A$ and $AB \cap G_3 = B$. So the subgroups of order $2^a 3^b$ correspond to the pairs of a subgroup of $G_2$ of order $2^a$ and a subgroup of $G_3$ of order $3^b$, and the numbers multiply.

*In $G_3 = C_3 \times C_3$:* one subgroup of order $1$, one of order $9$, and $8/2 = 4$ of order $3$ (each holds two of the eight elements of order $3$).

*In $G_2 = C_4 \times C_4$:* three subgroups of order $2$, one for each element of order $2$. Subgroups of order $8$ have index $2$, and there are as many subgroups of index $2$ as of order $2$ ([[grp.abelian.subgroups-and-quotients-match]], part 3): three. Subgroups of order $4$: the cyclic ones number $12 / 2 = 6$, since each holds two of the twelve elements of order $4$; a non-cyclic one consists of elements of square $e$, so it lies in $G_2[2]$, which has order $4$: one. Seven in all.

*Counts.* Order $18 = 2 \cdot 9$: $3 \cdot 1 = 3$. Order $24 = 8 \cdot 3$: $3 \cdot 4 = 12$. Order $12 = 4 \cdot 3$: $7 \cdot 4 = 28$.

The script finds the same numbers by listing all $90$ subgroups of $C_{12} \times C_{12}$.

**Techniques.** [[tech.count-elements-by-order]] in (a) and for the cyclic subgroups; [[tech.argue-one-prime-at-a-time]] in (b); [[tech.pass-to-the-character-group]] for the subgroups of order $8$, through the matching of subgroups of order $d$ and index $d$.

**Where else.** [[x.grp.abelian.finite-structure.05]] identifies a group from such counts; [[x.grp.abelian.primary-decomposition.12]] counts subgroups prime by prime.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims to prove that every subgroup $H$ of index $4$ in $\mathbb{Z}^2$ (written additively) contains $2\mathbb{Z}^2 = \lbrace (2a, 2b) : a, b \in \mathbb{Z} \rbrace$. Exactly one step is wrong. Which, and why? Give a subgroup of index $4$ for which the claim fails, and say how many subgroups of index $4$ do contain $2\mathbb{Z}^2$.

> (1) The quotient $Q = \mathbb{Z}^2 / H$ is an abelian group of order $4$, generated by the cosets $u = (1, 0) + H$ and $v = (0, 1) + H$.
> (2) An abelian group of order $4$ is isomorphic to $C_4$ or to $C_2 \times C_2$.
> (3) $C_4$ is generated by one element, while $Q$ is given with the two generators $u$ and $v$; so $Q \cong C_2 \times C_2$.
> (4) In $C_2 \times C_2$ every element added to itself gives the identity. So $2(w + H) = H$, that is $2w \in H$, for every $w \in \mathbb{Z}^2$.
> (5) Hence $2\mathbb{Z}^2 \le H$.

<details>
<summary>Solution</summary>

**Answer.** Step (3). A witness is $H = \langle (4, 0), (0, 1) \rangle$. Exactly one subgroup of index $4$ contains $2\mathbb{Z}^2$, namely $2\mathbb{Z}^2$ itself.

*The flaw.* That $Q$ is generated by $u$ and $v$ does not mean that it needs both. A cyclic group can be generated by two elements. Even both elements can be necessary within that pair: $2$ and $3$ generate $\mathbb{Z}/6$ together, while neither does on its own. For $H = \langle (4, 0), (0, 1) \rangle$, the index is $\lvert \det \begin{pmatrix} 4 & 0 \\ 0 & 1 \end{pmatrix} \rvert = 4$ ([[grp.abelian.index-is-determinant]]), $v = H$ is the identity of $Q$, and $u$ has order $4$, because $k(1, 0) \in H$ exactly when $4$ divides $k$. So $Q \cong C_4$, and $2 (1, 0) = (2, 0) \notin H$.

Steps (1), (2), (4) and (5) are correct; (4) and (5) are correct inferences from (3).

*What is true.* By Lagrange's theorem $4q = 0$ for every $q \in Q$, so $4\mathbb{Z}^2 \le H$ for every $H$ of index $4$: the argument confuses the order of $Q$ with its exponent. And $2\mathbb{Z}^2$ has index $4$ itself, so a subgroup of index $4$ that contains it equals it. $\mathbb{Z}^2$ has seven subgroups of index $4$ ([[x.grp.abelian.smith-normal-form.16]]): each is generated by $(a, b)$ and $(0, d)$ with $ad = 4$ and $0 \le b < d$, which gives $1 + 2 + 4 = 7$. For six of them the quotient is $C_4$, and for $2\mathbb{Z}^2$ it is $C_2 \times C_2$.

**Techniques.** None from the registry. The solution tests step (3) against the cyclic group of order $4$ and separates the order of a group from its exponent ([[grp.abelian.exponent-of-a-group]]).

**Where else.** [[grp.abelian.eg-three-generators-two-suffice]], for generators that are not all needed; [[grp.abelian.false-full-rank-subgroup-is-whole]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $G$ be a finite abelian group in which every subgroup other than $G$ is cyclic. Prove that $G$ is cyclic or $G \cong C_p \times C_p$ for a prime $p$, and that every group of these two kinds has the property. Give two proofs of the first statement.

<details>
<summary>Solution</summary>

*The groups listed have the property.* Every subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]). A subgroup of $C_p \times C_p$ other than the whole group has order $1$ or $p$ by Lagrange's theorem, and a group of order $1$ or $p$ is cyclic.

*Solution A: invariant factors.* Write $G$ as the internal direct product of cyclic subgroups $Z_1, \dots, Z_r$ of orders $d_1 \mid d_2 \mid \cdots \mid d_r$, all greater than $1$ ([[grp.abelian.invariant-factors]]). If $r \le 1$, $G$ is cyclic. Let $r \ge 2$ and let $p$ be a prime dividing $d_1$; then $p$ divides $d_2$. Let $P_1 \le Z_1$ and $P_2 \le Z_2$ be the subgroups of order $p$. Since $Z_1 \cap Z_2 = \lbrace e \rbrace$, also $P_1 \cap P_2 = \lbrace e \rbrace$, so $P = P_1 P_2$ is an internal direct product of order $p^2$ ([[grp.products.internal-direct-product]]). Every element of $P$ is $xy$ with $x^p = y^p = e$, so $(xy)^p = e$: $P$ has no element of order $p^2$ and is not cyclic. By hypothesis a subgroup that is not cyclic is $G$. So $G = P \cong C_p \times C_p$.

*Solution B: one prime, then count subgroups of order $p$.* Suppose $G$ is not cyclic. A finite abelian group whose primary components are all cyclic is cyclic ([[x.grp.abelian.primary-decomposition.11]]), so some primary component $G_p$ is not cyclic. It is a subgroup that is not cyclic, so $G_p = G$: $G$ is a $p$-group. A finite abelian $p$-group with only one subgroup of order $p$ is cyclic ([[grp.abelian.unique-subgroup-of-order-p-cyclic]]), so $G$ has two different subgroups $P_1, P_2$ of order $p$. They meet in $\lbrace e \rbrace$, and $P_1 P_2$ is a subgroup of order $p^2$ that is not cyclic, as in Solution A. So $G = P_1 P_2$.

*Comparison.* Solution A takes the whole structure theorem and reads the answer off the first two invariant factors. Solution B uses only the primary decomposition and the criterion for a $p$-group to be cyclic. Both end with the same subgroup $C_p \times C_p$, the smallest abelian group that is not cyclic at the prime $p$.

**Techniques.** [[tech.recognise-a-product-from-inside]] for $P_1 P_2$; [[tech.argue-one-prime-at-a-time]] in Solution B.

**Where else.** [[grp.abelian.all-abelian-groups-of-order-n-cyclic]], where the same subgroup $C_p \times C_p$ is the obstruction; Exercise 20 removes the hypothesis that $G$ is finite.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.07 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 7.** Let $G$ be the abelian group, written additively, with generators $x, y, z$ and relations

$$2x + 4y + 6z = 0, \qquad 4x + 2y + 6z = 0, \qquad 6x + 6y + 6z = 0 .$$

(a) Find the order of $G$ and write $G$ as a product of cyclic groups, each of whose orders divides the next.
(b) Find the orders of the elements $x$ and $x - y$ of $G$.
(c) How many elements of order $2$ does $G$ have? Does $G$ have an element of order $4$?

<details>
<summary>Solution</summary>

**Answer.** (a) $|G| = 72$ and $G \cong C_2 \times C_6 \times C_6$. (b) $x$ has order $6$ and $x - y$ has order $2$. (c) Seven; no.

$G = \mathbb{Z}^3 / R(A)$, where $R(A)$ is the subgroup generated by the rows of

$$A = \begin{pmatrix} 2 & 4 & 6 \\ 4 & 2 & 6 \\ 6 & 6 & 6 \end{pmatrix},$$

and $x, y, z$ are the classes of $(1,0,0)$, $(0,1,0)$, $(0,0,1)$ ([[grp.abelian.relation-matrix]]).

(a) Subtract $2$ times row $1$ from row $2$ and $3$ times row $1$ from row $3$; then subtract $2$ times column $1$ from column $2$ and $3$ times column $1$ from column $3$; then subtract row $2$ from row $3$; then subtract column $2$ from column $3$:

$$A \to \begin{pmatrix} 2 & 4 & 6 \\ 0 & -6 & -6 \\ 0 & -6 & -12 \end{pmatrix} \to \begin{pmatrix} 2 & 0 & 0 \\ 0 & -6 & -6 \\ 0 & -6 & -12 \end{pmatrix} \to \begin{pmatrix} 2 & 0 & 0 \\ 0 & -6 & -6 \\ 0 & 0 & -6 \end{pmatrix} \to \begin{pmatrix} 2 & 0 & 0 \\ 0 & -6 & 0 \\ 0 & 0 & -6 \end{pmatrix} .$$

So $G \cong C_2 \times C_6 \times C_6$ ([[grp.abelian.quotient-from-the-diagonal]]), of order $72 = \lvert \det A \rvert$ ([[grp.abelian.index-is-determinant]]), and $2 \mid 6 \mid 6$. As a check without row operations: the gcd of the entries is $2$, the gcd of the $2 \times 2$ minors is $12$, and $\det A = 72$, so the diagonal is $2$, $12/2 = 6$, $72/12 = 6$ ([[grp.abelian.smith-normal-form-unique]]).

(b) The column operations changed the generators, so the orders of $x$ and $x - y$ cannot be read off the diagonal without tracking them. Directly: $-2$ times the first relation plus the second plus the third is $(-4 + 4 + 6)x + (-8 + 2 + 6)y + (-12 + 6 + 6)z = 6x$, so $6x = 0$. The map $\mathbb{Z}^3 \to \mathbb{Z}/6$, $(a, b, c) \mapsto a + b \bmod 6$, sends the three rows to $6, 6, 12$, all $0$ modulo $6$, so it induces a homomorphism $G \to \mathbb{Z}/6$ which sends $x$ to $1$, an element of order $6$. So the order of $x$ is a multiple of $6$ and a divisor of $6$: it is $6$.

The first relation minus the second is $-2x + 2y = 0$, so $2(x - y) = 0$. The map $(a, b, c) \mapsto a \bmod 2$ kills the three rows, whose first entries are even, and sends $(1, -1, 0)$ to $1$. So $x - y \ne 0$, and its order is $2$.

(c) In $C_2 \times C_6 \times C_6$, $|G[2]| = \gcd(2, 2) \gcd(2, 6) \gcd(2, 6) = 8$ ([[grp.abelian.size-of-killed-subgroup]]), so there are seven elements of order $2$. Every element is killed by $6$, and $4$ does not divide $6$, so no element has order $4$.

**Techniques.** [[tech.diagonalise-the-relation-matrix]] in (a). In (b), a homomorphism to a known group gives a lower bound for an order, and a combination of the relations gives an upper bound; no registry technique records that pair of moves.

**Where else.** [[grp.abelian.eg-two-relations-c2-x-c10]]; [[x.grp.abelian.smith-normal-form.20]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** Let $G$ be a finite abelian group and $H$ a subgroup of order $h$ and index $m$, with $\gcd(h, m) = 1$. The following proof that $H$ is the only subgroup of $G$ of order $h$ has one step missing. Supply it, with its reason.

> (1) Every $x \in H$ satisfies $x^h = e$, by Lagrange's theorem. So $H \le G[h]$.
> (2) [missing]
> (3) So $H = G[h]$: a subgroup of order $h$ inside a subgroup of order $h$.
> (4) Steps (1) to (3) used nothing about $H$ except its order. So every subgroup of order $h$ equals $G[h]$.

<details>
<summary>Solution</summary>

**The missing step.** $|G[h]| = h$.

*Reason.* $|G| = hm$ with $h$ and $m$ coprime, and $x^{hm} = e$ for every $x \in G$. So part 3 of [[grp.abelian.coprime-splitting]] applies and gives $|G[h]| = h$ and $|G[m]| = m$.

*The same from first principles.* Write $1 = uh + vm$. Every $x \in G$ is $x = x^{vm} \cdot x^{uh}$ with $(x^{vm})^h = e$ and $(x^{uh})^m = e$, so $G = G[h]\,G[m]$; and an element of $G[h] \cap G[m]$ has order dividing both $h$ and $m$, so it is $e$. Hence $|G[h]| \cdot |G[m]| = hm$. If a prime $q$ divides $|G[h]|$, then $G[h]$ has an element of order $q$ ([[grp.abelian.cauchy-abelian]]), and $q$ divides $h$; so $|G[h]|$ is prime to $m$, and likewise $|G[m]|$ is prime to $h$. Then $|G[h]|$ divides $hm$ and is prime to $m$, so it divides $h$; likewise $|G[m]|$ divides $m$; and the product is $hm$. So $|G[h]| = h$.

*What the statement gives.* A subgroup of a finite abelian group whose order is prime to its index is determined by its order, so every automorphism of $G$ maps it to itself. In the same way $G[m]$ is the only subgroup of order $m$; it is the only complement of $H$, and $G = H \times G[m]$.

**Techniques.** [[tech.compare-sizes-to-force-equality]] in step (3); [[tech.squeeze-by-coprime-divisibility]] in the argument from first principles.

**Where else.** [[grp.abelian.primary-decomposition-unique]] is the case $h = p^e$; for groups that are not abelian the corresponding statement is about normal Hall subgroups ([[grp.solvable.hall-existence]]).

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.09 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 9.** Groups are written additively. For each description, give an abelian group that fits it or show that none exists.

(a) An infinite abelian group $G$ such that $G/N$ is finite for every subgroup $N \ne 0$.
(b) An infinite abelian group in which every subgroup other than the whole group is finite.
(c) An infinite abelian group with both properties.
(d) A group as in (a) that is not isomorphic to $\mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\mathbb{Z}$. (b) $\mathbb{Z}(p^\infty)$ for any prime $p$. (c) None. (d) None.

(a) A non-zero subgroup of $\mathbb{Z}$ is $n\mathbb{Z}$ with $n \ge 1$, and $\mathbb{Z}/n\mathbb{Z}$ has $n$ elements.

(b) The subgroups of $\mathbb{Z}(p^\infty)$ other than the whole group are the finite layers $L_n$ ([[grp.abelian.subgroups-of-prufer]], part 3).

(c) Let $G$ be infinite abelian with every proper subgroup finite. If some $x \in G$ had infinite order, $\langle 2x \rangle$ would be an infinite subgroup, and proper, since $x = 2kx$ would give $(2k - 1)x = 0$ with $2k - 1 \ne 0$. So every element of $G$ has finite order. Take $x \ne 0$ and $N = \langle x \rangle$, a finite non-zero subgroup. If $G/N$ were finite, $G$ would be finite, of order $|N| \cdot |G/N|$. So $G/N$ is infinite, and $G$ does not have the property of (a).

(d) Let $G$ be as in (a) and take $x \ne 0$. Then $G / \langle x \rangle$ is finite; choosing one element in each coset, $G$ is generated by $x$ and finitely many more elements. So $G \cong \mathbb{Z}^s \times T$ with $T = T(G)$ finite ([[grp.abelian.finitely-generated-structure]]), and $s \ge 1$ because $G$ is infinite. If $T \ne 0$, then $G/T \cong \mathbb{Z}^s$ is infinite, against the hypothesis; so $T = 0$ and $G \cong \mathbb{Z}^s$. If $s \ge 2$, the quotient of $\mathbb{Z}^s$ by the subgroup generated by the first basis vector is isomorphic to $\mathbb{Z}^{s-1}$, which is infinite; so $s = 1$.

*Remark.* The groups of (b) are also known exactly: they are the Prüfer groups ([[x.grp.abelian.divisible.17]]). So $\mathbb{Z}$ is the only infinite abelian group all of whose proper quotients are finite, and the groups $\mathbb{Z}(p^\infty)$ are the only infinite abelian groups all of whose proper subgroups are finite.

**Techniques.** [[tech.test-against-infinite-groups]] for the witnesses; [[tech.work-in-a-quotient]] in (c) and (d).

**Where else.** [[grp.abelian.false-quotient-is-a-subgroup-infinite]]: $\mathbb{Z}$ has finite quotients that are not subgroups, and a Prüfer group has finite subgroups that are not quotients.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.10 form=prove marking=judged level=3 check=attacked -->
**Exercise 10.** For an integer $n \ge 3$ let $W_n$ be the product of all the classes modulo $n$ that are prime to $n$.

(a) Find the number of solutions of $x^2 \equiv 1$ modulo $p^k$, for an odd prime $p$ and $k \ge 1$, and modulo $2^k$ for $k \ge 1$.
(b) Prove that $W_n \equiv -1 \pmod n$ if $n$ is $4$, or $p^k$, or $2p^k$ for an odd prime $p$ and some $k \ge 1$, and that $W_n \equiv 1 \pmod n$ for every other $n \ge 3$.
(c) Find $W_n$ for $n = 18, 20, 24, 27$.

<details>
<summary>Solution</summary>

(a) *Odd $p$.* $x^2 \equiv 1$ means $p^k \mid (x - 1)(x + 1)$. The two factors differ by $2$, so $p$, being odd, does not divide both. Hence $p^k$ divides one of them: $x \equiv 1$ or $x \equiv -1$. These are different classes, since $p^k > 2$. Two solutions.

*Powers of $2$.* Modulo $2$ the only class prime to $2$ is $1$: one solution. Modulo $4$: $1$ and $3$, two solutions. Let $k \ge 3$. A solution $x$ is odd, and $x - 1$, $x + 1$ are consecutive even numbers, so exactly one of them is divisible by $4$ and the other is twice an odd number. So $2^k \mid (x-1)(x+1)$ exactly when the factor divisible by $4$ is divisible by $2^{k-1}$, that is, when $x \equiv 1$ or $x \equiv -1$ modulo $2^{k-1}$. Modulo $2^k$ this gives the four classes $1$, $1 + 2^{k-1}$, $-1$, $-1 + 2^{k-1}$, which are different for $k \ge 3$ (the differences $2^{k-1}$, $2$ and $2^{k-1} \pm 2$ are not multiples of $2^k$). Four solutions.

(b) Let $G = (\mathbb{Z}/n)^\times$, a finite abelian group, and let $N(n)$ be the number of solutions of $x^2 \equiv 1$ modulo $n$, that is, $|G[2]|$. The class $-1$ lies in $G[2]$ and is not $1$, because $n \ge 3$; so $G$ has at least one element of order $2$. By [[grp.abelian.product-of-all-elements-sharp]], $W_n = -1$ if $-1$ is the only element of order $2$, that is if $N(n) = 2$, and $W_n = 1$ if $N(n) > 2$.

Write $n = 2^a p_1^{k_1} \cdots p_s^{k_s}$ with distinct odd primes $p_i$, $a \ge 0$. A class $x$ modulo $n$ satisfies $x^2 \equiv 1$ modulo $n$ exactly when it does so modulo each prime power, and the classes modulo $n$ correspond to the tuples of classes modulo the prime powers ([[grp.products.crt]]). So $N(n) = N(2^a) \cdot 2^s$, with $N(2^a) = 1, 1, 2, 4$ for $a = 0$, $a = 1$, $a = 2$, $a \ge 3$, by (a). Then $N(n) = 2$ in exactly these cases: $s = 1$ and $a \le 1$, which is $n = p^k$ or $n = 2p^k$; or $s = 0$ and $a = 2$, which is $n = 4$. (With $s = 0$ and $a \le 1$, $n \le 2$, which is excluded.) $\blacksquare$

(c) $18 = 2 \cdot 3^2$ and $27 = 3^3$ are of the listed forms: $W_{18} \equiv -1 = 17$ and $W_{27} \equiv -1 = 26$. $20 = 4 \cdot 5$ and $24 = 8 \cdot 3$ are not: $W_{20} = W_{24} = 1$, with $N(20) = 2 \cdot 2 = 4$ and $N(24) = 4 \cdot 2 = 8$, as in the pair.

*Remark.* For $n = p$ prime this is Wilson's theorem, $(p-1)! \equiv -1$. The values of $n$ in (b) with $W_n \equiv -1$, together with $n = 1$ and $n = 2$, are exactly those for which $(\mathbb{Z}/n)^\times$ is cyclic ([[grp.zoo.units-mod-n]]); one direction is visible here, since a cyclic group has at most one element of order $2$.

**Techniques.** [[tech.pair-off-with-an-involution]], through the theorem; [[tech.count-elements-by-order]], for the solutions of $x^2 = 1$.

**Where else.** [[x.grp.abelian.exponent.10]] is the case of a prime; [[x.grp.abelian.exponent.02]] computes three instances; [[x.grp.abelian.characters.17]] finds the $n$ for which every unit is a solution of $x^2 = 1$.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Let $G = \langle a \rangle \times \langle b \rangle$ with $|a| = 6$ and $|b| = 12$. How many subgroups $H$ of $G$ have $G/H \cong C_6$? How many have $G/H \cong C_{12}$? Find every subgroup $H$ with $G/H \cong C_2 \times C_2$, and every $H$ with $G/H \cong C_6 \times C_6$.

<details>
<summary>Solution</summary>

**Answer.** $12$ with quotient $C_6$; $8$ with quotient $C_{12}$; one with quotient $C_2 \times C_2$, namely $G^2 = \langle a^2, b^2 \rangle$, of order $18$; one with quotient $C_6 \times C_6$, namely $\langle b^6 \rangle$.

For every group $A$, a finite abelian group $G$ has as many subgroups $H$ with $G/H \cong A$ as subgroups isomorphic to $A$ ([[grp.abelian.subgroups-and-quotients-match]], part 2). So count subgroups of $G$ of each kind.

*Elements by order.* $G = G_2 \times G_3$ with $G_2 \cong C_2 \times C_4$ and $G_3 \cong C_3 \times C_3$. $G_2$ has $3$ elements of order $2$ and $8 - 4 = 4$ of order $4$; $G_3$ has $8$ of order $3$. An element of order $6$ is a product of one of order $2$ and one of order $3$: $3 \cdot 8 = 24$. An element of order $12$: $4 \cdot 8 = 32$.

*Cyclic subgroups.* A cyclic group of order $6$ has $2$ generators and one of order $12$ has $4$. So $G$ has $24/2 = 12$ cyclic subgroups of order $6$ and $32/4 = 8$ of order $12$. These are the two counts asked for.

*$C_2 \times C_2$.* A subgroup isomorphic to $C_2 \times C_2$ lies in $G[2]$, which has order $\gcd(2, 6) \gcd(2, 12) = 4$ ([[grp.abelian.size-of-killed-subgroup]]); so $G[2]$ is the only one, and exactly one $H$ has $G/H \cong C_2 \times C_2$. To find it: if $G/H$ has exponent $2$ then every square lies in $H$, so $G^2 \le H$; and $|G^2| = |G| / |G[2]| = 18 = |H|$ ([[grp.abelian.power-and-torsion-subgroups]]). So $H = G^2 = \langle a^2, b^2 \rangle$.

*$C_6 \times C_6$.* A subgroup isomorphic to $C_6 \times C_6$ lies in $G[6]$, of order $\gcd(6, 6) \gcd(6, 12) = 36$; so it is $G[6]$, and exactly one $H$, of order $2$, has $G/H \cong C_6 \times C_6$. The subgroup $\langle b^6 \rangle$ is one: $G / \langle b^6 \rangle \cong \langle a \rangle \times \langle b \rangle / \langle b^6 \rangle \cong C_6 \times C_6$. So it is the only one. (The other two subgroups of order $2$, $\langle a^3 \rangle$ and $\langle a^3 b^6 \rangle$, have quotients isomorphic to $C_3 \times C_{12}$.)

The script confirms all four counts by listing the subgroups of $G$ and the element orders of each quotient.

**Techniques.** [[tech.pass-to-the-character-group]]: quotients are counted as subgroups; [[tech.count-elements-by-order]].

**Where else.** [[x.grp.abelian.characters.12]], where one subgroup of index $p$ for each prime means cyclic; [[x.grp.abelian.finite-structure.12]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** For an integer $t$ let $H_t$ be the subgroup of $\mathbb{Z}^2$ (written additively) generated by $(2, t)$ and $(t, 5)$. Prove that $\mathbb{Z}^2 / H_t$ is a finite cyclic group for every $t$, and find its order. For which $t$ do $(2, t)$ and $(t, 5)$ form a basis of $\mathbb{Z}^2$?

<details>
<summary>Solution</summary>

**Answer.** $\mathbb{Z}^2 / H_t \cong C_{\lvert 10 - t^2 \rvert}$. The two vectors form a basis exactly for $t = 3$ and $t = -3$.

Let $A = \begin{pmatrix} 2 & t \\ t & 5 \end{pmatrix}$, so that $H_t = R(A)$. Its determinant is $10 - t^2$, which is not $0$ because $10$ is not a square. So $\mathbb{Z}^2 / H_t$ is finite of order $N = \lvert 10 - t^2 \rvert$ ([[grp.abelian.index-is-determinant]]).

Let $d_1 \mid d_2$ be the diagonal entries of the Smith normal form of $A$. Then $d_1$ is the gcd of the entries of $A$, and $d_1 d_2 = \lvert \det A \rvert$ ([[grp.abelian.smith-normal-form-unique]], part 2). The entries include $2$ and $5$, so $d_1 = 1$ and $d_2 = N$. Hence $\mathbb{Z}^2 / H_t \cong C_1 \times C_N \cong C_N$ ([[grp.abelian.quotient-from-the-diagonal]]).

The vectors form a basis exactly when $H_t = \mathbb{Z}^2$, that is $N = 1$: $t^2 = 9$ or $t^2 = 11$, so $t = \pm 3$. For $t = 3$ the determinant is $10 - 9 = 1$.

*The principle.* For an $n \times n$ integer matrix with non-zero determinant, $\mathbb{Z}^n / R(A)$ is cyclic exactly when the gcd of the $(n-1) \times (n-1)$ minors is $1$: that gcd is $d_1 \cdots d_{n-1}$, and the quotient $C_{d_1} \times \cdots \times C_{d_n}$ with $d_1 \mid \cdots \mid d_n$ is cyclic exactly when $d_{n-1} = 1$. For $n = 2$ the minors in question are the entries.

**Techniques.** [[tech.diagonalise-the-relation-matrix]], with the diagonal read off the gcds of minors, without carrying out the reduction.

**Where else.** [[grp.abelian.bases-and-unimodular-matrices]] is the case of determinant $\pm 1$; [[grp.abelian.eg-diagonal-four-six]] is a quotient that is not cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.13 form=true-false marking=rule level=2 check=attacked -->
**Exercise 13.** Groups are written additively. True or false? Give a proof or a witness for each.

(a) $\mathbb{Q}/\mathbb{Z}$ is isomorphic to one of its subgroups other than itself.
(b) $\mathbb{Q}/\mathbb{Z}$ is isomorphic to $(\mathbb{Q}/\mathbb{Z})/N$ for some subgroup $N \ne 0$.
(c) $\mathbb{Q}$ has a subgroup of index $2$.
(d) If $A$ is a subgroup of $\mathbb{Q}$ that contains $\mathbb{Z}$ and $A/\mathbb{Z}$ is finite, then $A$ is cyclic.
(e) $\mathbb{Q}/\mathbb{Z} \cong \mathbb{Q}/\mathbb{Z} \oplus \mathbb{Q}/\mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True. (e) False.

Write $U = \mathbb{Q}/\mathbb{Z}$. For each $n \ge 1$ the subgroup $U[n]$ of elements killed by $n$ is $\langle \overline{1/n} \rangle$, of order $n$ (Exercise 3).

(a) Let $f : U \to U$ be an injective homomorphism. If $nx = 0$ then $n f(x) = 0$, so $f$ maps $U[n]$ into $U[n]$; an injective map from a set of $n$ elements to itself is onto, so $f(U[n]) = U[n]$. Every element of $U$ lies in some $U[n]$. So $f$ is onto, and its image is not a proper subgroup.

(b) The map $x \mapsto 2x$ from $U$ to $U$ is a homomorphism, onto because $\bar r = 2 \cdot \overline{r/2}$, with kernel $U[2] = \lbrace \bar 0, \overline{1/2} \rbrace \ne 0$. So $U / U[2] \cong U$ ([[grp.homs.first-isomorphism]]).

(c) If $H$ had index $2$ in $\mathbb{Q}$, then $2x \in H$ for every $x \in \mathbb{Q}$, since $\mathbb{Q}/H$ has order $2$. But every rational is $2x$ for some $x$. So $H = \mathbb{Q}$, of index $1$.

(d) Let $n = |A/\mathbb{Z}|$. By Lagrange's theorem $na \in \mathbb{Z}$ for every $a \in A$, so $A \le \langle 1/n \rangle$, and a subgroup of a cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]). In fact $A = \langle 1/n \rangle$, since $\langle 1/n \rangle / \mathbb{Z}$ also has $n$ elements.

(e) $U$ has one element of order $2$, and $U \oplus U$ has three: $(\overline{1/2}, 0)$, $(0, \overline{1/2})$ and $(\overline{1/2}, \overline{1/2})$.

*Remark.* Parts (a) and (b) are the reverse of what happens in $\mathbb{Z}$, which is isomorphic to its proper subgroup $2\mathbb{Z}$ and to none of its quotients by a non-zero subgroup, these being finite. Part (e) contrasts with the group of integer sequences with finitely many non-zero terms, which is isomorphic to its own square ([[x.grp.abelian.finite-structure.11]], part (c)).

**Techniques.** [[tech.compare-sizes-to-force-equality]] in (a), on each $U[n]$; [[tech.study-the-nth-power-map]] in (b) and (c); [[tech.distinguish-by-an-invariant]] in (e); [[tech.test-against-infinite-groups]] throughout.

**Where else.** Part 4 of [[grp.abelian.subgroups-of-prufer]] is (b) for one prime; [[x.grp.abelian.divisible.10]] is the general form of (c).

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Groups are written additively.

(a) Let $G$ be a finitely generated abelian group and $f : G \to G$ a surjective homomorphism. Prove that $f$ is injective. Give two proofs.
(b) Show that an injective homomorphism from a finitely generated abelian group to itself need not be surjective.
(c) Show that (a) fails for some abelian group that is not finitely generated.

<details>
<summary>Solution</summary>

(a) *Solution A: the kernels of the powers of $f$ stop growing.* Let $K_n = \ker(f^n)$, where $f^n$ is $f$ applied $n$ times. If $f^n(x) = 0$ then $f^{n+1}(x) = f(0) = 0$, so $K_1 \le K_2 \le \cdots$. The union $U$ of this increasing sequence is a subgroup of $G$, so it is finitely generated ([[grp.abelian.subgroups-of-n-generated]]), say by $u_1, \dots, u_m$. Each $u_i$ lies in some $K_{n_i}$; with $N = \max(\lbrace 1 \rbrace \cup \lbrace n_i : 1 \le i \le m \rbrace)$, all of them lie in $K_N$, so $U = K_N$ and in particular $K_{N+1} = K_N$.

Now let $x \in \ker f$. Since $f$ is onto, so is $f^N$; choose $y$ with $f^N(y) = x$. Then $f^{N+1}(y) = f(x) = 0$, so $y \in K_{N+1} = K_N$, and $x = f^N(y) = 0$. So $\ker f = 0$.

*Solution B: the free part, then the torsion part.* Let $T = T(G)$, which is finite, and recall that $G/T$ is free abelian of finite rank $s$ ([[grp.abelian.finitely-generated-structure]], part 1). Since $f(T) \le T$ ([[grp.abelian.torsion-subgroup]], part 4), $\bar f(x + T) = f(x) + T$ is a well-defined homomorphism $G/T \to G/T$, and it is onto because $f$ is.

*$\bar f$ is injective.* Write $F = G/T$. A surjection onto a free abelian group splits ([[grp.abelian.surjection-onto-free-splits]]): there is a homomorphism $g : F \to F$ with $\bar f \circ g = \mathrm{id}$, and $F$ is the internal direct sum of $\ker \bar f$ and $g(F)$. Here $g$ is injective, so $g(F) \cong F$ is free of rank $s$; and $\ker \bar f$ is free of some rank $r$ ([[grp.abelian.subgroups-of-free-abelian]]). A basis of $\ker \bar f$ together with a basis of $g(F)$ is a basis of $F$, with $r + s$ elements; so $r + s = s$ ([[grp.abelian.rank-well-defined]]), $r = 0$ and $\ker \bar f = 0$.

*Conclusion.* Injectivity of $\bar f$ says: if $f(x) \in T$ then $x \in T$. So $\ker f \le T$; and for $t \in T$, any $x$ with $f(x) = t$ lies in $T$, so $f$ maps $T$ onto $T$. A surjective map from a finite set to itself is injective. So $\ker f = \ker f \cap T = 0$.

*Comparison.* The two ideas differ. Solution A uses one property of $G$: every increasing sequence of subgroups stops ([[x.grp.abelian.generators.15]]). It never looks inside $G$, and it proves the same statement for any group with that property, abelian or not, with normal subgroups in place of subgroups. Solution B uses the structure theorem and shows where injectivity comes from in each part: from the rank on the free part, and from counting on the torsion part.

(b) $x \mapsto 2x$ on $\mathbb{Z}$ is injective, and $1$ is not in its image.

(c) $x \mapsto px$ on $\mathbb{Z}(p^\infty)$ is onto, because the group is divisible, and its kernel is the layer $L_1$, of order $p$ ([[grp.abelian.subgroups-of-prufer]], parts 1 and 2). In $\mathbb{Z}(p^\infty)$ it is the other implication that holds: an injective homomorphism from $\mathbb{Z}(p^\infty)$ to itself has an infinite image, and the only infinite subgroup is the whole group.

**Techniques.** [[tech.work-in-a-quotient]] and [[tech.compare-sizes-to-force-equality]] in Solution B; [[tech.test-against-infinite-groups]] in (b) and (c). The chain argument of Solution A is not in the registry.

**Where else.** [[x.grp.abelian.generators.15]] proves the chain condition; Exercise 13 (a), (b) is the same pair of questions for $\mathbb{Q}/\mathbb{Z}$; for a finite group, injective and surjective are equivalent by counting.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.15 form=compute marking=rule level=2 check=attacked -->
**Exercise 15.** Let $A = \mathbb{Z}[1/6]$, the subgroup of $\mathbb{Q}$ (written additively) of the rationals whose denominator is a product of a power of $2$ and a power of $3$, and let $G = \mathbb{Q}/A$.

(a) List the elements $g \in G$ with $60g = 0$, and give the order of each.
(b) For which primes $p$ does $G$ have an element of order $p$? Write $G$ as a direct sum of Prüfer groups.
(c) Is $G$ isomorphic to a subgroup of $\mathbb{Q}/\mathbb{Z}$? Is $G \cong \mathbb{Q}/\mathbb{Z}$?

<details>
<summary>Solution</summary>

**Answer.** (a) The five classes of $0, \tfrac15, \tfrac25, \tfrac35, \tfrac45$; the first has order $1$ and the others order $5$. (b) Exactly the primes $p \ge 5$, and $G \cong \bigoplus_{p \ge 5} \mathbb{Z}(p^\infty)$. (c) Yes; no.

(a) Let $g = q + A$. Then $60g = 0$ means $60q \in A$. Since $\tfrac{1}{12} \in A$ and $12 \in A$, multiplying by $12$ or by $\tfrac{1}{12}$ maps $A$ to $A$; so $60 q \in A$ exactly when $5q \in A$, that is $q = c/5$ with $c \in A$. Write $c = k/(2^i 3^j)$ with $k$ an integer. Choose an integer $u$ with $u \cdot 2^i 3^j \equiv 1 \pmod 5$. Then $c - uk = k(1 - u 2^i 3^j)/(2^i 3^j)$ is $5$ times an element of $A$, so $c/5 - uk/5 \in A$: the class of $c/5$ is the class of $uk/5$, which is one of the classes of $0, \tfrac15, \dots, \tfrac45$. These five are different, because $m/5 \in A$ with $0 < |m| < 5$ is impossible: $m/5$ is in lowest terms with denominator $5$. The class of $m/5$, $1 \le m \le 4$, is killed by $5$ and is not $0$, so it has order $5$.

(b) The homomorphism $\mathbb{Q}/\mathbb{Z} \to \mathbb{Q}/A$, $q + \mathbb{Z} \mapsto q + A$, is well defined because $\mathbb{Z} \le A$, and onto. Its kernel is $A/\mathbb{Z}$, the set of classes of rationals with denominator $2^i 3^j$; these are the elements of $\mathbb{Q}/\mathbb{Z}$ whose order is $2^i 3^j$ for some $i, j$, that is, $\mathbb{Z}(2^\infty) \oplus \mathbb{Z}(3^\infty)$, the sum of the $2$-primary and $3$-primary components. Since $\mathbb{Q}/\mathbb{Z}$ is the direct sum of its primary components $\mathbb{Z}(p^\infty)$ ([[grp.abelian.eg-q-mod-z-into-prufer-groups]]), the quotient by the sum of two of them is isomorphic to the sum of the others ([[grp.homs.first-isomorphism]], applied to the projection that forgets the components at $2$ and $3$):

$$G \cong \bigoplus_{p \ge 5} \mathbb{Z}(p^\infty) .$$

So $G$ has an element of order $p$ exactly for the primes $p \ge 5$, and $p - 1$ of them. This agrees with (a): the elements killed by $60 = 4 \cdot 3 \cdot 5$ are those killed by $5$.

(c) By (b), $G$ is isomorphic to the subgroup of $\mathbb{Q}/\mathbb{Z}$ of elements whose order is prime to $6$. It is not isomorphic to $\mathbb{Q}/\mathbb{Z}$, which has an element of order $2$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]] and [[tech.argue-one-prime-at-a-time]] in (b); [[tech.distinguish-by-an-invariant]] in (c).

**Where else.** [[x.grp.abelian.not-sums-of-cyclics.12]] finds the orders of $A/nA$ for the same $A$; [[grp.abelian.eg-subgroups-of-q-not-isomorphic]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.16 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 16.** Which of the five abelian groups of order $16$ are isomorphic to $(\mathbb{Z}/n)^\times$ for some $n$? For each one that is, give every such $n$.

<details>
<summary>Solution</summary>

**Answer.** $C_{16}$ for $n = 17, 34$; $C_8 \times C_2$ for $n = 32$; $C_4 \times C_2 \times C_2$ for $n = 40, 48, 60$. The groups $C_4 \times C_4$ and $C_2 \times C_2 \times C_2 \times C_2$ are not groups of units modulo any $n$.

*Step 1: the moduli with $\varphi(n) = 16$.* If a prime $p$ divides $n$ then $p - 1$ divides $\varphi(n) = 16$, so $p \in \lbrace 2, 3, 5, 17 \rbrace$. If $p^2$ divides $n$ then $p$ divides $\varphi(n)$, so $p = 2$. So $n = 2^a 3^b 5^c 17^d$ with $b, c, d \in \lbrace 0, 1 \rbrace$, and $\varphi(n) = \varphi(2^a) \cdot 2^b \cdot 4^c \cdot 16^d$, where $\varphi(2^a) = 1, 1, 2, 4, 8, 16$ for $a = 0, \dots, 5$.

- $d = 1$: then $\varphi(2^a) 2^b 4^c = 1$, so $b = c = 0$ and $a \le 1$: $n = 17, 34$.
- $d = 0$, $b = c = 1$: $\varphi(2^a) = 2$, $a = 2$: $n = 60$.
- $d = 0$, $c = 1$, $b = 0$: $\varphi(2^a) = 4$, $a = 3$: $n = 40$.
- $d = 0$, $b = 1$, $c = 0$: $\varphi(2^a) = 8$, $a = 4$: $n = 48$.
- $d = 0$, $b = c = 0$: $\varphi(2^a) = 16$, $a = 5$: $n = 32$.

*Step 2: the six groups.* The units modulo a prime form a cyclic group ([[grp.abelian.finite-subgroup-of-field-cyclic]]), so $(\mathbb{Z}/3)^\times \cong C_2$, $(\mathbb{Z}/5)^\times \cong C_4$, $(\mathbb{Z}/17)^\times \cong C_{16}$. Also $(\mathbb{Z}/2)^\times$ is trivial, $(\mathbb{Z}/4)^\times \cong C_2$, $(\mathbb{Z}/8)^\times \cong C_2 \times C_2$ (all squares are $1$), and $(\mathbb{Z}/16)^\times \cong C_4 \times C_2$ ([[grp.abelian.eg-units-mod-16]]). Splitting each modulus into prime powers ([[grp.products.crt]]):

- $17$ and $34 = 2 \cdot 17$: $C_{16}$.
- $40 = 8 \cdot 5$: $C_2 \times C_2 \times C_4$.
- $48 = 16 \cdot 3$: $C_4 \times C_2 \times C_2$.
- $60 = 4 \cdot 3 \cdot 5$: $C_2 \times C_2 \times C_4$.
- $32$: the solutions of $x^2 \equiv 1$ are $1, 15, 17, 31$, so $|G[2]| = 4$ and a decomposition into cyclic groups has two factors ([[grp.abelian.finite-structure]], part 2): $C_8 \times C_2$ or $C_4 \times C_4$. The class $3$ has order $8$, since $3^2 = 9$, $3^4 = 81 \equiv 17$ and $3^8 \equiv 17^2 = 289 \equiv 1$. So the group is $C_8 \times C_2$.

*Step 3: the two missing groups.* The list of Step 1 is complete, and neither $C_4 \times C_4$ nor $C_2^4$ occurs in Step 2. For $C_2^4$ there is a second reason: if every unit modulo $n$ has square $1$ then $n$ divides $24$ ([[x.grp.abelian.characters.17]], part (b)), and then $\varphi(n) \le 8$.

In terms of automorphisms ([[grp.homs.aut-of-cyclic]]): no cyclic group has automorphism group $C_4 \times C_4$ or $C_2^4$.

**Techniques.** [[tech.separate-existence-completeness-distinctness]]: Step 1 is completeness of the list of moduli; [[tech.distinguish-by-an-invariant]] for $n = 32$; [[tech.argue-one-prime-at-a-time]] for the others, on the modulus.

**Where else.** [[x.grp.abelian.p-groups.15]] finds $(\mathbb{Z}/2^k)^\times$ for every $k$; [[x.grp.abelian.invariant-factors.07]]; the example above does order $8$.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.17 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 17.** Find an abelian group of the smallest possible order that is not cyclic and has exactly one element of order $2$. Show that no smaller group will do, and find the product of all its elements.

<details>
<summary>Solution</summary>

**Answer.** $C_3 \times C_6 \cong C_2 \times C_3 \times C_3$, of order $18$. The product of all its elements is its element of order $2$.

Let $G$ be abelian, not cyclic, with exactly one element of order $2$. Then $G_2$, the $2$-primary component, is not trivial and has exactly one subgroup of order $2$, so it is cyclic ([[grp.abelian.unique-subgroup-of-order-p-cyclic]]). A finite abelian group with all primary components cyclic is cyclic ([[x.grp.abelian.primary-decomposition.11]]), so $G_p$ is not cyclic for some odd prime $p$; then $|G_p| \ge p^2 \ge 9$, since groups of order $1$ and $p$ are cyclic. So $|G| \ge |G_2| \cdot |G_p| \ge 2 \cdot 9 = 18$.

$C_2 \times C_3 \times C_3$ has order $18$; it is not cyclic, since its $3$-primary component $C_3 \times C_3$ has no element of order $9$; and its only element of order $2$ is the generator $t$ of the factor $C_2$, since an element $(x, y)$ with $x \in C_2$, $y \in C_3 \times C_3$ has square $(e, y^2)$, which is $e$ only if $y = e$. By case 2 of [[grp.abelian.product-of-all-elements-sharp]], the product of all eighteen elements is $t$. (Directly: the elements are the pairs $(x, y)$; the product of the nine with $x = e$ is $(e, \prod y)$, the product of the nine with $x = t$ is $(t^9, \prod y) = (t, \prod y)$, and $\prod y = e$ because $C_3 \times C_3$ has no element of order $2$.)

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** [[x.grp.abelian.exponent.05]] is another search for a smallest group; [[x.grp.abelian.primary-decomposition.03]] has the neighbouring facts about groups of order $2m$ and $4m$ with $m$ odd.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.18 form=prove marking=judged level=3 check=attacked -->
**Exercise 18.** (a) Let $p$ be a prime. Prove that $C_{p^2} \times C_p$ has exactly $p^3 (p-1)^2$ automorphisms.
(b) Let $G$ be a finite abelian group. Prove that the automorphism group of $G$ is abelian if and only if $G$ is cyclic.

<details>
<summary>Solution</summary>

(a) Let $G = \langle a \rangle \times \langle b \rangle$ with $|a| = p^2$ and $|b| = p$. Every element is $a^i b^j$ for exactly one pair with $0 \le i < p^2$, $0 \le j < p$.

*Homomorphisms.* A homomorphism $f : G \to G$ is determined by $x = f(a)$ and $y = f(b)$, and these satisfy $x^{p^2} = e$ and $y^p = e$. Conversely, for any $x, y \in G$ with $x^{p^2} = e$ and $y^p = e$, the rule $f(a^i b^j) = x^i y^j$ does not depend on the choice of $i$ modulo $p^2$ and $j$ modulo $p$, and it is a homomorphism because $G$ is abelian.

*Which are automorphisms.* If $f$ is an automorphism then $|x| = p^2$, $|y| = p$ and $\langle x \rangle \cap \langle y \rangle = f(\langle a \rangle \cap \langle b \rangle) = \lbrace e \rbrace$. Conversely, if $|x| = p^2$, $|y| = p$ and $\langle x \rangle \cap \langle y \rangle = \lbrace e \rbrace$, then the image $\langle x \rangle \langle y \rangle$ of $f$ has $p^2 \cdot p = |G|$ elements, so $f$ is onto, hence bijective.

*Counting.* $|G[p]| = \gcd(p, p^2) \gcd(p, p) = p^2$ ([[grp.abelian.size-of-killed-subgroup]]), and every element is killed by $p^2$. So there are $p^3 - p^2$ elements $x$ of order $p^2$ and $p^2 - 1$ elements of order $p$. Given $x$, the condition on $y$ is that $y$ has order $p$ and $y \notin \langle x \rangle$: if $y \in \langle x \rangle$ the intersection is not trivial, and if $y \notin \langle x \rangle$ then $\langle x \rangle \cap \langle y \rangle$ is a proper subgroup of $\langle y \rangle$, which has prime order, so it is trivial. $\langle x \rangle$ is cyclic of order $p^2$ and contains $p - 1$ elements of order $p$. So there are $(p^2 - 1) - (p - 1) = p^2 - p$ choices of $y$, and

$$(p^3 - p^2)(p^2 - p) = p^2 (p - 1) \cdot p (p - 1) = p^3 (p-1)^2$$

automorphisms. For $p = 2$ this is $8$, and for $p = 3$ it is $108$; the script counts both by brute force.

(b) *If $G$ is cyclic of order $n$*, its automorphism group is isomorphic to $(\mathbb{Z}/n)^\times$ ([[grp.homs.aut-of-cyclic]]), which is abelian.

*If $G$ is not cyclic*, some primary component $G_p$ is not cyclic ([[x.grp.abelian.primary-decomposition.11]]). Write $G_p$ as an internal direct product of non-trivial cyclic subgroups ([[grp.abelian.p-group-product-of-cyclics]]); there are at least two, say $\langle a \rangle$ and $\langle b \rangle$ with $|a| \ge |b| > 1$. Collecting the other cyclic factors and the other primary components into a subgroup $S$, $G$ is the internal direct product of $\langle a \rangle$, $\langle b \rangle$ and $S$, and every element is $a^i b^j s$ with $s \in S$, where $i$ is determined modulo $|a|$ and $j$ modulo $|b|$. The orders $|a|$ and $|b|$ are powers of $p$, so $|b|$ divides $|a|$; put $k = |a| / |b|$, so that $1 \le k < |a|$ and $a^k$ has order $|b|$.

Define

$$\alpha(a^i b^j s) = (ab)^i b^j s, \qquad \beta(a^i b^j s) = a^i (b a^k)^j s .$$

$\alpha$ is well defined because $(ab)^{|a|} = a^{|a|} b^{|a|} = e$, and $\beta$ because $(ba^k)^{|b|} = b^{|b|} a^{|a|} = e$. Both are homomorphisms, since $G$ is abelian. Both are bijections: the map $a^i b^j s \mapsto (ab^{-1})^i b^j s$ is well defined in the same way and undoes $\alpha$ (it sends $ab$ to $ab^{-1} \cdot b = a$ and fixes $b$ and $S$), and $a^i b^j s \mapsto a^i (ba^{-k})^j s$ undoes $\beta$. So $\alpha$ and $\beta$ are automorphisms. Now

$$\alpha(\beta(a)) = \alpha(a) = ab, \qquad \beta(\alpha(a)) = \beta(ab) = a \cdot b a^k = a^{1 + k} b .$$

These are equal only if $a^k = e$, which is false because $1 \le k < |a|$. So $\alpha\beta \ne \beta\alpha$, and the automorphism group is not abelian. $\blacksquare$

*Remark.* For $p = 2$ in (a), $C_4 \times C_2$ has $8$ automorphisms, and by (b) they form a group that is not abelian. The script finds five automorphisms of order $2$ among them, as in the dihedral group $D_4$ and unlike $Q_8$, which has one element of order $2$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] and [[tech.count-by-successive-choices]] in (a); [[tech.recognise-a-product-from-inside]] for the criterion that $f$ is onto.

**Where else.** [[x.grp.abelian.primary-decomposition.13]] splits the automorphism group over the primes and counts the automorphisms of $C_2 \times C_6$; [[x.grp.abelian.p-groups.16]] counts complements by the same kind of choice.

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.19 form=explore marking=judged level=3 check=attacked -->
**Exercise 19.** Say that two abelian groups $G$ and $H$ *embed in one another* if each is isomorphic to a subgroup of the other. Must they then be isomorphic? Settle the question for finite groups, then for finitely generated groups, then in general: in each case prove that they must, or find two groups that embed in one another and are not isomorphic.

<details>
<summary>Solution</summary>

One line of development. Groups are written additively.

*Finite groups: yes.* If $G$ is isomorphic to a subgroup of $H$ then $|G| \le |H|$, and likewise $|H| \le |G|$. So $|G| = |H|$, and an injective homomorphism $G \to H$ between finite sets of the same size is a bijection. This uses nothing about abelian groups.

*A first test among infinite groups.* $\mathbb{Z}$ and $2\mathbb{Z}$ embed in one another and are isomorphic. $\mathbb{Z}$ and $\mathbb{Z}^2$: $\mathbb{Z}$ embeds in $\mathbb{Z}^2$, and $\mathbb{Z}^2$ does not embed in $\mathbb{Z}$, since every subgroup of $\mathbb{Z}$ is cyclic. $\mathbb{Z}$ and $\mathbb{Z} \times C_2$: the second does not embed in the first, which has no element of order $2$. So the two invariants of a finitely generated group, the rank and the torsion subgroup, both seem to be controlled by embeddings.

*Conjecture.* Finitely generated abelian groups that embed in one another are isomorphic.

*Proof.* Let $\iota : G \to H$ and $\kappa : H \to G$ be injective homomorphisms. Write $G = T(G) \oplus F$ and $H = T(H) \oplus F'$ with $F$ free of rank $s$ and $F'$ free of rank $s'$, and $T(G)$, $T(H)$ finite ([[grp.abelian.finitely-generated-structure]]).

Torsion: $\iota$ maps $T(G)$ into $T(H)$ and $\kappa$ maps $T(H)$ into $T(G)$ ([[grp.abelian.torsion-subgroup]], part 4), injectively. By the finite case, $\iota$ restricts to an isomorphism $T(G) \cong T(H)$.

Rank: the composite $F \to H \to H/T(H)$ of $\iota$ with the quotient map is injective, because an element of $F$ in its kernel is mapped by $\iota$ to a torsion element, so it is itself a torsion element of $F$, hence $0$. So $F$ is isomorphic to a subgroup of $H/T(H) \cong \mathbb{Z}^{s'}$, and a subgroup of a free abelian group of rank $s'$ is free of rank at most $s'$ ([[grp.abelian.subgroups-of-free-abelian]], [[grp.abelian.rank-well-defined]]). So $s \le s'$, and by symmetry $s' \le s$.

Hence $G \cong T(G) \times \mathbb{Z}^s \cong T(H) \times \mathbb{Z}^{s'} \cong H$. $\blacksquare$

*In general: no.* The proof used that the torsion subgroups are finite, so look for a witness among infinite torsion groups. Let $G$ be the direct sum of countably many copies of $C_4$, that is, the group of sequences $(x_1, x_2, \dots)$ with $x_n \in \mathbb{Z}/4$ and only finitely many non-zero terms; and let $H = C_2 \oplus G$.

- $G$ embeds in $H$, as $0 \oplus G$.
- $H$ embeds in $G$: send $(c, x_1, x_2, \dots)$, with $c \in \mathbb{Z}/2$, to $(2c, x_1, x_2, \dots)$, where $2c \in \mathbb{Z}/4$ is $0$ or $2$. This is an injective homomorphism from $H$ to the group of sequences with one more term at the front, which is isomorphic to $G$ by renumbering the terms.
- $G \not\cong H$. In $G$, every element $x$ with $2x = 0$ is twice some element: each term $x_n$ is $0$ or $2$, so $x = 2y$ with $y_n = x_n / 2$. In $H$, the element $(1, 0, 0, \dots)$ is killed by $2$ and is not twice anything, since $2(c, y) = (0, 2y)$. The property "every element killed by $2$ is twice an element" is preserved by isomorphisms.

So the answer is yes for finite and for finitely generated abelian groups, and no in general.

*What else a reader might find.* (i) The same two groups are also quotients of one another: $H \to G$ by forgetting $c$, and $G \cong C_4 \oplus G \to C_2 \oplus G$ by reducing the first term modulo $2$. (ii) A witness must be infinite and not finitely generated; the one above is a direct sum of cyclic groups, so even that class is not safe. (iii) There are torsion-free witnesses too. Let $D$ be the direct sum of countably many copies of $\mathbb{Q}$. Then $D$ embeds in $\mathbb{Z} \oplus D$ as $0 \oplus D$, and $\mathbb{Z} \oplus D$ embeds in $\mathbb{Q} \oplus D$, which is isomorphic to $D$ by renumbering the terms. But $D$ is divisible and $\mathbb{Z} \oplus D$ is not: $(1, 0)$ is not twice any element. Among subgroups of $\mathbb{Q}$ the obvious candidates fail to embed in one another, for instance $\mathbb{Z}$ and $\mathbb{Z}[1/2]$, since every subgroup of $\mathbb{Z}$ is cyclic; that case is not settled here. (iv) The invariant used, whether $G[2] \le 2G$, compares the two subgroups attached to the map $x \mapsto 2x$.

**Techniques.** [[tech.distinguish-by-an-invariant]]; [[tech.test-against-infinite-groups]]; [[tech.study-the-nth-power-map]] for the invariant; [[tech.compare-sizes-to-force-equality]] in the finite case.

**Where else.** [[x.grp.abelian.finite-structure.11]], where cancellation holds for finite groups and fails for a sum of infinitely many copies of $\mathbb{Z}$; [[grp.abelian.false-killed-subgroups-determine-infinite]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.20 form=prove marking=judged level=4 check=attacked -->
**Exercise 20.** Find, up to isomorphism, all abelian groups, finite or infinite, in which every subgroup other than the whole group is cyclic.

<details>
<summary>Solution</summary>

**Answer.** The cyclic groups; the groups $C_p \times C_p$ for a prime $p$; and the Prüfer groups $\mathbb{Z}(p^\infty)$ for a prime $p$.

Groups are written additively. Call an abelian group *good* if every proper subgroup is cyclic.

*The groups listed are good.* Subgroups of cyclic groups are cyclic. For $C_p \times C_p$ see Exercise 6. The proper subgroups of $\mathbb{Z}(p^\infty)$ are finite and cyclic ([[grp.abelian.subgroups-of-prufer]], part 3).

Now let $A$ be good and not cyclic. Two facts are used several times: a cyclic group is either finite or isomorphic to $\mathbb{Z}$, so it does not contain both an element of infinite order and a non-zero element of finite order; and a cyclic group is finitely generated.

*Case 1: $A$ is finitely generated.* Then $A \cong \mathbb{Z}^s \times T$ with $T$ finite ([[grp.abelian.finitely-generated-structure]]). If $s = 0$, $A$ is finite and Exercise 6 gives $A \cong C_p \times C_p$. Let $s \ge 1$. Then $A = \langle z \rangle \oplus B$ with $z$ of infinite order, and $B \ne 0$ because $A$ is not cyclic. Put $C = \langle 2z \rangle \oplus B$. It is a proper subgroup: if $z \in C$ then $z = 2mz + b$ with $b \in B$, so $(1 - 2m)z = b \in \langle z \rangle \cap B = 0$, which is impossible since $z$ has infinite order and $1 - 2m \ne 0$. And $C$ is not cyclic: it contains $2z$, of infinite order, so if it were cyclic it would be isomorphic to $\mathbb{Z}$, in which any two non-zero subgroups $m\mathbb{Z}$ and $n\mathbb{Z}$ have the non-zero element $mn$ in common; but $\langle 2z \rangle$ and $B$ are non-zero subgroups of $C$ that meet in $0$. So no good group arises with $s \ge 1$.

*Case 2: $A$ is not finitely generated.* Then every finitely generated subgroup of $A$ is proper, hence cyclic.

*Step 2a: $A$ is torsion-free or a torsion group.* If $x \in A$ has infinite order and $y \ne 0$ has finite order, then $\langle x, y \rangle$ is finitely generated, hence cyclic, and contains both: impossible.

*Step 2b: $A$ is not torsion-free.* Suppose it is. For a prime $p$, the map $x \mapsto px$ is an injective homomorphism, so $pA \cong A$ is not finitely generated, hence not cyclic, hence not a proper subgroup: $pA = A$. This holds for every prime, so every element can be divided by every prime, and then by every integer $n \ge 1$, one prime factor at a time: $A$ is divisible ([[grp.abelian.divisible-group]]). Fix $x \ne 0$ in $A$ and let

$$B = \lbrace y \in A : 2^k y \in \langle x \rangle \text{ for some } k \ge 0 \rbrace .$$

$B$ is a subgroup: if $2^k y = mx$ and $2^l y' = m'x$ then $2^{k+l}(y - y') = (2^l m - 2^k m')x$. $B$ is not cyclic: if $B = \langle b \rangle$, choose $c \in A$ with $2c = b$; then $2^{k+1} c = 2^k b \in \langle x \rangle$ for suitable $k$, so $c \in B$, say $c = mb$; then $b = 2mb$, so $(2m - 1)b = 0$ and $b = 0$ because $A$ is torsion-free; but $x \in B$ and $x \ne 0$. And $B \ne A$: choose $z \in A$ with $3z = x$, so $z \ne 0$; if $z \in B$ then $2^k z = mx = 3mz$ for some $k, m$, so $(2^k - 3m)z = 0$, and $2^k \ne 3m$, which contradicts torsion-freeness. So $B$ is a proper subgroup that is not cyclic: a contradiction.

*Step 2c: $A$ is a torsion group with one prime.* By Steps 2a and 2b, $A$ is a torsion group, so it is the direct sum of its primary components $A_p$ ([[grp.abelian.torsion-primary-decomposition]]). Suppose $A_p \ne A$ for every prime $p$. Then every $A_p$ is cyclic, and being a torsion group it is finite. If only finitely many $A_p$ were non-zero, $A$ would be finite, hence finitely generated. So infinitely many are non-zero. Choose $p_0$ with $A_{p_0} \ne 0$ and let $B$ be the sum of the $A_p$ with $p \ne p_0$. Then $B$ is proper, since $A_{p_0} \cap B = 0$, and $B$ is an infinite torsion group, so it is not cyclic: a contradiction. Hence $A = A_p$ for one prime $p$.

*Step 2d.* $A$ is infinite, since it is not finitely generated, and each of its proper subgroups is cyclic and a torsion group, so finite. An infinite abelian group all of whose proper subgroups are finite is isomorphic to $\mathbb{Z}(q^\infty)$ for some prime $q$ ([[x.grp.abelian.divisible.17]]). $\blacksquare$

*Remark.* The two families of groups that are not cyclic answer to two ways in which a group can fail to be cyclic while all its proper subgroups are cyclic: it has two independent elements of the same prime order ($C_p \times C_p$), or it is a union of an increasing sequence of cyclic groups and is not finitely generated ($\mathbb{Z}(p^\infty)$). The group $\mathbb{Q}$ is also such a union, and Step 2b is the reason it is not on the list: it has room for the proper subgroup $\mathbb{Z}[1/2]$.

**Techniques.** [[tech.test-against-infinite-groups]]; [[tech.study-the-nth-power-map]] in Step 2b, through $pA$; [[tech.argue-one-prime-at-a-time]] in Step 2c.

**Where else.** [[x.grp.abelian.divisible.17]], on which Step 2d rests; [[x.grp.abelian.not-sums-of-cyclics.13]], where a torsion-free group whose two-generated subgroups are cyclic is placed inside $\mathbb{Q}$; [[grp.abelian.finitely-generated-subgroups-of-q]].

</details>

<!-- unit: kind=exercise id=x.grp.abelian.mixed-sheet.21 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 21.** Let $G = (\mathbb{Z}/65)^\times$.

(a) Find the elementary divisors and the invariant factors of $G$.
(b) List the elements of the $3$-primary component, and write the $2$-primary component as an internal direct product of two cyclic subgroups, with generators.
(c) What is the largest order of an element of $G$? Give an element of that order.
(d) How many elements of order $2$, of order $4$ and of order $12$ does $G$ have?

<details>
<summary>Solution</summary>

**Answer.** (a) Elementary divisors $4, 4, 3$; invariant factors $4, 12$; $G \cong C_4 \times C_{12}$. (b) $G_3 = \lbrace 1, 16, 61 \rbrace$; $G_2 = \langle 8 \rangle \times \langle 12 \rangle$, of order $16$. (c) $12$; the class of $2$. (d) $3$, $12$ and $24$.

(a) $65 = 5 \cdot 13$, so $G \cong (\mathbb{Z}/5)^\times \times (\mathbb{Z}/13)^\times$ ([[grp.products.crt]]), and the units modulo a prime form a cyclic group ([[grp.abelian.finite-subgroup-of-field-cyclic]]): $G \cong C_4 \times C_{12}$, of order $48$. Since $C_{12} \cong C_4 \times C_3$, the elementary divisors are $4, 4, 3$. The invariant factors are $4 \mid 12$ ([[grp.abelian.invariant-factors]]).

(b) $G_3 = G[3]$ has order $3$. The class $16$ is $1$ modulo $5$ and $3$ modulo $13$, and $3^3 = 27 \equiv 1$ modulo $13$; so $16$ has order $3$, and $G_3 = \lbrace 1, 16, 16^2 \rbrace$ with $16^2 = 256 = 3 \cdot 65 + 61$. $G_2 = G[4]$ has order $16$ and is isomorphic to $C_4 \times C_4$. The class $8$ has order $4$: $8^2 = 64 \equiv -1$. The class $12$ has order $4$: $12^2 = 144 = 2 \cdot 65 + 14$ and $14^2 = 196 = 3 \cdot 65 + 1$. And $\langle 8 \rangle = \lbrace 1, 8, 64, 57 \rbrace$ and $\langle 12 \rangle = \lbrace 1, 12, 14, 38 \rbrace$ meet only in $1$. So $\langle 8 \rangle \langle 12 \rangle$ has $16$ elements and equals $G_2$ ([[grp.products.internal-direct-product]]). Other choices of generators are possible.

(c) The exponent of $C_4 \times C_{12}$ is $12$. The class $2$ has order $4$ modulo $5$ ($2, 4, 3, 1$) and order $12$ modulo $13$ ($2^6 = 64 \equiv -1$, and $2^4 = 16 \equiv 3$, so neither $2^6$ nor $2^4$ is $1$). Under the isomorphism of (a) its order is the least common multiple of $4$ and $12$, which is $12$.

(d) In $G_2 \cong C_4 \times C_4$: $|G[2]| = 4$, so $3$ elements of order $2$ (they are $14$, $51$ and $64$), and $16 - 4 = 12$ of order $4$. $G_3$ has $2$ elements of order $3$. An element of order $12$ is a product of one of order $4$ and one of order $3$: $12 \cdot 2 = 24$.

**Techniques.** [[tech.argue-one-prime-at-a-time]]; [[tech.compute-order-as-lcm]] in (c); [[tech.count-elements-by-order]] in (d).

**Where else.** [[x.grp.abelian.primary-decomposition.02]] does the units modulo $35$; [[grp.abelian.eg-units-mod-21]].

</details>

## Techniques in this lesson

**[[tech.pair-off-with-an-involution]]: pair each element with its image under a map that is its own inverse.** Proof A of the sharp product theorem uses two such maps: $x \mapsto x^{-1}$ on $G$, and $x \mapsto sx$ on $G[2]$. Exercise 10 uses the result. Where else: [[grp.abelian.product-of-all-elements.proof-pair-with-inverse]]; [[x.grp.abelian.exponent.10]]; [[x.grp.abelian.exponent.14]].

**[[tech.distinguish-by-an-invariant]] and [[tech.count-elements-by-order]]: tell groups apart by the number of solutions of $x^n = e$.** The pair and the example (four against eight solutions of $x^2 = 1$), Exercises 4, 16 and 21, and part (e) of Exercises 2 and 13. Exercise 19 uses an invariant that survives for infinite groups, whether every element killed by $2$ is a double. Where else: [[grp.abelian.isomorphism-criterion]]; [[grp.abelian.false-same-order-and-exponent-isomorphic]].

**[[tech.argue-one-prime-at-a-time]]: split into primary components and reassemble.** Exercises 1, 4, 6 (Solution B), 15, 17, 20 (Step 2c) and 21; Exercise 16 does the same to the modulus $n$. Where else: [[grp.abelian.primary-decomposition]]; [[grp.abelian.torsion-primary-decomposition]].

**[[tech.count-by-successive-choices]] and [[tech.pin-down-a-map-by-generator-images]]: a homomorphism is known from the images of generators; count the admissible images.** Exercise 2(a) (the commuting pairs of $S_3$) and Exercise 18(a) (the automorphisms of $C_{p^2} \times C_p$); Exercise 1 multiplies the numbers of choices of a type for each prime. Where else: [[grp.abelian.dual-of-cyclic]]; [[grp.abelian.number-of-abelian-groups]].

**[[tech.diagonalise-the-relation-matrix]]: reduce the matrix of relations to a diagonal.** Exercise 7 carries out the reduction; Exercise 12 reads the diagonal off the gcds of minors; Exercise 5 uses only the determinant. Where else: [[grp.abelian.smith-normal-form]]; [[grp.abelian.finitely-generated-structure.proof-diagonalise]].

**[[tech.pass-to-the-character-group]]: exchange subgroups and quotients.** Exercise 11 counts quotients as subgroups, and Exercise 4 counts subgroups of index $2$ as subgroups of order $2$; both go through the matching theorem of lesson 08. Where else: [[grp.abelian.subgroups-and-quotients-match]]; [[grp.abelian.annihilator-correspondence]].

**[[tech.lift-from-a-quotient]], [[tech.work-in-a-quotient]] and [[tech.identify-a-quotient-by-a-surjection]].** Exercise 2(c) pulls a subgroup back from $G/H$; Exercises 9 and 14 (Solution B) pass to a quotient to shrink the problem; Exercise 15 identifies $\mathbb{Q}/\mathbb{Z}[1/6]$ as the image of $\mathbb{Q}/\mathbb{Z}$. Where else: [[grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back]]; [[grp.abelian.cauchy-abelian.proof-induct-through-a-quotient]].

**[[tech.study-the-nth-power-map]] (proposed in this cluster): look at the kernel and the image of $x \mapsto x^n$.** Exercise 2(d) ($G/2G$), Exercise 11 ($G^2$), Exercise 13 (b), (c), Exercise 19 (the invariant $G[2] \le 2G$) and Exercise 20 (Step 2b, $pA$). Where else: [[grp.abelian.power-and-torsion-subgroups]]; [[grp.abelian.size-of-killed-subgroup]].

**[[tech.compare-sizes-to-force-equality]] and [[tech.squeeze-by-coprime-divisibility]].** Exercises 3 and 8 prove an inclusion between sets of equal size; Exercise 13(a) and Solution B of Exercise 14 turn an injective or surjective map of a finite set to itself into a bijection; the argument from first principles in Exercise 8 squeezes the order of $G[h]$ between coprime numbers. Where else: [[grp.abelian.coprime-splitting.proof-count-kernel-and-image]]; [[grp.abelian.primary-decomposition-unique.proof-compare-sizes]].

**[[tech.recognise-a-product-from-inside]].** The subgroup $P_1 P_2 \cong C_p \times C_p$ of Exercise 6, the decompositions of the example and of Exercise 21, and the criterion for an automorphism in Exercise 18. Where else: [[grp.products.internal-direct-product]]; [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]].

**[[tech.test-against-infinite-groups]] and [[tech.search-the-small-groups-first]].** Exercises 9, 13, 14, 19 and 20 test finite statements on $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Q}/\mathbb{Z}$, the Prüfer groups and an infinite direct sum; the witnesses of Exercise 2 and of the false statements come from the smallest groups; Exercises 14(c), 19 and 20 ask what survives when finiteness or finite generation is given up. Where else: [[grp.abelian.false-quotient-is-a-subgroup-infinite]]; [[grp.abelian.false-torsion-free-is-free]].

**[[tech.separate-existence-completeness-distinctness]] and [[tech.compute-order-as-lcm]].** Exercise 16 first proves that its list of moduli is complete; Exercise 21(c) finds an order as a least common multiple of the orders in the two factors. Where else: [[grp.abelian.finite-structure]]; [[grp.abelian.element-of-lcm-order]].

Exercise 5 uses none of these techniques, and neither do part (b) of Exercise 7 and Solution A of Exercise 14; each says so in its solution, with what it does in their place.

## Connections

- **What the theorem uses, and what it sharpens.** The sharp product theorem starts from the theorem of lesson 01 ([[grp.abelian.product-of-all-elements]]), which leaves the product of the elements of order $2$ unevaluated, and evaluates it. Proof B rests on the decomposition into cyclic groups ([[grp.abelian.p-group-product-of-cyclics]]) and on the count of $G[2]$ ([[grp.abelian.size-of-killed-subgroup]]). Wilson's theorem ([[x.grp.abelian.exponent.10]]) is the case of the units modulo a prime, and Exercise 10 here is the case of the units modulo any $n$.
- **What it is easily confused with.** "The product of all the elements of a group of even order has order $2$" ([[grp.abelian.false-even-order-product-has-order-two]]) keeps existence of an element of order $2$ and loses uniqueness. For groups that are not abelian the product is not defined without an order of the factors ([[grp.abelian.false-product-of-all-elements-nonabelian]]).
- **The example.** The unit groups of order $8$ are a small test of the isomorphism criterion ([[grp.abelian.isomorphism-criterion]]) and of the false statement that finite groups of units are cyclic ([[grp.abelian.false-finite-unit-group-of-ring-cyclic]]). Through [[grp.homs.aut-of-cyclic]] they are the automorphism groups of the cyclic groups of orders $15, 16, 20, 24, 30$; the data sheet is [[grp.zoo.units-mod-n]].
- **The exercises draw on** lesson 01 (Exercises 5, 10, 17), lesson 02 (2, 14), lesson 03 (2, 8), lesson 04 (4, 8, 17, 21), lesson 05 (6, 18), lesson 06 (4, 16, 19), lesson 07 (1, 6, 21), lesson 08 (4, 11), lesson 09 (2, 12, 14, 19), lesson 10 (5, 7, 9, 12, 14, 19), lesson 11 (3, 9, 13, 14, 15, 20) and lesson 12 (13, 15, 19, 20); and on the clusters before this one for Lagrange's theorem, the first isomorphism theorem, the correspondence theorem, the Chinese remainder theorem, internal direct products and the automorphisms of cyclic groups.
- **Items of the cluster's list that come back as variants.** The product of all elements in its sharp form (the theorem, Exercises 10 and 17); Wilson's theorem as a case of Exercise 10; counting the abelian groups of a given order (Exercise 1, with five groups in place of four); a subgroup of prescribed index above a given one (Exercise 2(c), with the question of whether it is unique) and a subgroup determined by its order (Exercise 8); the isomorphism test by counting elements (Exercises 4 and 16); and the difference between free abelian and free (Exercise 2(a), with a count of how many maps extend).
- **Outside the cluster.** Exercise 8 is the abelian case of the statement that a normal Hall subgroup is the only subgroup of its order ([[grp.solvable.hall-existence]]). Solution A of Exercise 14 is the argument that a group with the ascending chain condition on normal subgroups is not isomorphic to a proper quotient of itself. No connection outside group theory was looked for beyond the number theory of Exercises 10 and 16.

## Check record

**Attack, 10 December 2026.** The mathematical review examined the 28 units, including both proofs of the product theorem and the arguments about infinite groups. [SageMath checks](../../audit/cas/sage/abelian-13.py) recompute finite subgroup and quotient counts, Smith forms, modular unit groups, and automorphism orders.

- Exercise 5 now distinguishes a group needing one generator from a given generating pair containing a redundant element. The pair $2,3$ in $\mathbb{Z}/6$ disproves the latter inference.
- Exercise 14 now makes the point where the chain stabilises well-defined when the kernel union is trivial and the generating list is empty.

**Script.** `checks/mixed_sheet.py` models finite abelian groups by brute force, as units modulo $n$ or as tuples of residues, finds all subgroups by joining cyclic subgroups, and reads the type of a group off the orders of the subgroups $G[p^k]$. It asserts:

- the pair and the example: the units modulo $20$ and $24$, their squares, orders and types; the internal decompositions named; the classes modulo $(4, 5)$ and $(8, 3)$; the product of all elements; that $\varphi(n) = 8$ exactly for $n = 15, 16, 20, 24, 30$ among $n < 200$, and the types of those five groups;
- the two false statements: the products of all elements of $C_2 \times C_2$, $C_4 \times C_2$, $C_4$, $C_6$, $C_2 \times C_6$; four against eight solutions of $x^2 = 1$;
- Exercise 1 (the count of abelian groups for every $n \le 100$, and the lists for $48$ and $80$); Exercise 2 (the $18$ commuting pairs of $S_3$, the witness in $C_4 \times C_2$, part (c) in five groups, with uniqueness holding exactly when $G/H$ is cyclic, and for part (e) every subgroup of $(\mathbb{Z}/6)^2$ and of $(\mathbb{Z}/4)^2$ generated by two elements); Exercise 4 (the only abelian group of order $144$ with the given counts, all $90$ subgroups of $C_{12} \times C_{12}$ and the three counts, the subgroup counts of $C_4 \times C_4$ and $C_3 \times C_3$); Exercise 5 (the seven subgroups of index $4$, the one containing $2\mathbb{Z}^2$, the six with cyclic quotient, the witness); Exercise 7 (the determinant, each step of the reduction, the gcds of minors, the quotient computed directly as a group of $72$ classes with the element orders of $C_2 \times C_6 \times C_6$, the orders of $x$, $y$, $z$, $x - y$, and the two homomorphisms used); Exercise 11 (all four counts by listing subgroups and quotients, and the quotients by the other two subgroups of order $2$); Exercise 16 (the six moduli with $\varphi(n) = 16$ among $n < 2000$ and the type of each group); Exercise 17 (by search through all abelian groups of order below $40$); Exercise 21 (every number and list in the answer).

**Checked on instances only**, which does not earn the mark `script`:

- the sharp product theorem and the coordinate formula of Proof B, on every abelian group of order at most $64$ and on the units modulo $n$ for $n \le 300$;
- Exercise 3 ($\mathbb{Q}/\mathbb{Z}[n]$ for $n \le 24$, among denominators up to $3n$); Exercise 6 (every abelian group of order at most $60$); Exercise 8 (six groups); Exercise 10 (the value of $W_n$ and the count of solutions of $x^2 \equiv 1$ for $3 \le n \le 600$); Exercise 12 ($-30 \le t \le 30$); Exercise 14 (surjective endomorphisms of four finite groups are injective); Exercise 15 (the five classes, among denominators up to $360$); Exercise 18 (the counts $8$ and $108$, the two automorphisms $\alpha$, $\beta$ for $p = 2, 3$, non-commuting automorphisms for five non-cyclic groups, commuting ones for five cyclic groups, and five automorphisms of order $2$ of $C_4 \times C_2$); Exercise 19 (the invariant in $C_4^k$ and $C_2 \times C_4^k$ for $k \le 3$); Exercise 20 (one arithmetic fact).

**Not checked by the script.** Both proofs of the theorem as proofs; every solution as a proof; the order of the lines in Exercise 3; the missing step of Exercise 8; everything about infinite groups in Exercises 9, 13, 14, 15, 19 and 20 beyond the instances above.

**Prerequisites for the infinite-group arguments.** Exercises 9, 13, 14(c), 15 and 20 use [[grp.abelian.subgroups-of-prufer]], [[grp.abelian.torsion-primary-decomposition]], [[grp.abelian.eg-q-mod-z-into-prufer-groups]] and the solution of [[x.grp.abelian.divisible.17]] from lesson 11. The three units named are proved in lesson 11 without Zorn's lemma. The solution of [[x.grp.abelian.divisible.17]] cites [[grp.abelian.divisible-p-group-is-sum-of-prufer-groups]], which lesson 11 proves from [[grp.order.basis-exists]], that is from Zorn's lemma; so Step 2d of Exercise 20, and the remark after Exercise 9, depend on Zorn's lemma through that citation. No other argument in this sheet does.

**Departures from the plan.**

- A pair unit, [[grp.abelian.pair-units-mod-20-and-24]], carries the plan's opening cases; the owned example [[grp.abelian.eg-units-mod-20-and-24]] is a separate unit in the Examples section and also lists every unit group of order $8$.
- Units added: the two proofs of the theorem, and the false statements [[grp.abelian.false-even-order-product-has-order-two]] and [[grp.abelian.false-unit-groups-of-equal-order-isomorphic]].
- The plan says that the sharp form "needs $G[2]$ from lesson 06". Proof A needs only that $G[2]$ is a subgroup; Proof B uses the count of $G[2]$ from lesson 06.
- Techniques: `tech.split-off-an-element-of-maximal-order` and `tech.ask-for-the-converse` from the plan's list are not used by any solution and are not listed; ten registry techniques outside the plan's list, and the technique `tech.study-the-nth-power-map` proposed in this cluster, are used.
- `assumes`: `grp.foundations.cyclic-by-counting` from the plan's list is not used; many units of the cluster are added, since a mixed sheet cites them.
- Item 21 returns as "exactly five groups, $n \le 100$" and through Exercise 16; items 23 and 25 return as one part of a true-false exercise and as the fill-step Exercise 8, not as exercises of their own.
- Twenty-one exercises; one at level 4 (Exercise 20).
