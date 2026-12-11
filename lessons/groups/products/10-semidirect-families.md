---
id: lesson.grp.products.semidirect-families
title: 'Families built as semidirect products: dihedral, affine, symmetric, Euclidean'
cluster: grp.products
state: draft
assumes:
  - id: grp.products.semidirect-product
    reason: Every family is written as N x|_phi H; the notation C_n x|_t C_m and the product rule for pairs are used in the theorems on dihedral and generalised dihedral groups.
  - id: grp.products.semidirect-universal-property
    reason: Proof B of the theorem on dihedral groups and the solutions of Exercises 3(c), 6(b) and 17 build a homomorphism out of C_n x| C_2 from two homomorphisms satisfying condition (*).
  - id: grp.products.semidirect-centre
    reason: Part 3 of the theorem on generalised dihedral groups reads the centre off the three conditions of this theorem.
  - id: grp.products.semidirect-abelian-iff
    reason: Part 2 of the theorem on generalised dihedral groups.
  - id: grp.products.semidirect-direct-iff-trivial-action
    reason: Part 2 of the theorem on generalised dihedral groups, for the product being A x C_2 when inversion is trivial.
  - id: grp.products.semidirect-decomposition
    reason: The definition of G = N x| H for subgroups is quoted for the infinite dihedral group, the Euclidean group and Exercises 7, 15 and 17, where no count is available.
  - id: grp.products.internal-semidirect-product
    reason: The recognition theorem turns each internal decomposition into an isomorphism with an external product; part 3 of it is used in Proof B on dihedral groups.
  - id: grp.products.semidirect-finite-criterion
    reason: Proof A on dihedral groups, the proofs on symmetric groups and Proof A on point stabilisers recognise a decomposition from a trivial intersection and a product of orders.
  - id: grp.products.semidirect-unique-factorisation
    reason: The unique form r^i s^j, and that a complement is isomorphic to the quotient (S_4/V, A_4/V, the order of a complement of A_n).
  - id: grp.products.semidirect-relabel-factors
    reason: Each statement of the form G is isomorphic to N_0 x| H_0 with abstractly named factors relabels the subgroups by this theorem.
  - id: grp.products.complement
    reason: Part 2 of the theorem on symmetric groups and the theorem on point stabilisers are stated with the word complement.
  - id: grp.products.internal-direct-product
    reason: The false statements on direct products and the solutions of Exercises 6(b), 13 and 14 use the recognition of an internal direct product from two normal subgroups.
  - id: grp.products.centre-of-product
    reason: The false statement on D_2n and the solution of Exercise 6(a) compute the centre of a direct product.
  - id: grp.zoo.dn
    reason: D_n is defined there as the symmetry group of a regular n-gon, with the conventions for D_1 and D_2.
  - id: grp.zoo.dn-order
    reason: Both proofs of the theorem on dihedral groups use that D_n has 2n elements.
  - id: grp.zoo.dn-vertex-labelling
    reason: The conventions and both proofs on dihedral groups compute with the faithful action on labels in Z/n, where the symmetries are the maps x -> x + b and x -> -x + b.
  - id: grp.zoo.infinite-dihedral
    reason: The infinite dihedral group is taken as the group of maps x -> x + k and x -> -x + k of Z.
  - id: grp.homs.inversion-automorphism
    reason: The definition of Dih(A) needs inversion to be an automorphism of an abelian group.
  - id: grp.homs.homs-from-cyclic
    reason: Proof B on dihedral groups defines homomorphisms out of Z/n and Z/2 by the image of a generator.
  - id: grp.homs.injective-iff-trivial-kernel
    reason: Proof B on dihedral groups shows injectivity from a trivial kernel.
  - id: grp.homs.first-isomorphism
    reason: Proof B of part 3 of the theorem on symmetric groups counts the kernel of the action on pairings and identifies S_4/V; Exercise 12 orders the same proof.
  - id: grp.homs.kernel-normal
    reason: The translations (affine and Euclidean) and the subgroup V are shown normal as kernels.
  - id: grp.homs.correspondence
    reason: The remark in the solution of Exercise 9 lists the subgroups of Aff(F) containing the translations.
  - id: grp.homs.aut-of-cyclic
    reason: The example on maps of Z/n uses that every automorphism of Z/n is multiplication by a unit.
  - id: grp.homs.centre-characteristic
    reason: Step 4 of the solution of Exercise 21 uses that automorphisms carry the centre to itself.
  - id: grp.homs.inner-automorphism
    reason: Proof B on point stabilisers and Exercise 21 use that conjugation by an element restricts to an automorphism of a normal subgroup.
  - id: grp.cosets.index-two-normal
    reason: The rotations in D_n, the subgroup A in Exercise 7 and the subgroups of index 2 in Exercises 5 and 6 are normal because their index is 2.
  - id: grp.cosets.normal-subgroup
    reason: Every decomposition has a normal factor; Proof B on point stabilisers uses that conjugation maps a normal subgroup to itself.
  - id: grp.cosets.normaliser
    reason: The solution of Exercise 17 uses that the normaliser is a subgroup; Exercise 19 computes a normaliser.
  - id: grp.cosets.product-is-subgroup
    reason: The solution of Exercise 17 uses that N<a> is a subgroup when N is normal.
  - id: grp.foundations.order-of-power
    reason: Part 4 of the theorem on dihedral groups gives the order of r^i.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The example on element orders and the solution of Exercise 5 use the subgroups of a cyclic group of order n.
  - id: grp.permutations.alternating-group
    reason: Part 1 of the theorem on symmetric groups uses that A_n is normal of index 2.
  - id: grp.permutations.sign
    reason: Parts 1 and 3 of the theorem on symmetric groups and Exercise 10 use even and odd permutations.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Proof A of part 3 on symmetric groups (V is closed under conjugation) and Exercises 18(c) and 19 (all 3-cycles, all p-cycles are conjugate).
  - id: grp.permutations.centre-of-sn
    reason: Part 2 of the theorem on symmetric groups and Exercise 14 use that S_n has trivial centre for n >= 3.
  - id: grp.permutations.klein-four-in-s4
    reason: Proof A of part 3 on symmetric groups takes from it that V is a normal subgroup of S_4; Proof B does not use it.
  - id: grp.permutations.normal-subgroups-of-s4
    reason: The uniqueness of K for n = 4 in Proof A on point stabilisers, and Exercise 14.
  - id: grp.permutations.normal-subgroups-of-sn
    reason: The case n >= 5 of Proof A on point stabilisers, and Exercise 14; Proof B avoids it.
  - id: grp.permutations.an-simple
    reason: Exercise 20(c) uses that A_n is simple for n >= 5.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The solution of Exercise 18(c) uses that the 3-cycles generate A_n.
  - id: grp.permutations.order-from-cycle-type
    reason: The second solution of Exercise 19 uses it to see that an element of order p in S_p is a p-cycle.
  - id: grp.actions.action
    reason: Proof B of part 3 on symmetric groups, Exercise 11(b) and Exercises 20 and 21 define and use actions.
  - id: grp.actions.permutation-representation
    reason: Proof B of part 3 on symmetric groups turns the action on pairings into a homomorphism.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B on affine classes, and the solutions of Exercises 11(b) and 19, compute an order as orbit size times stabiliser order.
  - id: grp.actions.stabilisers-conjugate
    reason: Proof B on affine classes uses that the stabiliser of x is a conjugate of the stabiliser of 0.
  - id: grp.actions.class-equation
    reason: Proof B on affine classes uses that the size of a class is the index of a centraliser.
  - id: grp.actions.transporter-is-coset
    reason: The solution of Exercise 11(b) uses that the elements carrying one point to another form a coset of the stabiliser.
  - id: grp.actions.regular-action
    reason: Exercise 20(a) names the action of a normal complement of a point stabiliser.
  - id: grp.actions.cauchy
    reason: Step 3 of the solution of Exercise 21.
  - id: grp.linear.orthogonal-group
    reason: The theorem on isometries is stated with O(n), and its proof uses that O(n) is a group and that A^T A = I says A preserves the inner product.
  - id: grp.linear.order-of-gl
    reason: The solution of Exercise 10(c) uses that GL_2(F_2) has 6 elements.
  - id: grp.solvable.abelian-quotient-criterion
    reason: The solution of Exercise 18 uses that the derived subgroup lies in every normal subgroup with abelian quotient; the reason is also given there in one sentence.
  - id: grp.pgroups.centre-nontrivial
    reason: Step 4 of the solution of Exercise 21.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 18(a) uses that a group of order 4 is abelian.
techniques: [tech.recognise-a-product-from-inside, tech.realise-inside-a-concrete-group, tech.build-a-semidirect-product, tech.show-normal-as-a-kernel, tech.let-the-group-act, tech.build-a-set-to-act-on, tech.identify-a-quotient-by-a-surjection, tech.identify-by-a-faithful-action-and-order, tech.compare-sizes-to-force-equality, tech.act-by-conjugation-on-elements, tech.act-by-conjugation-on-subgroups, tech.act-on-normal-subgroup-by-automorphisms, tech.frattini-argument, tech.pass-through-a-characteristic-subgroup, tech.distinguish-by-an-invariant, tech.work-in-a-quotient, tech.check-on-generators, tech.tabulate-and-guess]
connections:
  - from: grp.products.dihedral-as-semidirect
    rel: specialises
    to: grp.products.generalised-dihedral
    reason: D_n is Dih(C_n) and the infinite dihedral group is Dih(Z); part 4 of the dihedral theorem is part 1 of the generalised one for a cyclic A.
  - from: grp.products.generalised-dihedral
    rel: specialises
    to: grp.products.semidirect-product
    reason: Dih(A) is the semidirect product of A by C_2 for the homomorphism sending the generator to inversion.
  - from: grp.products.dihedral-as-semidirect
    rel: illuminates
    to: grp.zoo.dn
    reason: The normal form on the data sheet of D_n is the pair of coordinates of C_n x| C_2, and its product rule is the twisted multiplication.
  - from: grp.products.affine-group
    rel: same-idea-as
    to: grp.products.euclidean-group
    reason: In both, the translations are the kernel of the map to the linear part, the stabiliser of the origin is a complement, and it acts on the translations as on the space; E(n) is the subgroup of AGL_n(R) with orthogonal linear part.
  - from: grp.products.affine-group
    rel: equivalent-to
    to: grp.linear.affine-group
    reason: The same groups of maps x -> Ax + b are defined in the cluster on linear groups; here they are read as semidirect products.
  - from: grp.products.euclidean-group
    rel: generalises
    to: grp.linear.euclidean-group-decomposition
    reason: That theorem is the case n = 2; the proof here, through preservation of inner products, works in every dimension.
  - from: grp.products.sn-as-semidirect
    rel: illuminates
    to: grp.zoo.s4
    reason: S_4 = V x| S_3 explains the quotient S_4/V and the subgroups of S_4 above V.
  - from: grp.products.sn-as-semidirect
    rel: same-idea-as
    to: grp.permutations.s4-modulo-v4
    reason: Part 3 is the same statement, proved there too by the action on the three pairings.
  - from: grp.products.point-stabiliser-normal-complement
    rel: uses
    to: grp.permutations.normal-subgroups-of-sn
    reason: Proof A excludes n >= 5 because no normal subgroup of S_n has order n.
  - from: grp.products.point-stabiliser-normal-complement
    rel: specialises
    to: grp.permutations.regular-normal-subgroup
    reason: Proof B is the argument of that planned unit for S_n, whose point stabiliser permutes the other points in every possible way.
  - from: grp.products.affine-group-classes
    rel: contrasts-with
    to: grp.products.false-affine-fixed-point-over-rings
    reason: The unique fixed point of a map with multiplier other than 1 needs division by 1 - a, which a ring such as Z/4 does not allow.
  - from: grp.products.order-pq-inside-affine-group
    rel: uses
    to: grp.products.affine-group
    reason: The non-abelian group of order pq is the preimage of the subgroup of order p of F_q^x under the multiplier map, as in Exercise 9.
  - from: grp.products.holomorph-of-cyclic
    rel: generalises
    to: grp.products.eg-affine-maps-of-z4
    reason: The maps x -> ax + b of Z/n with a a unit form the holomorph of C_n.
checks:
  scripts: [checks/semidirect_families.py]
  attack: {date: 2026-12-10, objections: 3, open: 0, note: "first mathematical attack with SageMath"}
---

# Families built as semidirect products: dihedral, affine, symmetric, Euclidean

The lessons before this one built the semidirect product $N \rtimes_\varphi H$ ([[grp.products.semidirect-product]]) and showed how to recognise one inside a group ([[grp.products.internal-semidirect-product]]). This lesson goes through four families of groups that are met everywhere and shows that each is a semidirect product: what the normal subgroup is, what the complement is, and how the complement acts.

**Conventions.** For $n \ge 3$, $D_n$ is the group of the $2n$ symmetries of a regular $n$-gon ([[grp.zoo.dn]], [[grp.zoo.dn-order]]). Label the corners by the elements of $\mathbb{Z}/n$ in order round the polygon. A symmetry permutes the corners, and it is determined by the permutation of the labels that it gives; the permutations that arise are exactly the $2n$ maps $x \mapsto x + b$ and $x \mapsto -x + b$ of $\mathbb{Z}/n$ ([[grp.zoo.dn-vertex-labelling]]). Throughout, $r$ is the symmetry with $x \mapsto x + 1$, a rotation through one $n$-th of a turn, and $s$ is the symmetry with $x \mapsto -x$, the reflection in the axis through the corner $0$. By convention $D_1$ is a cyclic group of order $2$ and $D_2$ is a Klein four-group. For a field $F$, $F^\times$ is the group of its non-zero elements under multiplication, and $\mathbb{F}_q$ is the field with $q$ elements. The affine map $x \mapsto ax + b$ is written $f_{a,b}$, and $t_b = f_{1,b}$ is the translation by $b$. Maps compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-pentagon-and-affine-maps-of-z5 check=attacked,script -->
**Two groups of maps of $\mathbb{Z}/5$.**

*Case 1: the symmetries of a regular pentagon.* Label the corners $0, 1, 2, 3, 4$ in order. The ten symmetries act on the labels as the ten maps

$$x \mapsto x + b \quad (\text{five rotations}), \qquad x \mapsto -x + b \quad (\text{five reflections}), \qquad b \in \mathbb{Z}/5 .$$

Two of these compose by substituting one into the other: with $\varepsilon, \varepsilon' = \pm 1$,

$$(\varepsilon x + b) \circ (\varepsilon' x + b') = \varepsilon\varepsilon'\, x + (\varepsilon b' + b) .$$

A rotation other than the identity moves every corner, since $x + b = x$ forces $b = 0$. The reflection $x \mapsto -x + b$ fixes the corner $x$ exactly when $2x = b$, that is $x = 3b$, because $3 \cdot 2 = 6 = 1$ in $\mathbb{Z}/5$. So each reflection fixes exactly one corner:

| reflection $x \mapsto -x + b$ with $b =$ | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| fixes the corner | $0$ | $3$ | $1$ | $4$ | $2$ |

Each reflection $g$ is its own inverse. Conjugating the rotation $x \mapsto x + 1$ by $g : x \mapsto -x + b$ gives $x \mapsto -\bigl((-x + b) + 1\bigr) + b = x - 1$: the rotation is reversed. The orders are: one element of order $1$, four of order $5$ and five of order $2$.

*Case 2: all the maps $x \mapsto ax + b$ of $\mathbb{Z}/5$.* Now let $a$ be any of $1, 2, 3, 4$ and $b$ any of $0, \dots, 4$: twenty maps $f_{a,b} : x \mapsto ax + b$, each a permutation of $\mathbb{Z}/5$ because $a$ has an inverse modulo $5$. They compose by the same substitution,

$$f_{a,b} \circ f_{c,d} = f_{ac,\ ad + b},$$

so they form a group, which contains the ten maps of Case 1 (those with $a = 1$ or $a = 4 = -1$). The map $f_{a,b}$ fixes $x$ exactly when $(1 - a)x = b$. For $a = 1$ and $b \ne 0$ there is no such $x$. For $a \ne 1$ there is exactly one, $x = b/(1 - a)$; for instance $x \mapsto 2x + 1$ fixes only $x = 1/(1-2) = -1 = 4$, and indeed $2 \cdot 4 + 1 = 9 = 4$. Conjugating the translation $x \mapsto x + 1$ by $f_{a,b}$ gives

$$f_{a,b} \circ t_1 \circ f_{a,b}^{-1} : x \mapsto a\bigl(a^{-1}(x - b) + 1\bigr) + b = x + a .$$

Sorted by order, the twenty maps are:

| multiplier $a$ | maps | order of each |
|---|---|---|
| $1$, $b = 0$ | $1$ | $1$ |
| $1$, $b \ne 0$ | $4$ | $5$ |
| $4$ | $5$ | $2$ |
| $2$ or $3$ | $10$ | $4$ |

**Prompt.** In each case find: a subgroup of order $5$ that is carried to itself by every conjugation; the set of maps fixing the point $0$; and what conjugation by a map fixing $0$ does to the subgroup of order $5$. How is each group assembled from these two subgroups? What is the same in the two cases and what differs?

<details>
<summary>What the two cases share</summary>

In both cases the five translations $t_b : x \mapsto x + b$ form a subgroup $T$ of order $5$, and a conjugate of a translation is a translation: conjugating $t_1$ gives $t_{-1}$ in Case 1 and $t_a$ in Case 2, and every translation is a power of $t_1$. So $T$ is a normal subgroup. In both cases every element outside $T$ fixes exactly one point.

The maps fixing $0$ are those with $b = 0$: the two maps $x \mapsto \pm x$ in Case 1, and the four maps $x \mapsto ax$ in Case 2. They form a subgroup $M$ which meets $T$ only in the identity, and $|T| \cdot |M|$ is $5 \cdot 2 = 10$ and $5 \cdot 4 = 20$, the order of the group. Every map is a translation after a map fixing $0$, in exactly one way: $f_{a,b} = t_b \circ f_{a,0}$. So each group is the semidirect product $T \rtimes M$ ([[grp.products.semidirect-finite-criterion]]).

What differs is the size of $M$ and so the way it acts on $T$. In Case 1 the one map of $M$ other than the identity turns each translation into its inverse. In Case 2 the map $x \mapsto ax$ turns $t_1$ into $t_a$, so $M$ acts on $T$ through every automorphism of $T$: there is "more than a flip on top". The first group is a subgroup of index $2$ in the second.

</details>

## Statements

<!-- unit: kind=theorem id=grp.products.dihedral-as-semidirect check=attacked -->
**Theorem (dihedral groups as semidirect products).** Let $n \ge 3$, and let $r, s \in D_n$ be as in the conventions.

1. $r$ has order $n$, $s$ has order $2$, $s \notin \langle r \rangle$, and $s r s^{-1} = r^{-1}$. The subgroup $\langle r \rangle$ of rotations is normal, of index $2$.
2. $D_n = \langle r \rangle \rtimes \langle s \rangle$. Every element of $D_n$ is $r^i s^j$ for exactly one pair $(i, j)$ with $0 \le i < n$ and $j \in \lbrace 0, 1 \rbrace$, and

$$(r^i s^j)(r^k s^l) = r^{\,i + (-1)^j k}\, s^{\,j + l} .$$

3. The map $(i, j) \mapsto r^i s^j$ is an isomorphism $C_n \rtimes_{-1} C_2 \to D_n$, where $C_n \rtimes_{-1} C_2$ is $\mathbb{Z}/n \rtimes \mathbb{Z}/2$ with the generator of $\mathbb{Z}/2$ acting on $\mathbb{Z}/n$ by $x \mapsto -x$ ([[grp.products.semidirect-product]]).
4. The element $r^i$ has order $n / \gcd(i, n)$, and every element $r^i s$ has order $2$.

For $n = 1$ and $n = 2$ the map $x \mapsto -x$ is the identity of $\mathbb{Z}/n$, so $C_n \rtimes_{-1} C_2 = C_n \times C_2$ is cyclic of order $2$ and a Klein four-group: with the conventions for $D_1$ and $D_2$, statement 3 holds for every $n \ge 1$ in the form $D_n \cong C_n \rtimes_{-1} C_2$.

*The infinite dihedral group.* Let $D_\infty$ be the group of the maps $x \mapsto x + k$ and $x \mapsto -x + k$ of $\mathbb{Z}$, $k \in \mathbb{Z}$, under composition ([[grp.zoo.infinite-dihedral]]). With $r : x \mapsto x + 1$ and $s : x \mapsto -x$, statements 1 to 3 hold with $n$ replaced by "infinite order": $\langle r \rangle$ is infinite cyclic and normal of index $2$, $s r s^{-1} = r^{-1}$, every element is $r^i s^j$ for exactly one $i \in \mathbb{Z}$ and $j \in \lbrace 0, 1 \rbrace$, and $D_\infty \cong \mathbb{Z} \rtimes_{-1} C_2$.

<!-- unit: kind=theorem id=grp.products.generalised-dihedral check=attacked -->
**Definition and theorem (generalised dihedral groups).** Let $A$ be an abelian group. Inversion $\iota : a \mapsto a^{-1}$ is an automorphism of $A$ with $\iota \circ \iota = \mathrm{id}$ ([[grp.homs.inversion-automorphism]]), so there is a homomorphism from $C_2 = \lbrace e, s \rbrace$ to $\operatorname{Aut}(A)$ sending $s$ to $\iota$. The *generalised dihedral group* of $A$ is

$$\operatorname{Dih}(A) = A \rtimes_\iota C_2 ,$$

with product $(a, e)(b, h) = (ab, h)$ and $(a, s)(b, h) = (a b^{-1}, sh)$. Identify $a \in A$ with $(a, e)$, so that $A$ is a normal subgroup of index $2$. Write $A[2] = \lbrace a \in A : a^2 = e \rbrace$ and $A^2 = \lbrace a^2 : a \in A \rbrace$; both are subgroups, because $A$ is abelian.

1. Every element $(a, s)$ outside $A$ has order $2$, and it conjugates each $b \in A$ to $b^{-1}$.
2. $\operatorname{Dih}(A)$ is abelian if and only if $a^2 = e$ for every $a \in A$. In that case the action is trivial and $\operatorname{Dih}(A) = A \times C_2$.
3. If some $a \in A$ has $a^2 \ne e$, the centre of $\operatorname{Dih}(A)$ is $A[2]$.
4. The conjugacy class of $(a, s)$ is $\lbrace (ab, s) : b \in A^2 \rbrace$. So the elements outside $A$ form $[A : A^2]$ conjugacy classes, each of size $|A^2|$.

By the theorem above, $\operatorname{Dih}(C_n) \cong D_n$ for every $n \ge 1$ and $\operatorname{Dih}(\mathbb{Z}) \cong D_\infty$. The hypothesis that $A$ is abelian is needed for the definition: for a non-abelian group, inversion is not an automorphism.

<!-- unit: kind=definition id=grp.products.affine-group check=attacked -->
**Definition and proposition (affine groups).** Let $F$ be a field.

*The affine group of the line.* $\operatorname{Aff}(F)$ is the set of maps $f_{a,b} : F \to F$, $x \mapsto ax + b$, with $a \in F^\times$ and $b \in F$. The pair $(a, b)$ is determined by the map, since $b = f_{a,b}(0)$ and $a = f_{a,b}(1) - b$; $a$ is the *multiplier* of $f_{a,b}$. Since

$$f_{a,b} \circ f_{c,d} = f_{ac,\ ad + b}, \qquad f_{1,0} = \mathrm{id}, \qquad f_{a,b}^{-1} = f_{a^{-1},\ -a^{-1} b},$$

$\operatorname{Aff}(F)$ is a group under composition. The same rule is the product of the matrices

$$\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix} \begin{pmatrix} c & d \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} ac & ad + b \\ 0 & 1 \end{pmatrix},$$

so $f_{a,b} \mapsto \begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ is an isomorphism from $\operatorname{Aff}(F)$ onto a subgroup of $GL_2(F)$.

*Its two subgroups.* The multiplier map $f_{a,b} \mapsto a$ is a surjective homomorphism $\operatorname{Aff}(F) \to F^\times$, by the composition rule. Its kernel is the group $T = \lbrace t_b : b \in F \rbrace$ of translations, which is therefore normal, and $b \mapsto t_b$ is an isomorphism $(F, +) \to T$. The maps fixing $0$ are the multiplications $M = \lbrace f_{a,0} : a \in F^\times \rbrace$, and $a \mapsto f_{a,0}$ is an isomorphism $F^\times \to M$. Since $f_{a,b} = t_b \circ f_{a,0}$ and $T \cap M = \lbrace \mathrm{id} \rbrace$,

$$\operatorname{Aff}(F) = T \rtimes M, \qquad f_{a,0} \circ t_b \circ f_{a,0}^{-1} = t_{ab} .$$

So $\operatorname{Aff}(F) \cong F \rtimes F^\times$, with $F^\times$ acting on $(F, +)$ by multiplication; under this isomorphism $f_{a,b}$ corresponds to the pair $(b, a)$, the translation part first. If $F = \mathbb{F}_q$ then $|\operatorname{Aff}(F)| = q(q - 1)$. More generally, for all $f_{c,d}$ and $f_{a,b}$,

$$f_{c,d} \circ f_{a,b} \circ f_{c,d}^{-1} = f_{a,\ cb + d(1 - a)} . \qquad (\dagger)$$

*In dimension $n$.* For $n \ge 1$, $AGL_n(F)$ is the group of maps $x \mapsto Ax + b$ of $F^n$ with $A \in GL_n(F)$ and $b \in F^n$. In the same way, $(Ax + b) \circ (Cx + d) = ACx + (Ad + b)$, the translations form a normal subgroup isomorphic to $(F^n, +)$, the maps fixing $0$ form a subgroup isomorphic to $GL_n(F)$, and $AGL_n(F) \cong F^n \rtimes GL_n(F)$ with $GL_n(F)$ acting on $F^n$ by $b \mapsto Ab$. So $\operatorname{Aff}(F) = AGL_1(F)$. The same groups appear in the cluster on linear groups as [[grp.linear.affine-group]].

<!-- unit: kind=theorem id=grp.products.affine-group-classes check=attacked -->
**Theorem (fixed points and conjugacy classes in the affine group of a line).** Let $F$ be a field and $G = \operatorname{Aff}(F)$.

1. A translation other than the identity fixes no point of $F$. Every $f_{a,b}$ with $a \ne 1$ fixes exactly one point, namely $b/(1 - a)$.
2. Two elements of $G$ that are conjugate have the same multiplier. The conjugacy classes of $G$ are: the identity alone; the set of all translations other than the identity; and, for each $a \in F^\times$ with $a \ne 1$, the set of all maps with multiplier $a$.
3. If $F = \mathbb{F}_q$, the classes have sizes $1$, $q - 1$, and $q$ repeated $q - 2$ times. There are $q$ classes, and the class equation is $q(q - 1) = 1 + (q - 1) + (q - 2)\, q$.
4. For $a \ne 1$, the order of $f_{a,b}$ is the order of $a$ in $F^\times$. If $F$ has characteristic $p > 0$, every translation other than the identity has order $p$; if $F$ has characteristic $0$, it has infinite order.

The fixed-point formula uses the inverse of $1 - a$. In a field this exists whenever $a \ne 1$. Over a ring such as $\mathbb{Z}/8$, a nonzero $1 - a$ can be a nonunit ([[grp.products.false-affine-fixed-point-over-rings]]).

<!-- unit: kind=theorem id=grp.products.sn-as-semidirect check=attacked -->
**Theorem (symmetric groups as semidirect products).**

1. Let $n \ge 2$ and let $t \in S_n$ be an odd permutation with $t^2 = e$, for example a transposition. Then $S_n = A_n \rtimes \langle t \rangle$.
2. Let $n \ge 3$. Then no complement of $A_n$ in $S_n$ is normal, and $S_n$ is not isomorphic to $A_n \times C_2$.
3. In $S_4$ let $V = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace$ and let $P = \lbrace \sigma \in S_4 : \sigma(4) = 4 \rbrace$, a copy of $S_3$. Then $V$ is normal in $S_4$ and

$$S_4 = V \rtimes P, \qquad S_4 / V \cong S_3 .$$

Also $A_4 = V \rtimes \langle (1\,2\,3) \rangle$ and $A_4 / V \cong C_3$.

For $n = 2$, part 1 reads $S_2 = \lbrace e \rbrace \rtimes S_2$, and $S_2 \cong A_2 \times C_2$ does hold; this is why part 2 needs $n \ge 3$.

<!-- unit: kind=theorem id=grp.products.euclidean-group check=attacked -->
**Theorem (the isometries of Euclidean space).** Let $n \ge 1$. Write $|x|$ for the length of $x \in \mathbb{R}^n$ and $\langle x, y \rangle$ for the standard inner product, so that $|x|^2 = \langle x, x \rangle$. An *isometry* of $\mathbb{R}^n$ is a map $f : \mathbb{R}^n \to \mathbb{R}^n$ with $|f(x) - f(y)| = |x - y|$ for all $x, y$; nothing else is assumed, not even that $f$ is a bijection. Let $O(n)$ be the group of real $n \times n$ matrices $A$ with $A^{\mathsf{T}} A = I$ ([[grp.linear.orthogonal-group]]).

1. Every isometry $f$ is $x \mapsto Ax + b$ for exactly one pair $(A, b)$ with $A \in O(n)$ and $b \in \mathbb{R}^n$; here $b = f(0)$. Conversely every such map is an isometry.
2. Hence every isometry is a bijection, and the isometries form a group $E(n)$ under composition.
3. The translations $t_b : x \mapsto x + b$ form a normal subgroup $T \cong (\mathbb{R}^n, +)$ of $E(n)$; the isometries fixing $0$ form a subgroup, which is $O(n)$ acting by $x \mapsto Ax$; and

$$E(n) = T \rtimes O(n), \qquad A \circ t_b \circ A^{-1} = t_{Ab} .$$

So $E(n) \cong \mathbb{R}^n \rtimes O(n)$, with $O(n)$ acting on $\mathbb{R}^n$ by $b \mapsto Ab$. It is the subgroup of $AGL_n(\mathbb{R})$ of the maps whose matrix is orthogonal.

The matrix $A$ is the *linear part* of $f$, and $f \mapsto A$ is a surjective homomorphism $E(n) \to O(n)$ with kernel $T$. For $n = 2$ this is [[grp.linear.euclidean-group-decomposition]], proved there for the plane; the group $E(2)$ is described in [[grp.zoo.euclidean-plane]].

<!-- unit: kind=theorem id=grp.products.point-stabiliser-normal-complement check=attacked -->
**Theorem (when the stabiliser of a point in $S_n$ has a normal complement).** Let $n \ge 1$ and let $P_n = \lbrace \sigma \in S_n : \sigma(n) = n \rbrace$, the stabiliser of the point $n$, a copy of $S_{n-1}$. There is a normal subgroup $K$ of $S_n$ with $S_n = K \rtimes P_n$ if and only if $n \le 4$. For $n \le 4$ the subgroup $K$ is unique:

| $n$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|
| $K$ | $\lbrace e \rbrace$ | $S_2$ | $A_3$ | $V$ |

Here $V$ is the subgroup of $S_4$ in [[grp.products.sn-as-semidirect]]. In every case $K$ has order $n$.

The word "normal" carries the statement. For every $n$ the cyclic subgroup $C$ generated by the $n$-cycle $(1\,2\,\cdots\,n)$ satisfies $C \cap P_n = \lbrace e \rbrace$ and $C P_n = S_n$, but $C$ is normal in $S_n$ only for $n \le 3$; the case $n = 4$ is the witness of [[grp.products.false-exact-factorisation-is-semidirect]].

## Proofs

<!-- unit: kind=proof id=grp.products.dihedral-as-semidirect.proof-rotations-and-one-reflection of=grp.products.dihedral-as-semidirect check=attacked -->
**Proof A of the theorem on dihedral groups: the rotations and one reflection.**

*Idea.* Work inside $D_n$. The rotations are a subgroup of index $2$, so they are normal; one reflection generates a subgroup of order $2$ that misses them; and the orders multiply to $2n$.

Compute with the labels in $\mathbb{Z}/n$; a symmetry is determined by its permutation of the labels ([[grp.zoo.dn-vertex-labelling]]).

*Part 1.* The power $r^i$ is $x \mapsto x + i$, which is the identity exactly when $n$ divides $i$. So $r$ has order $n$ and $\langle r \rangle$ has $n$ elements. The map $s \circ s$ is $x \mapsto -(-x) = x$, and $s$ is not the identity because it sends $1$ to $-1$, and $-1 \ne 1$ in $\mathbb{Z}/n$ when $n \ge 3$; so $s$ has order $2$. The symmetry $s$ fixes the label $0$ and is not the identity, while the only power of $r$ fixing $0$ is the identity; so $s \notin \langle r \rangle$. Next, $s r s^{-1}$ sends $x$ first to $-x$ (by $s^{-1} = s$), then to $-x + 1$, then to $x - 1$; that is the map $r^{-1}$. Finally $|D_n| = 2n$ ([[grp.zoo.dn-order]]), so $\langle r \rangle$ has index $2n / n = 2$, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]).

*Part 2.* Since $s \notin \langle r \rangle$ and $\langle s \rangle = \lbrace e, s \rbrace$, we have $\langle r \rangle \cap \langle s \rangle = \lbrace e \rbrace$. Also $|\langle r \rangle| \cdot |\langle s \rangle| = 2n = |D_n|$. By the finite criterion ([[grp.products.semidirect-finite-criterion]]), $D_n = \langle r \rangle \rtimes \langle s \rangle$. By unique factorisation ([[grp.products.semidirect-unique-factorisation]]), every element is $xy$ for exactly one $x \in \langle r \rangle$ and one $y \in \langle s \rangle$, that is, $r^i s^j$ for exactly one pair with $0 \le i < n$ and $j \in \lbrace 0, 1 \rbrace$. From $s r s^{-1} = r^{-1}$ we get $s r^k s^{-1} = (s r s^{-1})^k = r^{-k}$, so $s^j r^k s^{-j} = r^{(-1)^j k}$ for $j = 0, 1$, and

$$(r^i s^j)(r^k s^l) = r^i \,(s^j r^k s^{-j})\, s^{j} s^{l} = r^{\,i + (-1)^j k}\, s^{\,j + l} .$$

*Part 3.* By the recognition theorem ([[grp.products.internal-semidirect-product]]), $(x, y) \mapsto xy$ is an isomorphism $\langle r \rangle \rtimes_\varphi \langle s \rangle \to D_n$, where $\varphi$ is the conjugation action: $\varphi_{s^j}(r^k) = r^{(-1)^j k}$. Relabel $\langle r \rangle$ as $\mathbb{Z}/n$ by $r^i \mapsto i$ and $\langle s \rangle$ as $\mathbb{Z}/2$ by $s^j \mapsto j$ ([[grp.products.semidirect-relabel-factors]]); the action becomes $j : k \mapsto (-1)^j k$, which is the action of $C_n \rtimes_{-1} C_2$. The composite isomorphism $C_n \rtimes_{-1} C_2 \to D_n$ is $(i, j) \mapsto r^i s^j$.

*Part 4.* The order of $r^i$ is $n / \gcd(i, n)$ because $r$ has order $n$ ([[grp.foundations.order-of-power]]). By the product rule $(r^i s)(r^i s) = r^{i - i} s^2 = e$, and $r^i s \ne e$ because $r^i s \notin \langle r \rangle$; so $r^i s$ has order $2$.

*The infinite dihedral group.* The same steps apply. The map sending $x \mapsto \varepsilon x + k$ to $\varepsilon \in \lbrace 1, -1 \rbrace$ is a homomorphism, since composing two such maps multiplies the coefficients of $x$; its kernel is $\langle r \rangle$, the group of translations $x \mapsto x + k$, which is therefore normal, and it is infinite cyclic. The map $s$ has order $2$, is not a translation, and $s r s^{-1} : x \mapsto -(-x + 1) = x - 1$ is $r^{-1}$. Every element is $r^k$ or $r^k s : x \mapsto -x + k$. So $\langle r \rangle \langle s \rangle = D_\infty$ and $\langle r \rangle \cap \langle s \rangle = \lbrace e \rbrace$, which is the definition of $D_\infty = \langle r \rangle \rtimes \langle s \rangle$ ([[grp.products.semidirect-decomposition]]); the product rule and the isomorphism with $\mathbb{Z} \rtimes_{-1} C_2$ follow as in parts 2 and 3. $\blacksquare$

*Uses.* [[grp.zoo.dn-vertex-labelling]], [[grp.zoo.dn-order]], [[grp.cosets.index-two-normal]], [[grp.products.semidirect-finite-criterion]], [[grp.products.semidirect-unique-factorisation]], [[grp.products.internal-semidirect-product]], [[grp.products.semidirect-relabel-factors]], [[grp.foundations.order-of-power]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.dihedral-as-semidirect.proof-map-out-of-the-external-product of=grp.products.dihedral-as-semidirect check=attacked -->
**Proof B of the theorem on dihedral groups: a map out of the external product.**

*Idea.* Start from $C_n \rtimes_{-1} C_2$ and send $(i, j)$ to $r^i s^j$. The one condition for this to be a homomorphism is $s r s^{-1} = r^{-1}$. It is injective by looking at where the corner $0$ goes, and then a bijection because both groups have $2n$ elements.

Write $G = \mathbb{Z}/n \rtimes_\varphi \mathbb{Z}/2$ with $\varphi_j(i) = (-1)^j i$. The computations with labels in part 1 of Proof A give $r^n = e$, $s^2 = e$, $s \ne e$ and $s r s^{-1} = r^{-1}$; nothing else from Proof A is used. Because $r^n = e$, the rule $\alpha(i) = r^i$ is a well-defined homomorphism $\mathbb{Z}/n \to D_n$; because $s^2 = e$, the rule $\beta(j) = s^j$ is a well-defined homomorphism $\mathbb{Z}/2 \to D_n$ ([[grp.homs.homs-from-cyclic]]). The condition $(\ast)$ of the universal property of the semidirect product ([[grp.products.semidirect-universal-property]]) reads

$$\alpha\bigl(\varphi_j(i)\bigr) = \beta(j)\, \alpha(i)\, \beta(j)^{-1}, \qquad\text{that is,}\qquad r^{(-1)^j i} = s^j\, r^i\, s^{-j} .$$

For $j = 0$ both sides are $r^i$. For $j = 1$ the right side is $s r^i s^{-1} = (s r s^{-1})^i = r^{-i}$, the left side. So there is a homomorphism $\theta : G \to D_n$ with $\theta(i, j) = \alpha(i)\beta(j) = r^i s^j$.

*$\theta$ is injective.* Suppose $r^i s^j = e$. Apply both sides to the label $0$: $s^j$ fixes $0$ and $r^i$ sends $0$ to $i$, so $i = 0$ in $\mathbb{Z}/n$. Then $s^j = e$, and since $s \ne e$, $j = 0$. So the kernel of $\theta$ is trivial, and $\theta$ is injective ([[grp.homs.injective-iff-trivial-kernel]]).

*$\theta$ is surjective.* $G$ has $2n$ elements and so has $D_n$ ([[grp.zoo.dn-order]]); an injective map between finite sets of the same size is a bijection.

So $\theta$ is an isomorphism, which is part 3. It carries the subgroups $\widehat{N}$ and $\widehat{H}$ of $G$ onto $\langle r \rangle$ and $\langle s \rangle$, so by part 3 of the recognition theorem ([[grp.products.internal-semidirect-product]]) $\langle r \rangle$ is normal and $D_n = \langle r \rangle \rtimes \langle s \rangle$; the unique form $r^i s^j$ and the product rule are the coordinates and the multiplication of $G$ carried across $\theta$. That is parts 1 and 2. Part 4 is proved as in Proof A. $\blacksquare$

*Uses.* [[grp.products.semidirect-universal-property]], [[grp.homs.homs-from-cyclic]], [[grp.homs.injective-iff-trivial-kernel]], [[grp.zoo.dn-order]], [[grp.products.internal-semidirect-product]].
*Packaging.* Direct: a homomorphism is built, then shown to be a bijection by counting.

**Comparing the two proofs.** Proof A works inside $D_n$: it needs a normal subgroup, and it gets normality from the index, so it uses $|D_n| = 2n$ at the start. Proof B works from outside: it needs only the three relations $r^n = e$, $s^2 = e$, $s r s^{-1} = r^{-1}$ to get a homomorphism, and uses $|D_n| = 2n$ only at the end, for surjectivity. Proof B shows something Proof A hides: any group containing elements $x, y$ with $x^n = e$, $y^2 = e$ and $y x y^{-1} = x^{-1}$ receives a homomorphism from $C_n \rtimes_{-1} C_2$, so such a group has a subgroup $\langle x, y \rangle$ that is a quotient of a dihedral group (Exercise 17 uses this). Proof A shows what Proof B hides: where the decomposition sits geometrically, as rotations and one reflection, and that any reflection would serve as well as $s$. Proof A is the pattern for recognising a product inside a given group; Proof B is the pattern for groups given by generators and relations ([[grp.free.von-dyck]]).

<!-- unit: kind=proof id=grp.products.generalised-dihedral.proof-multiply-out-the-pairs of=grp.products.generalised-dihedral check=attacked -->
**Proof of the theorem on generalised dihedral groups.**

*Idea.* Parts 1 and 4 are computations with the product rule for pairs. Parts 2 and 3 are the general criteria for a semidirect product to be abelian and for an element to be central, read for the inversion action.

*Part 1.* By the product rule, $(a, s)(a, s) = (a a^{-1}, s^2) = (e, e)$, and $(a, s)$ is not the identity. So $(a, s)$ has order $2$ and is its own inverse. For $b \in A$,

$$(a, s)(b, e)(a, s)^{-1} = (a b^{-1}, s)(a, s) = (a b^{-1} a^{-1}, e) = (b^{-1}, e),$$

where the last step uses that $A$ is abelian.

*Part 2.* A semidirect product $N \rtimes_\varphi H$ is abelian exactly when $N$ and $H$ are abelian and the action is trivial ([[grp.products.semidirect-abelian-iff]]). Here $A$ and $C_2$ are abelian, and the action is trivial exactly when $\iota$ is the identity map, that is, $a^{-1} = a$, or $a^2 = e$, for every $a$. With the trivial action the product rule is that of $A \times C_2$ ([[grp.products.semidirect-direct-iff-trivial-action]]).

*Part 3.* By the theorem on the centre ([[grp.products.semidirect-centre]]), with $N = A$ abelian, $(a, h)$ is central exactly when $h$ is central in $C_2$, which always holds; $\varphi_k(a) = a$ for every $k \in C_2$, which says $a^{-1} = a$; and $\varphi_h = \mathrm{id}_A$. Suppose some element of $A$ is not its own inverse. Then $\varphi_s = \iota$ is not the identity, so the third condition forces $h = e$, and the central elements are the $(a, e)$ with $a^2 = e$.

*Part 4.* Let $a, b \in A$. Conjugating $(a, s)$ by an element of $A$:

$$(b, e)(a, s)(b, e)^{-1} = (ba, s)(b^{-1}, e) = (b a b, s) = (a b^2, s) .$$

Conjugating by an element outside $A$, which is its own inverse by part 1:

$$(b, s)(a, s)(b, s) = (b a^{-1}, e)(b, s) = (b a^{-1} b, s) = \bigl(a\, (a^{-1} b)^2, s\bigr) .$$

Both results are $(ac, s)$ with $c \in A^2$, and the first formula reaches every such element. So the class of $(a, s)$ is $\lbrace (ac, s) : c \in A^2 \rbrace$. The map $c \mapsto (ac, s)$ is a bijection from $A^2$ to this class, so the class has $|A^2|$ elements, and two elements $(a, s)$, $(a', s)$ are in the same class exactly when $a' \in a A^2$. So the classes outside $A$ correspond to the cosets of $A^2$ in $A$, and there are $[A : A^2]$ of them. $\blacksquare$

*Uses.* [[grp.products.semidirect-product]], [[grp.products.semidirect-abelian-iff]], [[grp.products.semidirect-direct-iff-trivial-action]], [[grp.products.semidirect-centre]].
*Packaging.* Direct. One proof is given: each part is a computation, and no second idea was found that is more than the same computation rearranged.

<!-- unit: kind=proof id=grp.products.affine-group-classes.proof-solve-for-the-fixed-point of=grp.products.affine-group-classes check=attacked -->
**Proof A of the theorem on affine groups: solve for the fixed point, then move it.**

*Idea.* The equation $ax + b = x$ is linear in $x$, with one solution when $a \ne 1$. Conjugating by a translation slides the fixed point anywhere without changing the multiplier, and the multiplier cannot change under conjugation because it is a homomorphism to an abelian group.

*Part 1.* $f_{a,b}(x) = x$ says $(1 - a)x = b$. If $a = 1$ this says $b = 0$: a translation other than the identity fixes nothing. If $a \ne 1$ then $1 - a$ is a non-zero element of the field $F$, so it has an inverse, and the equation has exactly one solution, $x = b/(1 - a)$.

*Part 2.* Let $m : G \to F^\times$ be the multiplier map, a homomorphism ([[grp.products.affine-group]]). Since $F^\times$ is abelian, $m(g f g^{-1}) = m(g)\, m(f)\, m(g)^{-1} = m(f)$: conjugate elements have the same multiplier. So each class lies inside the set of maps with one multiplier. The identity is a class by itself. For the rest use the formula $(\dagger)$ of [[grp.products.affine-group]]:

$$f_{c,d} \circ f_{a,b} \circ f_{c,d}^{-1} = f_{a,\ cb + d(1 - a)} .$$

*Translations.* Take $a = 1$ and $b \ne 0$: the conjugates of $t_b$ are the $t_{cb}$ with $c \in F^\times$. Any translation $t_{b'}$ with $b' \ne 0$ is among them, with $c = b'/b$, and $t_0$ is not, since $cb \ne 0$. So the translations other than the identity form one class.

*Multiplier $a \ne 1$.* Take $c = 1$: conjugating $f_{a,b}$ by $t_d$ gives $f_{a,\ b + d(1-a)}$. As $d$ runs through $F$, so does $b + d(1 - a)$, because $1 - a \ne 0$. So every map with multiplier $a$ is conjugate to $f_{a,b}$, and by the first paragraph nothing else is. In terms of part 1: if $f$ fixes $x_0$ then $g f g^{-1}$ fixes $g(x_0)$, and conjugating by the translation $t_d$ moves the fixed point to $x_0 + d$.

*Part 3.* For $F = \mathbb{F}_q$ there are $q - 1$ translations other than the identity, and for each of the $q - 2$ values $a \ne 0, 1$ there are $q$ maps with multiplier $a$, one for each $b$. That gives $1 + 1 + (q - 2) = q$ classes of the stated sizes. (For $q = 2$ the classes are the identity and the one other element.)

*Part 4.* Let $a \ne 1$. By part 2, $f_{a,b}$ is conjugate to $f_{a,0}$, and conjugate elements have the same order. By the composition rule $f_{a,0}^k = f_{a^k, 0}$, which is the identity exactly when $a^k = 1$. So the order of $f_{a,b}$ is the order of $a$. For a translation, $t_b^k = t_{kb}$, and for $b \ne 0$ the element $kb = (k \cdot 1)\, b$ is $0$ exactly when $k \cdot 1 = 0$ in $F$: for $k \ge 1$ that happens exactly when the characteristic is a prime $p$ dividing $k$. $\blacksquare$

*Uses.* [[grp.products.affine-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.affine-group-classes.proof-centraliser-is-a-point-stabiliser of=grp.products.affine-group-classes check=attacked -->
**Proof B of part 3: count each class through a centraliser.**

*Idea.* For a finite group, the size of a class is the index of a centraliser. An element with a single fixed point can commute only with elements fixing that point, and the stabiliser of a point is abelian; so the centraliser is the stabiliser, of order $q - 1$, and the class has $q$ elements.

Let $F = \mathbb{F}_q$ and $G = \operatorname{Aff}(F)$, of order $q(q-1)$. This proof takes part 1 from Proof A, and the fact that conjugate elements have the same multiplier.

*The stabiliser of a point.* $G$ acts on $F$, and the translations carry any point to any other, so the action is transitive and every stabiliser $G_x$ has order $q(q-1)/q = q - 1$ ([[grp.actions.orbit-stabiliser]]). The stabiliser of $0$ is $M \cong F^\times$, which is abelian; the stabiliser of $x$ is the conjugate $t_x M t_x^{-1}$ ([[grp.actions.stabilisers-conjugate]]), so it is abelian too.

*Multiplier $a \ne 1$.* Let $f$ have multiplier $a \ne 1$ and fixed point $x_0$. If $g \in G$ commutes with $f$, then $f(g(x_0)) = g(f(x_0)) = g(x_0)$, so $g(x_0)$ is a fixed point of $f$; by part 1 it is $x_0$. So the centraliser $C_G(f)$ lies in $G_{x_0}$. Conversely $G_{x_0}$ is abelian and contains $f$, so it lies in $C_G(f)$. Hence $C_G(f) = G_{x_0}$ has order $q - 1$, and the class of $f$ has $|G| / |C_G(f)| = q$ elements ([[grp.actions.class-equation]]). The class lies in the set of maps with multiplier $a$, which has $q$ elements; so it is that set.

*Translations.* Let $b \ne 0$. By $(\dagger)$, $f_{c,d}$ commutes with $t_b$ exactly when $t_{cb} = t_b$, that is, $c = 1$. So $C_G(t_b) = T$, of order $q$, and the class of $t_b$ has $q - 1$ elements. It lies in the set of translations other than the identity, because $T$ is normal; that set has $q - 1$ elements; so the class is that set. $\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.actions.stabilisers-conjugate]], [[grp.actions.class-equation]], [[grp.products.affine-group]], and part 1.
*Packaging.* Direct: each class is trapped inside a set of the same size.

**Comparing the two proofs.** Proof A exhibits the conjugating element (a translation, or a multiplication) and works over every field, finite or not. Proof B finds no conjugating element; it counts, so it needs $F$ finite, but it gives more information on the way: the centraliser of an element with multiplier $a \ne 1$ is the stabiliser of its fixed point, and the centraliser of a translation is $T$. Both rest on the same fact, that a map with $a \ne 1$ has exactly one fixed point. Proof A's idea carries over to $AGL_n(F)$ only for those maps whose matrix $A$ has $I - A$ invertible; Proof B's idea, that an element commuting with $f$ must preserve the set of fixed points of $f$, holds for every action.

<!-- unit: kind=proof id=grp.products.sn-as-semidirect.proof-sign-and-centre of=grp.products.sn-as-semidirect check=attacked -->
**Proof of parts 1 and 2 of the theorem on symmetric groups.**

*Idea.* An odd permutation of order $2$ generates a subgroup of order $2$ outside $A_n$. A normal subgroup of order $2$ would be central, and $S_n$ has trivial centre for $n \ge 3$.

*Part 1.* $A_n$ is the kernel of the sign, a normal subgroup of index $2$ for $n \ge 2$ ([[grp.permutations.alternating-group]]), so $|A_n| = n!/2$. Since $t$ is odd, $t \ne e$ and $t \notin A_n$; since $t^2 = e$, $\langle t \rangle = \lbrace e, t \rbrace$. So $A_n \cap \langle t \rangle = \lbrace e \rbrace$ and $|A_n| \cdot |\langle t \rangle| = n!$. By the finite criterion ([[grp.products.semidirect-finite-criterion]]), $S_n = A_n \rtimes \langle t \rangle$.

*Part 2.* Let $n \ge 3$ and let $H$ be a complement of $A_n$. Then $H \cong S_n / A_n$ has order $2$ ([[grp.products.semidirect-unique-factorisation]]); say $H = \lbrace e, u \rbrace$. If $H$ were normal, then for every $g$ the element $g u g^{-1}$ would lie in $H$ and not be $e$, so $g u g^{-1} = u$: $u$ would be a central element other than $e$. But $Z(S_n) = \lbrace e \rbrace$ for $n \ge 3$ ([[grp.permutations.centre-of-sn]]). So $H$ is not normal. For the last claim, let $c$ generate $C_2$. The element $(e, c)$ of $A_n \times C_2$ is central and is not the identity. An isomorphism carries the centre onto the centre, so a group isomorphic to $A_n \times C_2$ has a central element other than the identity, and $S_n$ has none. $\blacksquare$

*Uses.* [[grp.permutations.alternating-group]], [[grp.permutations.sign]], [[grp.products.semidirect-finite-criterion]], [[grp.products.semidirect-unique-factorisation]], [[grp.permutations.centre-of-sn]].
*Packaging.* Part 1 direct; part 2 by contradiction.

<!-- unit: kind=proof id=grp.products.sn-as-semidirect.proof-point-stabiliser-misses-v4 of=grp.products.sn-as-semidirect check=attacked -->
**Proof A of part 3: the stabiliser of a point misses $V$.**

*Idea.* Each element of $V$ other than $e$ moves every point, so none fixes $4$; and $4 \times 6 = 24$.

$V$ is a normal subgroup of $S_4$ contained in $A_4$ ([[grp.permutations.klein-four-in-s4]]): it consists of $e$ and the three permutations of cycle type $2 + 2$, the product of two of those is the third, and conjugation preserves cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). Each of $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ moves the point $4$, so $V \cap P = \lbrace e \rbrace$. The subgroup $P$ consists of the $3! = 6$ permutations of $1, 2, 3$, so $|V| \cdot |P| = 4 \cdot 6 = 24 = |S_4|$. By the finite criterion ([[grp.products.semidirect-finite-criterion]]), $S_4 = V \rtimes P$. A complement is isomorphic to the quotient ([[grp.products.semidirect-unique-factorisation]]), so $S_4/V \cong P \cong S_3$.

For $A_4$: $V$ is normal in $A_4$ because it is normal in $S_4$. The subgroup $\langle (1\,2\,3) \rangle$ has order $3$ and lies in $P$, so it meets $V$ only in $e$, and $4 \cdot 3 = 12 = |A_4|$. By the finite criterion again $A_4 = V \rtimes \langle (1\,2\,3) \rangle$, and $A_4 / V \cong \langle (1\,2\,3) \rangle \cong C_3$. $\blacksquare$

*Uses.* [[grp.permutations.klein-four-in-s4]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.products.semidirect-finite-criterion]], [[grp.products.semidirect-unique-factorisation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.sn-as-semidirect.proof-act-on-the-three-pairings of=grp.products.sn-as-semidirect check=attacked -->
**Proof B of part 3: let $S_4$ act on the three pairings.**

*Idea.* There are three ways to split four points into two pairs, and $S_4$ permutes them. The kernel of this action is $V$, and the permutations fixing the point $4$ act on the three pairings exactly as they act on $1, 2, 3$.

A *pairing* is a splitting of the set with elements $1, 2, 3, 4$ into two subsets of two elements. There are three, one for each partner of $4$:

$$\Pi_1 = 14 \mid 23, \qquad \Pi_2 = 24 \mid 13, \qquad \Pi_3 = 34 \mid 12 .$$

A permutation $\sigma$ carries the pairing $ab \mid cd$ to the pairing $\sigma(a)\sigma(b) \mid \sigma(c)\sigma(d)$. The identity carries each pairing to itself, and applying $\tau$ and then $\sigma$ is applying $\sigma\tau$; so this is an action of $S_4$ on the set of three pairings, and it gives a homomorphism $\theta$ from $S_4$ to the group of permutations of that set, a group with $6$ elements ([[grp.actions.permutation-representation]]).

*On $P$.* Let $\sigma \in P$. The pairing $\sigma \cdot \Pi_j$ pairs $\sigma(4) = 4$ with $\sigma(j)$, so $\sigma \cdot \Pi_j = \Pi_{\sigma(j)}$. So $\sigma$ permutes the pairings as it permutes their indices $1, 2, 3$. Different elements of $P$ permute $1, 2, 3$ differently, and every permutation of $1, 2, 3$ comes from an element of $P$. Hence $\theta$ restricted to $P$ is a bijection from $P$ onto the group of all permutations of the three pairings. In particular $\theta$ is surjective, and $P \cap \ker\theta = \lbrace e \rbrace$.

*The kernel.* By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $|\ker\theta| = 24/6 = 4$. The permutation $(a\,b)(c\,d)$ carries $ab \mid cd$ to itself; it carries $ac \mid bd$ to $bd \mid ac$, the same pairing; and it carries $ad \mid bc$ to $bc \mid ad$, the same pairing. So the three permutations of cycle type $2 + 2$ lie in the kernel, and with $e$ they are four elements. Hence $\ker\theta = V$. This shows that $V$ is a subgroup and that it is normal ([[grp.homs.kernel-normal]]), and that $S_4 / V$ is isomorphic to the group of permutations of three objects, $S_3$.

*The decomposition.* $V \cap P = \ker\theta \cap P = \lbrace e \rbrace$. For $g \in S_4$ choose $\sigma \in P$ with $\theta(\sigma) = \theta(g)$; then $g\sigma^{-1} \in \ker\theta = V$, so $g \in VP$. Hence $S_4 = V \rtimes P$.

*For $A_4$.* The elements of $V$ are even, so $V \le A_4$. If $g \in A_4$ and $g = v\sigma$ with $v \in V$, $\sigma \in P$, then $\sigma = v^{-1} g$ is even; the even elements of $P$ are $e$, $(1\,2\,3)$ and $(1\,3\,2)$. So $A_4 = V \langle (1\,2\,3) \rangle$ with $V \cap \langle (1\,2\,3) \rangle = \lbrace e \rbrace$, which gives $A_4 = V \rtimes \langle (1\,2\,3) \rangle$. The restriction of $\theta$ to $A_4$ has kernel $V$ and image $\theta(\langle (1\,2\,3) \rangle)$, of order $3$; so $A_4 / V \cong C_3$. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.permutation-representation]], [[grp.homs.first-isomorphism]], [[grp.homs.kernel-normal]].
*Packaging.* Direct.

**Comparing the two proofs of part 3.** Proof A needs to know beforehand that $V$ is a normal subgroup, and then only counts. Proof B does not: $V$ appears as a kernel, so it is a normal subgroup for free, and the quotient $S_3$ is explained, as the permutations of the three pairings. Proof A obtains the quotient from the complement; Proof B obtains the complement from the quotient, as a subgroup on which $\theta$ is a bijection, which is the same as a homomorphic section of $\theta$ ([[grp.products.split-iff-section]]). Proof A's method applies when a normal subgroup and a subgroup with trivial intersection have orders whose product is the order of the group. Proof B's method needs a set to act on, and gives nothing for $n \ge 5$: there $S_n$ has no normal subgroup to play the part of $V$ ([[grp.products.point-stabiliser-normal-complement]]).

<!-- unit: kind=proof id=grp.products.euclidean-group.proof-subtract-the-image-of-the-origin of=grp.products.euclidean-group check=attacked -->
**Proof of the theorem on isometries.**

*Idea.* Follow $f$ by the translation that brings $f(0)$ back to $0$. The result is an isometry fixing the origin; it preserves lengths, hence inner products, and a map that preserves inner products is linear.

*Maps of the stated form are isometries.* If $A^{\mathsf{T}} A = I$ then $\langle Au, Au \rangle = u^{\mathsf{T}} A^{\mathsf{T}} A u = \langle u, u \rangle$ for every $u$, so $|(Ax + b) - (Ay + b)| = |A(x - y)| = |x - y|$.

*Part 1.* Let $f$ be an isometry, $b = f(0)$, and $g(x) = f(x) - b$. Then $g$ is an isometry, since $g(x) - g(y) = f(x) - f(y)$, and $g(0) = 0$.

*Step 1: $g$ preserves lengths.* $|g(x)| = |g(x) - g(0)| = |x - 0| = |x|$.

*Step 2: $g$ preserves inner products.* For all vectors $u, v$, expanding $|u - v|^2 = \langle u - v, u - v \rangle$ gives $2\langle u, v \rangle = |u|^2 + |v|^2 - |u - v|^2$. Apply this to $u = g(x)$, $v = g(y)$, and use step 1 and $|g(x) - g(y)| = |x - y|$:

$$2\langle g(x), g(y) \rangle = |x|^2 + |y|^2 - |x - y|^2 = 2\langle x, y \rangle .$$

*Step 3: $g$ is linear.* Let $x, y \in \mathbb{R}^n$ and $c, d \in \mathbb{R}$, and put $z = cx + dy$. Expand $|g(z) - c\,g(x) - d\,g(y)|^2$ as a sum of inner products of pairs taken from $g(z), g(x), g(y)$, with coefficients built from $c$ and $d$. By step 2 each of these inner products equals the inner product of the corresponding pair from $z, x, y$. So the sum equals the same expansion of $|z - cx - dy|^2$, which is $0$. Hence $g(cx + dy) = c\,g(x) + d\,g(y)$.

*Step 4: the matrix of $g$ is orthogonal.* Let $A$ be the matrix of the linear map $g$. By step 2, $\langle Ax, Ay \rangle = \langle x, y \rangle$, that is, $x^{\mathsf{T}} (A^{\mathsf{T}} A) y = x^{\mathsf{T}} y$ for all $x, y$; taking $x, y$ among the standard basis vectors shows that every entry of $A^{\mathsf{T}} A$ equals the corresponding entry of $I$.

So $f(x) = Ax + b$ with $A \in O(n)$. The pair is unique: $b = f(0)$, and then $Ax = f(x) - b$ for every $x$ determines $A$.

*Part 2.* For $A \in O(n)$ the matrix $A$ is invertible with inverse $A^{\mathsf{T}}$, so $x \mapsto Ax + b$ is a bijection with inverse $x \mapsto A^{-1}x - A^{-1}b$; and $A^{-1} \in O(n)$ because $O(n)$ is a group. The composite $(Ax + b) \circ (Cx + d)$ is $x \mapsto ACx + (Ad + b)$, and $AC \in O(n)$. The identity map is $x \mapsto Ix + 0$. So by part 1 the isometries are closed under composition and inverses and contain the identity: they form a group $E(n)$ of bijections of $\mathbb{R}^n$.

*Part 3.* By the composition rule, the map $\lambda : E(n) \to O(n)$ sending $x \mapsto Ax + b$ to $A$ is a homomorphism. It is surjective, since $x \mapsto Ax$ is an isometry. Its kernel is the set of maps $x \mapsto x + b$, which is $T$; so $T$ is normal, and $b \mapsto t_b$ is an isomorphism $(\mathbb{R}^n, +) \to T$ because $t_b \circ t_d = t_{b+d}$. An isometry $x \mapsto Ax + b$ fixes $0$ exactly when $b = 0$, so the isometries fixing $0$ are the maps $x \mapsto Ax$, a subgroup isomorphic to $O(n)$. A translation fixing $0$ is the identity, so the two subgroups meet only in the identity; and $x \mapsto Ax + b$ is $t_b$ after $x \mapsto Ax$. So $E(n) = T \rtimes O(n)$ by the definition ([[grp.products.semidirect-decomposition]]). The conjugation action is

$$A \circ t_b \circ A^{-1} : x \mapsto A(A^{-1}x + b) = x + Ab ,$$

and the recognition theorem with a relabelling of $T$ as $\mathbb{R}^n$ ([[grp.products.internal-semidirect-product]], [[grp.products.semidirect-relabel-factors]]) gives $E(n) \cong \mathbb{R}^n \rtimes O(n)$ with the action $b \mapsto Ab$. $\blacksquare$

*Uses.* [[grp.linear.orthogonal-group]], [[grp.homs.kernel-normal]], [[grp.products.semidirect-decomposition]], [[grp.products.internal-semidirect-product]], [[grp.products.semidirect-relabel-factors]].
*Packaging.* Direct. One proof is given. Another route to step 3 shows first that an isometry carries the point dividing a segment in a given ratio to the point dividing the image segment in the same ratio; it reaches the same linear map and the rest of the proof is unchanged, so it is not written out.

<!-- unit: kind=proof id=grp.products.point-stabiliser-normal-complement.proof-normal-subgroup-of-order-n of=grp.products.point-stabiliser-normal-complement check=attacked -->
**Proof A of the theorem on point stabilisers: a normal subgroup of order $n$.**

*Idea.* A normal complement has order $n!/(n-1)! = n$. For $n \le 4$ there is one; for $n \ge 5$ the list of normal subgroups of $S_n$ has no member of order $n$.

*The order of $K$.* If $S_n = K \rtimes P_n$ then $|K| \cdot |P_n| = |S_n|$ ([[grp.products.semidirect-finite-criterion]]), so $|K| = n!/(n-1)! = n$.

*$n \le 4$: existence.* For $n = 1$ the group is trivial and $K = \lbrace e \rbrace$. For $n = 2$, $P_2 = \lbrace e \rbrace$ and $K = S_2$. For $n = 3$, $P_3 = \langle (1\,2) \rangle$ and $S_3 = A_3 \rtimes \langle (1\,2) \rangle$ by part 1 of [[grp.products.sn-as-semidirect]]. For $n = 4$, $S_4 = V \rtimes P_4$ by part 3 of that theorem.

*$n \le 4$: uniqueness.* $K$ is a normal subgroup of order $n$. For $n = 1, 2$ there is one subgroup of order $n$. For $n = 3$, a subgroup of order $3$ consists of $e$ and two elements of order $3$, and $S_3$ has only two elements of order $3$, the two $3$-cycles; so $K = A_3$. For $n = 4$, the normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$ ([[grp.permutations.normal-subgroups-of-s4]]), of orders $1, 4, 12, 24$; so $K = V$.

*$n \ge 5$.* The normal subgroups of $S_n$ are $\lbrace e \rbrace$, $A_n$ and $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]), of orders $1$, $n!/2$ and $n!$. Now $n > 1$, and $n!/2 = n \cdot (n-1)!/2 \ge 12\,n > n$ because $(n-1)! \ge 24$. So no normal subgroup has order $n$, and there is no $K$. $\blacksquare$

*Uses.* [[grp.products.semidirect-finite-criterion]], [[grp.products.sn-as-semidirect]], [[grp.permutations.normal-subgroups-of-s4]], [[grp.permutations.normal-subgroups-of-sn]].
*Packaging.* Direct, by cases on $n$.

<!-- unit: kind=proof id=grp.products.point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement of=grp.products.point-stabiliser-normal-complement check=attacked -->
**Proof B of the case $n \ge 5$: the stabiliser would act on $K$ by too many automorphisms.**

*Idea.* A normal complement $K$ can be matched with the $n$ points, so that conjugation by $P_n$ on $K$ becomes the action of $P_n$ on the points. Then every permutation of the elements of $K$ other than $e$ would be an automorphism of $K$. But an automorphism that fixes $a$ and $b$ must fix $ab$.

Suppose $n \ge 5$ and $S_n = K \rtimes P_n$ with $K$ normal. As in Proof A, $|K| = n$.

*Step 1: match $K$ with the points.* Define $\beta : K \to \lbrace 1, \dots, n \rbrace$ by $\beta(k) = k(n)$. If $\beta(k) = \beta(k')$ then $k'^{-1} k$ fixes $n$, so it lies in $K \cap P_n = \lbrace e \rbrace$, and $k = k'$. So $\beta$ is injective, and since $|K| = n$ it is a bijection. It sends $e$ to the point $n$.

*Step 2: conjugation becomes the action on points.* Let $\sigma \in P_n$. Conjugation by $\sigma$ maps $K$ to itself because $K$ is normal, and it is an automorphism $\gamma_\sigma$ of $K$. For $k \in K$, using $\sigma^{-1}(n) = n$,

$$\beta(\sigma k \sigma^{-1}) = \sigma\bigl(k(\sigma^{-1}(n))\bigr) = \sigma\bigl(k(n)\bigr) = \sigma\bigl(\beta(k)\bigr) .$$

*Step 3: four elements.* $K$ has $n - 1 \ge 4$ elements other than $e$. Choose $a \in K$ with $a \ne e$. Choose $b \in K$ outside the set with elements $e, a, a^{-1}$; this is possible because $K$ has at least $5$ elements. Put $c = ab$. Then $c \ne e$ because $b \ne a^{-1}$; $c \ne a$ because $b \ne e$; and $c \ne b$ because $a \ne e$. Choose $d \in K$ different from $e, a, b, c$; this is possible because $K$ has at least $5$ elements.

*Step 4: the contradiction.* The points $\beta(c)$ and $\beta(d)$ are different from each other and from $n = \beta(e)$. Let $\sigma$ be the transposition exchanging $\beta(c)$ and $\beta(d)$. It fixes $n$, so $\sigma \in P_n$, and it fixes the points $\beta(a)$ and $\beta(b)$. By step 2, $\beta(\gamma_\sigma(a)) = \sigma(\beta(a)) = \beta(a)$, so $\gamma_\sigma(a) = a$; likewise $\gamma_\sigma(b) = b$. Since $\gamma_\sigma$ is a homomorphism, $\gamma_\sigma(c) = \gamma_\sigma(a)\gamma_\sigma(b) = ab = c$. But by step 2, $\beta(\gamma_\sigma(c)) = \sigma(\beta(c)) = \beta(d)$, so $\gamma_\sigma(c) = d \ne c$. This contradiction shows that no such $K$ exists. $\blacksquare$

*Uses.* [[grp.products.semidirect-finite-criterion]], [[grp.cosets.normal-subgroup]], [[grp.homs.inner-automorphism]].
*Packaging.* Contradiction.

**Comparing the two proofs.** Proof A quotes the list of normal subgroups of $S_n$ for $n \ge 5$, which rests on the simplicity of $A_n$. Proof B uses nothing about $S_n$ beyond the transpositions in $P_n$, and it shows why the boundary falls at $4$: for $n = 4$ the three elements of $K$ other than $e$ are $a$, $b$ and $ab$, there is no fourth element $d$, and all six permutations of the three are automorphisms of the Klein four-group; for $n = 3$ the two elements are $a$ and $a^{-1}$. Proof A adapts at once to $A_n$, which is simple for $n \ge 5$ (Exercise 20). Proof B adapts to any group of permutations whose point stabiliser moves the other points freely enough: in the planned unit [[grp.permutations.regular-normal-subgroup]] the same matching is the general statement, and Exercise 21 takes from it that such a $K$ must have prime power order. The matching in step 1 is the move [[tech.frattini-argument]] read backwards: $S_n = K P_n$ says exactly that $K$ carries the point $n$ to every point.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-dihedral-element-orders check=attacked,script -->
**Example (the orders of the elements of $D_4$, $D_5$ and $D_6$).** By part 4 of [[grp.products.dihedral-as-semidirect]], the $n$ elements $r^i s$ of $D_n$ have order $2$, and $r^i$ has order $n/\gcd(i, n)$. Counting the elements of each order:

| group | order $1$ | order $2$ | other orders |
|---|---|---|---|
| $D_4$ | $1$ | $5$: $r^2$ and four reflections | two of order $4$: $r, r^3$ |
| $D_5$ | $1$ | $5$: five reflections | four of order $5$: $r, r^2, r^3, r^4$ |
| $D_6$ | $1$ | $7$: $r^3$ and six reflections | two of order $3$: $r^2, r^4$; two of order $6$: $r, r^5$ |

In general $D_n$ has $n$ elements of order $2$ when $n$ is odd and $n + 1$ when $n$ is even, the extra one being the half turn $r^{n/2}$. The half turn is the only element of order $2$ inside $\langle r \rangle$, because a cyclic group of even order has exactly one element of order $2$ ([[grp.foundations.subgroups-of-cyclic]]). For the square, the five elements of order $2$ are the half turn, the two reflections in the diagonals ($s$ and $r^2 s$, which fix two corners each) and the two reflections in the lines joining midpoints of opposite sides ($rs$ and $r^3 s$, which fix no corner).

<!-- unit: kind=example id=grp.products.eg-generalised-dihedral-small check=attacked,script -->
**Example (small generalised dihedral groups).** Apply [[grp.products.generalised-dihedral]] to five abelian groups $A$.

- $A = C_2$: every element has square $e$, so $\operatorname{Dih}(C_2) = C_2 \times C_2$, a Klein four-group. This is $D_2$.
- $A = V_4$: again every square is $e$, so $\operatorname{Dih}(V_4) = V_4 \times C_2$, an abelian group of order $8$ in which every element other than $e$ has order $2$.
- $A = C_3$: $\operatorname{Dih}(C_3) \cong D_3 \cong S_3$, with trivial centre, since $A[2]$ is trivial.
- $A = C_4$: $\operatorname{Dih}(C_4) \cong D_4$, with centre $A[2]$ of order $2$.
- $A = C_4 \times C_2$: a group of order $16$. Its centre is $A[2]$, the four elements of $C_4 \times C_2$ of order at most $2$. It is not a new group: sending $\bigl((x, y), h\bigr)$ to $\bigl((x, h), y\bigr)$ is an isomorphism $\operatorname{Dih}(C_4 \times C_2) \to \operatorname{Dih}(C_4) \times C_2 \cong D_4 \times C_2$. The reason is that inversion does nothing to the factor $C_2$, so that factor is central and splits off.

The last item is an instance of a general rule: if $B$ has $b^2 = e$ for all $b$, then $\operatorname{Dih}(A \times B) \cong \operatorname{Dih}(A) \times B$, by the same map.

<!-- unit: kind=example id=grp.products.eg-affine-group-of-f5 check=attacked,script -->
**Example (the affine group of $\mathbb{F}_5$).** This is the group of Case 2 of the pair, of order $20$. By [[grp.products.affine-group-classes]] its classes are the identity, the $4$ other translations, and the three sets of $5$ maps with multiplier $2$, $3$ and $4$:

$$20 = 1 + 4 + 5 + 5 + 5 .$$

The centre is trivial, since only the identity is alone in its class. The elements with multiplier $4 = -1$ have order $2$ and those with multiplier $2$ or $3$ have order $4$, the orders of $4$, $2$ and $3$ in $\mathbb{F}_5^\times$. The derived subgroup is $T$, of order $5$ (Exercise 18 proves this for every $q > 2$). The maps with multiplier $\pm 1$ form the subgroup of Case 1, a copy of $D_5$ of index $2$. Since $\mathbb{F}_5^\times$ is the whole automorphism group of $(\mathbb{F}_5, +)$, this group is also the holomorph of $C_5$ ([[grp.products.holomorph-of-cyclic]]); its data sheet is [[grp.zoo.f20]].

The other small cases: $\operatorname{Aff}(\mathbb{F}_2)$ has order $2$; $\operatorname{Aff}(\mathbb{F}_3) \cong S_3$ and $\operatorname{Aff}(\mathbb{F}_4) \cong A_4$ (Exercise 10); $\operatorname{Aff}(\mathbb{F}_7)$ has order $42$ (Exercise 2).

<!-- unit: kind=example id=grp.products.eg-affine-maps-of-z4 check=attacked,script -->
**Example (the maps $x \mapsto ax + b$ of $\mathbb{Z}/n$).** Replace the field by the ring $\mathbb{Z}/n$ and let $a$ run through the units. The composition rule is unchanged, so the maps $x \mapsto ax + b$ form a group, isomorphic to the group of matrices $\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ over $\mathbb{Z}/n$ with $a$ a unit. The translations are again the kernel of the multiplier map and the maps fixing $0$ are a complement, so the group is $\mathbb{Z}/n \rtimes (\mathbb{Z}/n)^\times$ with the units acting by multiplication. Every automorphism of the cyclic group $\mathbb{Z}/n$ is multiplication by a unit ([[grp.homs.aut-of-cyclic]]), so this is the holomorph of $C_n$, the subject of the next lesson ([[grp.products.holomorph-of-cyclic]]).

For $n = 4$ the units are $1$ and $3 = -1$, and the eight maps $x \mapsto \pm x + b$ are the symmetries of a square acting on its corners: the group is $D_4$. For $n = 8$ the units are $1, 3, 5, 7$ and the group has $32$ elements.

What does not survive is part 1 of [[grp.products.affine-group-classes]]. In $\mathbb{Z}/4$ the map $x \mapsto 3x + 1$ has no fixed point and $x \mapsto 3x$ has two, $0$ and $2$. Geometrically these are the two kinds of reflection of a square: in a line through two midpoints of sides, and in a diagonal. In $\mathbb{Z}/8$ the map $x \mapsto 3x$ fixes $0$ and $4$, and $x \mapsto 3x + 1$ fixes nothing.

<!-- unit: kind=example id=grp.products.eg-isometries-of-the-line check=attacked -->
**Example (how the families meet).** For $n = 1$ the orthogonal group is $O(1) = \lbrace 1, -1 \rbrace$, so by [[grp.products.euclidean-group]] the isometries of the line are the maps $x \mapsto \pm x + b$ with $b \in \mathbb{R}$, and $E(1) \cong \mathbb{R} \rtimes \lbrace \pm 1 \rbrace$ with $-1$ acting on $\mathbb{R}$ by $b \mapsto -b$. That is the generalised dihedral group $\operatorname{Dih}(\mathbb{R})$ of the abelian group $(\mathbb{R}, +)$, and also the subgroup of $\operatorname{Aff}(\mathbb{R})$ of maps with multiplier $\pm 1$.

The isometries of the line that carry the subset $\mathbb{Z}$ to itself are the maps $x \mapsto \pm x + b$ with $b \in \mathbb{Z}$: such a map sends $0$ to $b$, so $b \in \mathbb{Z}$ is necessary, and it is sufficient. Restricted to $\mathbb{Z}$ they are the group $D_\infty$. In the same way $D_n$ is the group of isometries of the plane that carry a regular $n$-gon to itself, a subgroup of $E(2)$; all its elements fix the centre of the polygon, so if the centre is taken as origin it is a subgroup of the complement $O(2)$. So $D_\infty$ sits in $E(1)$ across the two factors, with its translations in $T$, while $D_n$ sits inside one factor of $E(2)$.

<!-- unit: kind=false-statement id=grp.products.false-dihedral-is-direct check=attacked,script -->
**False statement.** *For every $n \ge 1$, $D_n$ is isomorphic to $C_n \times C_2$.*

*Why it is tempting.* $D_n$ has a cyclic normal subgroup $\langle r \rangle$ of order $n$ and a subgroup $\langle s \rangle$ of order $2$; they meet only in $e$ and their orders multiply to $|D_n|$. That is almost the description of an internal direct product ([[grp.products.internal-direct-product]]).

*Witness.* $D_3$. In it $s r = r^{-1} s$ and $r^{-1} \ne r$, so $s r \ne r s$: the group is not abelian, while $C_3 \times C_2$ is. The same computation works for every $n \ge 3$, since $r^{-1} = r$ only when $r^2 = e$. The statement does hold for $n = 1$ and $n = 2$, where inversion on $C_n$ is the identity.

*The step that fails.* The recognition of a direct product needs both subgroups to be normal. Here $\langle s \rangle$ is not: $r s r^{-1} = r^2 s$, which is neither $e$ nor $s$ when $n \ge 3$. Only the hypotheses for a semidirect product hold.

<!-- unit: kind=false-statement id=grp.products.false-d2n-is-dn-times-c2 check=attacked -->
**False statement.** *For every $n \ge 1$, $D_{2n}$ is isomorphic to $D_n \times C_2$.*

*Why it is tempting.* It is true for the hexagon: $D_6 \cong D_3 \times C_2$. The symmetries of a regular hexagon that carry each of the two inscribed triangles to itself form a copy of $D_3$, and the half turn commutes with everything. In general $\langle r^2, s \rangle$ is a copy of $D_n$ inside $D_{2n}$ and $r^n$ is a central element of order $2$.

*Witness.* $n = 2$: $D_4$ is not abelian, and $D_2 \times C_2$ is a product of three groups of order $2$, which is abelian.

*The step that fails.* For a direct product the subgroups $\langle r^2, s \rangle$ and $\langle r^n \rangle$ must meet only in $e$. When $n$ is even, $r^n = (r^2)^{n/2}$ lies in $\langle r^2, s \rangle$. When $n$ is odd the argument is sound, and the statement is true (Exercise 6(b)). It is false for every even $n$: the centre of $D_{2n}$ has order $2$ (Exercise 4), while the centre of $D_n \times C_2$ is $Z(D_n) \times C_2$ ([[grp.products.centre-of-product]]), of order $4$ for even $n \ge 4$ and of order $8$ for $n = 2$. Exercise 13 looks at the failing step once more.

<!-- unit: kind=false-statement id=grp.products.false-sn-is-an-times-c2 check=attacked,script -->
**False statement.** *For every $n \ge 2$, $S_n$ is isomorphic to $A_n \times C_2$.*

*Why it is tempting.* $A_n$ is normal of index $2$, a transposition generates a complement of order $2$, and the orders multiply. For $n = 2$ the statement is true.

*Witness.* $S_3$: its centre is trivial, while $A_3 \times C_2$ is abelian (it is cyclic of order $6$). By part 2 of [[grp.products.sn-as-semidirect]] the statement fails for every $n \ge 3$.

*The step that fails.* The complement $\langle (1\,2) \rangle$ is not normal: $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$. Equivalently, the transposition does not commute with $A_n$: $(1\,2)(1\,2\,3)(1\,2)^{-1} = (1\,3\,2)$.

<!-- unit: kind=false-statement id=grp.products.false-generalised-dihedral-nonabelian check=attacked,script -->
**False statement.** *If $A$ is an abelian group with more than one element, then $\operatorname{Dih}(A)$ is not abelian.*

*Why it is tempting.* The element $s$ was put in to conjugate each $a$ to $a^{-1}$, so it seems not to commute with $a$.

*Witness.* $A = C_2$: $\operatorname{Dih}(C_2)$ is the Klein four-group. Likewise $\operatorname{Dih}(V_4)$ is abelian of order $8$.

*The step that fails.* "$s a s^{-1} = a^{-1}$, which is different from $a$" fails when $a^{-1} = a$. Inversion is the identity automorphism exactly when every element of $A$ has square $e$, and then the action is trivial (part 2 of [[grp.products.generalised-dihedral]]).

<!-- unit: kind=false-statement id=grp.products.false-inverting-element-gives-dihedral check=attacked,script -->
**False statement.** *Let $n \ge 3$ and let $G$ be a group of order $2n$ with an element $a$ of order $n$ and an element $b \notin \langle a \rangle$ such that $b a b^{-1} = a^{-1}$. Then $G \cong D_n$.*

*Why it is tempting.* These look like the relations of $D_n$ with $a$ for $r$ and $b$ for $s$, and Proof B of [[grp.products.dihedral-as-semidirect]] seems to apply: send $(i, j)$ to $a^i b^j$.

*Witness.* The quaternion group $Q_8$ ([[grp.zoo.q8]]) with $n = 4$, $a = i$, $b = j$: $i$ has order $4$, $j \notin \langle i \rangle$, and $j i j^{-1} = -i = i^{-1}$. But $Q_8$ has one element of order $2$, and $D_4$ has five.

*The step that fails.* In Proof B the map $\beta(j) = s^j$ from $\mathbb{Z}/2$ is well defined because $s^2 = e$. Here $b^2 = j^2 = -1 \ne 1$, so $b$ has order $4$ and there is no homomorphism $\mathbb{Z}/2 \to G$ sending the generator to $b$. From $b \notin \langle a \rangle$ and the index $2$ one gets only $b^2 \in \langle a \rangle$. If $b$ is assumed to have order $2$, the statement is true ([[grp.classification.dihedral-from-inverting-involution]]).

<!-- unit: kind=false-statement id=grp.products.false-affine-fixed-point-over-rings check=attacked,script -->
**False statement.** *Let $n \ge 2$. Every map $x \mapsto ax + b$ of $\mathbb{Z}/n$ with $a$ a unit and $a \ne 1$ has exactly one fixed point.*

*Why it is tempting.* It is part 1 of [[grp.products.affine-group-classes]] with $\mathbb{Z}/n$ in place of the field, and it is true when $n$ is prime.

*Witness.* $n = 4$: the map $x \mapsto 3x + 1$ has no fixed point, and $x \mapsto 3x$ has two, $0$ and $2$.

*The step that fails.* "Divide $(1 - a)x = b$ by $1 - a$". In $\mathbb{Z}/4$, $1 - 3 = 2$ is not zero but has no inverse. The equation $2x = b$ has no solution for $b = 1$ and two solutions for $b = 0$.

<!-- unit: kind=false-statement id=grp.products.false-isometry-with-nontrivial-linear-part-has-fixed-point check=attacked -->
**False statement.** *An isometry of $\mathbb{R}^n$ whose linear part is not the identity has a fixed point.*

*Why it is tempting.* It is true on the line: $x \mapsto -x + b$ fixes $b/2$. It is true for every rotation of the plane (Exercise 16). And it is the analogue of part 1 of [[grp.products.affine-group-classes]].

*Witness.* The glide reflection $g(x, y) = (x + 1, -y)$ of the plane. Its linear part is the reflection $\operatorname{diag}(1, -1)$, which is not the identity. A fixed point would have $x + 1 = x$, which is impossible.

*The step that fails.* A fixed point of $x \mapsto Ax + b$ is a solution of $(I - A)x = b$. On the line, and in a field, "$A \ne 1$" makes $1 - A$ invertible. For matrices, $A \ne I$ does not make $I - A$ invertible: here $I - A = \operatorname{diag}(0, 2)$, whose image is the second coordinate axis, and $b = (1, 0)$ is not in it. The true statement is: if $1$ is not an eigenvalue of $A$, then $x \mapsto Ax + b$ has exactly one fixed point. The glide reflection is worked out in [[grp.linear.eg-glide-reflection]].

## Exercises

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $D_8$, with $r$ and $s$ as in the conventions, write each of the following as $r^i s^j$ with $0 \le i < 8$ and $j \in \lbrace 0, 1 \rbrace$.

(a) $(r^3 s)(r^5 s)$ (b) $(r^5 s)(r^3 s)$ (c) $(r^3 s)^{-1}$ (d) $(r s)\, r^2$ (e) $s\, r^3 s^{-1}$ (f) $(r^2 s)\, r^3\, (r^2 s)^{-1}$ (g) $r^2\, (r s)\, r^{-2}$

(h) Find the orders of $r^6$, $r^3 s$ and $r^3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $r^6$. (b) $r^2$. (c) $r^3 s$. (d) $r^7 s$. (e) $r^5$. (f) $r^5$. (g) $r^5 s$. (h) $4$, $2$ and $8$.

All of these come from the product rule $(r^i s^j)(r^k s^l) = r^{i + (-1)^j k} s^{j + l}$ of [[grp.products.dihedral-as-semidirect]], with exponents of $r$ read modulo $8$.

(a) $r^{3 - 5} s^2 = r^{-2} = r^6$. (b) $r^{5 - 3} s^2 = r^2$. The two answers differ: the group is not abelian.

(c) $(r^3 s)(r^3 s) = r^{3-3} s^2 = e$, so $r^3 s$ is its own inverse.

(d) $r^{1 - 2} s = r^{-1} s = r^7 s$.

(e) $s r^3 s^{-1} = r^{-3} = r^5$.

(f) $r^2$ commutes with $r^3$, so conjugating by $r^2 s$ has the same effect on $r^3$ as conjugating by $s$: the result is $r^{-3} = r^5$.

(g) $r^2 (r s) = r^3 s$ and $(r^3 s) r^{-2} = r^{3 + 2} s = r^5 s$.

(h) $r^6$ has order $8/\gcd(6, 8) = 4$; $r^3 s$ has order $2$ by (c); $r^3$ has order $8/\gcd(3, 8) = 8$.

Parts (f) and (g) are instances of two formulas that hold in every $D_n$: $g\, r^i g^{-1} = r^{-i}$ for every $g$ outside $\langle r \rangle$, and

$$r^k\, (r^i s)\, r^{-k} = r^{i + 2k} s, \qquad (r^k s)(r^i s)(r^k s)^{-1} = r^{2k - i} s .$$

**Techniques.** None from the registry. Each item is evaluated by the product rule of the theorem.

**Where else.** The same rule in the notation $\sigma^a \rho^k$ is part 3 of [[grp.zoo.dn-normal-form]]. The general rule for moving one generator past another is [[grp.products.commutation-rule-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $\operatorname{Aff}(\mathbb{F}_7)$:

(a) Compute $f_{3,2} \circ f_{5,1}$, $f_{5,1} \circ f_{3,2}$ and $f_{3,2}^{-1}$.
(b) For each of $f_{3,2}$, $f_{6,4}$, $f_{2,5}$ and $f_{1,3}$, find its fixed points and its order.
(c) Give the sizes of the conjugacy classes, and the number of elements of each order.

<details>
<summary>Solution</summary>

**Answer.** (a) $f_{1,5}$, $f_{1,4}$, $f_{5,4}$. (b) $f_{3,2}$: fixed point $6$, order $6$. $f_{6,4}$: fixed point $2$, order $2$. $f_{2,5}$: fixed point $2$, order $3$. $f_{1,3}$: no fixed point, order $7$. (c) Class sizes $1, 6, 7, 7, 7, 7, 7$. Orders: one element of order $1$, six of order $7$, seven of order $2$, fourteen of order $3$, fourteen of order $6$.

(a) By the composition rule $f_{a,b} \circ f_{c,d} = f_{ac, ad + b}$: $f_{3,2} \circ f_{5,1} = f_{15,\, 3 + 2} = f_{1,5}$ and $f_{5,1} \circ f_{3,2} = f_{15,\, 10 + 1} = f_{1,4}$. The inverse of $3$ modulo $7$ is $5$, so $f_{3,2}^{-1} = f_{5,\, -5 \cdot 2} = f_{5, -10} = f_{5,4}$. Check: $f_{3,2}(f_{5,4}(x)) = 15x + 12 + 2 = x$.

(b) By [[grp.products.affine-group-classes]], for $a \ne 1$ the fixed point is $b/(1 - a)$ and the order is the order of $a$ in $\mathbb{F}_7^\times$.

- $f_{3,2}$: $2/(1 - 3) = 2/(-2) = -1 = 6$. The powers of $3$ are $3, 2, 6, 4, 5, 1$, so the order is $6$.
- $f_{6,4}$: $4/(1 - 6) = 4/2 = 2$. $6 = -1$ has order $2$.
- $f_{2,5}$: $5/(1 - 2) = -5 = 2$. The powers of $2$ are $2, 4, 1$: order $3$.
- $f_{1,3}$ is a translation other than the identity: no fixed point, and order $7$, the characteristic.

(c) The classes are the identity, the $6$ other translations, and for each $a \in \lbrace 2, 3, 4, 5, 6 \rbrace$ the $7$ maps with multiplier $a$: $1 + 6 + 5 \cdot 7 = 42$. The orders of $2, 3, 4, 5, 6$ in $\mathbb{F}_7^\times$ are $3, 6, 3, 6, 2$. So there are $7$ elements of order $2$ (multiplier $6$), $14$ of order $3$ (multipliers $2$ and $4$), $14$ of order $6$ (multipliers $3$ and $5$), $6$ of order $7$ and the identity.

**Techniques.** None from the registry. The composition rule and the theorem on classes are applied directly.

**Where else.** The subgroup of the $21$ maps with multiplier $1$, $2$ or $4$ is the non-abelian group of order $21$ of [[grp.products.eg-order-21]] and [[grp.zoo.c7-c3]]. The whole group is the holomorph of $C_7$ ([[grp.products.holomorph-of-cyclic]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.03 form=compute marking=rule level=1 check=attacked -->
**Exercise 3.** For each figure, find the order of its group of symmetries and name the group, up to isomorphism, in terms of the groups of this lesson. A symmetry of a subset of the plane is an isometry of the plane that carries the subset onto itself.

(a) The four corners $(\pm p, \pm q)$ of a rectangle, with $p > q > 0$.
(b) The four corners $(\pm p, 0)$, $(0, \pm q)$ of a rhombus, with $p > q > 0$.
(c) The six corners of a regular hexagon, coloured alternately black and white; only symmetries that keep the colour of each corner are counted.
(d) The set of points $(k, 0)$ of the plane with $k$ an integer.

<details>
<summary>Solution</summary>

**Answer.** (a) Order $4$, a Klein four-group, $D_2$. (b) Order $4$, a Klein four-group, $D_2$. (c) Order $6$, $D_3$. (d) Infinite, $D_\infty \times C_2$.

By [[grp.products.euclidean-group]] an isometry of the plane is $x \mapsto Ax + b$ with $A \in O(2)$. Such a map carries the average of finitely many points to the average of their images, because it is a linear map followed by a translation.

(a) A symmetry permutes the four corners, so it fixes their average, the origin; so it is $x \mapsto Ax$. The corner $c_1 = (p, q)$ is at distance $2q$ from $c_2 = (p, -q)$, at distance $2p$ from $(-p, q)$ and at distance $2\sqrt{p^2 + q^2}$ from $(-p, -q)$, and these three distances are different. The same holds from every corner: each corner has exactly one corner at distance $2q$ from it. So once the image $c$ of $c_1$ is chosen ($4$ ways), the image of $c_2$ is forced: it is the corner at distance $2q$ from $c$. A linear map is determined by its values on the two independent vectors $c_1, c_2$, so there are at most $4$ symmetries. The four maps $(x, y) \mapsto (\pm x, \pm y)$ are symmetries. So the group has order $4$; each of its elements has square the identity, so it is a Klein four-group, which is $D_2$.

(b) Again a symmetry is $x \mapsto Ax$. The distance $2p$ between $(p, 0)$ and $(-p, 0)$ is larger than the other distances between corners, which are $2q$ and $\sqrt{p^2 + q^2}$. So a symmetry carries the pair $(\pm p, 0)$ to itself, and hence the pair $(0, \pm q)$ to itself. It is determined by the images of $(p, 0)$ and $(0, q)$: at most $2 \cdot 2 = 4$ symmetries. The same four maps $(x, y) \mapsto (\pm x, \pm y)$ are symmetries, and the group is the same Klein four-group.

(c) The symmetries of the hexagon are the elements $r^i s^j$ of $D_6$, acting on labels in $\mathbb{Z}/6$ by $x \mapsto (-1)^j x + i$; say the even labels are black. This map keeps the parity of every label exactly when $i$ is even. So the colour-preserving symmetries are the six elements $r^{2k} s^j$, which form the subgroup $H = \langle r^2, s \rangle$. In it $r^2$ has order $3$, $s$ has order $2$ and $s r^2 s^{-1} = r^{-2}$; so $(i, j) \mapsto r^{2i} s^j$ is a homomorphism $C_3 \rtimes_{-1} C_2 \to H$ ([[grp.products.semidirect-universal-property]]), and it is a bijection because the six elements $r^{2i} s^j$ are different. Hence $H \cong C_3 \rtimes_{-1} C_2 \cong D_3$. Geometrically, $H$ is the symmetry group of the triangle of black corners.

(d) Let $f : x \mapsto Ax + b$ be a symmetry. Then $b = f(0, 0)$ is a point $(m, 0)$ of the set. The points $(0,0)$, $(1, 0)$, $(-1, 0)$ go to three points of the set with $f(0,0)$ at distance $1$ from each of the other two; so $f(1, 0) = (m \pm 1, 0)$ and $A(1, 0) = \pm(1, 0)$. Since $A$ is orthogonal, $A(0, 1)$ is a unit vector perpendicular to $A(1, 0)$, so $A(0, 1) = \pm(0, 1)$. Hence

$$f(x, y) = (\varepsilon x + m,\ \eta y), \qquad \varepsilon, \eta \in \lbrace 1, -1 \rbrace,\ m \in \mathbb{Z},$$

and every such map is a symmetry. The first coordinate gives an element $x \mapsto \varepsilon x + m$ of $D_\infty$, the second an element $\eta$ of a group of order $2$, and composition works in each coordinate separately. So the group is $D_\infty \times C_2$; the factor $C_2$ is generated by the reflection in the line that carries the points.

**Techniques.** None from the registry. Each group is found by bounding the number of symmetries from the distances and then exhibiting that many.

**Where else.** The same count for the regular polygon is [[grp.zoo.dn-order]]. The figures with symmetry groups $D_1$ and $D_2$ are in [[grp.zoo.dn]]. The group in (d) is the symmetry group of a frieze pattern. The finite groups of isometries of the plane that fix a point are listed in [[grp.linear.finite-subgroups-of-o2]]: cyclic and dihedral, as in (a) to (c).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.04 form=compute marking=rule level=2 check=attacked -->
**Exercise 4.** Let $n \ge 3$. Find the centre of $D_n$ and all its conjugacy classes, with their sizes. The answer depends on whether $n$ is odd or even. Then write the class equation of $D_5$ and of $D_6$.

<details>
<summary>Solution</summary>

**Answer.** If $n$ is odd: $Z(D_n) = \lbrace e \rbrace$; the classes are $\lbrace e \rbrace$, the $(n-1)/2$ pairs $\lbrace r^i, r^{-i} \rbrace$, and the set of all $n$ elements $r^i s$; there are $(n + 3)/2$ classes. If $n$ is even: $Z(D_n) = \lbrace e, r^{n/2} \rbrace$; the classes are $\lbrace e \rbrace$, $\lbrace r^{n/2} \rbrace$, the $(n-2)/2$ pairs $\lbrace r^i, r^{-i} \rbrace$ with $r^i \ne r^{-i}$, the $n/2$ elements $r^i s$ with $i$ even, and the $n/2$ elements $r^i s$ with $i$ odd; there are $n/2 + 3$ classes. $D_5$: $10 = 1 + 2 + 2 + 5$. $D_6$: $12 = 1 + 1 + 2 + 2 + 3 + 3$.

Use $D_n \cong \operatorname{Dih}(A)$ with $A = \langle r \rangle$ ([[grp.products.dihedral-as-semidirect]]) and the theorem [[grp.products.generalised-dihedral]].

*Centre.* Since $n \ge 3$, $r^2 \ne e$, so by part 3 the centre is $A[2]$, the set of $r^i$ with $r^{2i} = e$, that is, with $n$ dividing $2i$. For $n$ odd this forces $n \mid i$: the centre is trivial. For $n$ even it says $(n/2) \mid i$: the centre is $\lbrace e, r^{n/2} \rbrace$.

*Classes inside $\langle r \rangle$.* Conjugation by a power of $r$ fixes $r^i$, and conjugation by any element outside $\langle r \rangle$ sends $r^i$ to $r^{-i}$ (part 1). So the class of $r^i$ is $\lbrace r^i, r^{-i} \rbrace$, which has one element when $r^i$ is central and two otherwise. For $n$ odd the $n - 1$ rotations other than $e$ form $(n-1)/2$ pairs. For $n$ even the $n - 2$ rotations other than $e$ and $r^{n/2}$ form $(n-2)/2$ pairs.

*Classes outside $\langle r \rangle$.* By part 4 the class of $r^i s$ is the set of $r^{i} c\, s$ with $c \in A^2 = \langle r^2 \rangle$, and there are $[A : A^2]$ classes. If $n$ is odd, $r^2$ generates $\langle r \rangle$, so there is one class, of all $n$ reflections. If $n$ is even, $\langle r^2 \rangle$ has index $2$, and there are two classes of $n/2$ elements, sorted by the parity of $i$.

*Counting.* $n$ odd: $1 + (n-1)/2 + 1 = (n+3)/2$. $n$ even: $2 + (n-2)/2 + 2 = n/2 + 3$.

For a regular polygon with an even number of sides the two classes of reflections are the reflections in lines through two corners and the reflections in lines through two midpoints of sides; with an odd number of sides every axis passes through one corner and one midpoint.

**Techniques.** None from the registry. The centre and the classes are read off from the theorem on generalised dihedral groups.

**Where else.** [[grp.zoo.dn-centre]] and [[grp.zoo.dn-conjugacy-classes]] reach the same lists from the normal form. The two classes of complements of $\langle r \rangle$ for even $n$ are an instance of [[grp.products.false-complements-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.05 form=explore marking=judged level=3 check=attacked -->
**Exercise 5.** (a) List all the subgroups of $D_4$, of $D_5$ and of $D_6$, and say which are normal.
(b) Guess a formula for the number of subgroups of $D_n$ in terms of the divisors of $n$, and one for the number of normal subgroups.
(c) Prove your formulas for all $n \ge 3$.

<details>
<summary>Solution</summary>

One line of development.

(a) *$D_4$*, ten subgroups: $\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$; the four subgroups $\langle r^i s \rangle$ of order $2$, $i = 0, 1, 2, 3$; the two subgroups $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ of order $4$; and $D_4$. Normal: $\lbrace e \rbrace$, $\langle r^2 \rangle$, $\langle r \rangle$, $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$, $D_4$: six.

*$D_5$*, eight subgroups: $\lbrace e \rbrace$, $\langle r \rangle$, the five $\langle r^i s \rangle$, and $D_5$. Normal: $\lbrace e \rbrace$, $\langle r \rangle$, $D_5$: three.

*$D_6$*, sixteen subgroups: $\lbrace e \rbrace$, $\langle r^3 \rangle$, $\langle r^2 \rangle$, $\langle r \rangle$; the six $\langle r^i s \rangle$; the three subgroups $\langle r^3, r^i s \rangle$, $i = 0, 1, 2$, of order $4$; the two subgroups $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$ of order $6$; and $D_6$. Normal: the four subgroups of $\langle r \rangle$, the two of order $6$, and $D_6$: seven.

(b) The counts $10, 8, 16$ are $3 + 7$, $2 + 6$, $4 + 12$: the number of divisors of $n$ plus the sum of the divisors of $n$. *Conjecture:* $D_n$ has $\tau(n) + \sigma(n)$ subgroups, where $\tau(n)$ is the number of positive divisors of $n$ and $\sigma(n)$ is their sum; and it has $\tau(n) + 1$ normal subgroups when $n$ is odd and $\tau(n) + 3$ when $n$ is even.

(c) Let $H \le D_n$. The intersection $H \cap \langle r \rangle$ is a subgroup of the cyclic group $\langle r \rangle$ of order $n$, so it is $\langle r^d \rangle$ for exactly one positive divisor $d$ of $n$ ([[grp.foundations.subgroups-of-cyclic]]).

*Subgroups inside $\langle r \rangle$.* These are the $\langle r^d \rangle$, one for each divisor $d$: there are $\tau(n)$.

*Subgroups not inside $\langle r \rangle$.* Suppose $H$ contains some $r^i s$. If $r^j s$ is another element of $H$ outside $\langle r \rangle$, then $(r^j s)(r^i s) = r^{j - i}$ lies in $H \cap \langle r \rangle = \langle r^d \rangle$, so $j \equiv i \pmod d$. Hence

$$H = \langle r^d \rangle \cup \langle r^d \rangle\, r^i s = \lbrace r^{kd} \rbrace \cup \lbrace r^{i + kd} s \rbrace ,$$

and $H$ determines $d$ and the residue of $i$ modulo $d$. Conversely, for each divisor $d$ and each $i$ with $0 \le i < d$ this set is closed under the product rule: $r^{kd} \cdot r^{i + ld} s = r^{i + (k + l)d} s$, $\ r^{i + kd} s \cdot r^{ld} = r^{i + (k - l)d} s$, and $r^{i + kd} s \cdot r^{i + ld} s = r^{(k - l)d}$. A non-empty finite subset closed under products is a subgroup. So the subgroups not inside $\langle r \rangle$ correspond to the pairs $(d, i)$ with $d \mid n$ and $0 \le i < d$: there are $\sum_{d \mid n} d = \sigma(n)$. The subgroup for $(d, i)$ is $\langle r^d, r^i s \rangle$, of order $2n/d$; it is a dihedral group $D_{n/d}$ (with the conventions for $D_1$, $D_2$), as in Exercise 3(c).

Total: $\tau(n) + \sigma(n)$.

*Normal subgroups.* Each $\langle r^d \rangle$ is normal: conjugation by $r$ fixes $r^d$ and conjugation by $s$ sends it to $r^{-d}$, and $r$, $s$ generate $D_n$. Let $H = \langle r^d, r^i s \rangle$. Since $r\,(r^i s)\,r^{-1} = r^{i+2} s$ (Exercise 1), normality requires $r^{i+2}s \in H$, that is, $d \mid 2$. If $d = 1$ then $H = D_n$. If $d = 2$, which needs $n$ even, $H$ is one of the two subgroups $\langle r^2, s \rangle$, $\langle r^2, rs \rangle$ of index $2$, and a subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]). So there are $\tau(n) + 1$ normal subgroups for $n$ odd and $\tau(n) + 3$ for $n$ even. This agrees with (a): $3 + 3 = 6$, $2 + 1 = 3$, $4 + 3 = 7$.

*What else a reader might find.* For $n$ a prime $p$ the count is $2 + (p + 1) = p + 3$. The subgroups $\langle r^d, r^i s \rangle$ with fixed $d$ form one conjugacy class when $d$ is odd and two when $d$ is even, by the formula $r^k (r^i s) r^{-k} = r^{i + 2k} s$. And $D_n$ has a subgroup of every order dividing $2n$.

**Techniques.** [[tech.tabulate-and-guess]] for (a) and (b). For (c), none from the registry: a subgroup is described by its intersection with $\langle r \rangle$ and one element outside it.

**Where else.** [[grp.zoo.dn-subgroups]] and [[grp.zoo.dn-subgroup-count]] give the same classification on the data sheet of $D_n$. Describing the subgroups of $N \rtimes H$ that contain $N$ is [[grp.products.semidirect-intermediate-subgroups]]; the subgroups here need not contain $N$. Each is still a subgroup of $N$ extended by a subgroup of order at most $2$, but that second subgroup need not lie in the chosen complement $\langle s \rangle$: $\langle rs \rangle$ meets both $\langle r \rangle$ and $\langle s \rangle$ only in $e$. That a subgroup $K$ of $N \rtimes H$ need not be $(K \cap N) \rtimes (K \cap H)$ is [[grp.products.false-subgroups-of-semidirect-split]], whose witness is this one for $n = 3$.

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** True or false? Give a proof or a witness for each.

(a) $D_{15} \cong D_5 \times C_3$.
(b) For every odd $m \ge 1$, $D_{2m} \cong D_m \times C_2$.
(c) For every prime power $q$, the group $\operatorname{Aff}(\mathbb{F}_q)$ is not abelian.
(d) For every $n \ge 3$, any two elements of $D_n$ that lie outside $\langle r \rangle$ are conjugate in $D_n$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) False.

(a) The centre of $D_{15}$ is trivial, because $15$ is odd (Exercise 4). The centre of $D_5 \times C_3$ is $Z(D_5) \times C_3$ ([[grp.products.centre-of-product]]), of order $3$. Isomorphic groups have centres of the same order.

(b) For $m = 1$: $D_2$ is a Klein four-group and $D_1 \times C_2 = C_2 \times C_2$ is one too. Let $m \ge 3$ be odd and work in $D_{2m}$. Put $N = \lbrace r^{2k} \rbrace \cup \lbrace r^{2k} s \rbrace$, the subgroup $\langle r^2, s \rangle$ of order $2m$ (Exercise 5, with $d = 2$, $i = 0$), and $Z = \langle r^m \rangle$, of order $2$.

- $N$ has index $2$, so it is normal.
- $r^m$ commutes with $r$, and $s r^m s^{-1} = r^{-m} = r^m$ because $r^{2m} = e$. So $r^m$ commutes with the generators $r, s$ and is central; hence $Z$ is normal.
- $N \cap Z = \lbrace e \rbrace$: the elements of $N$ in $\langle r \rangle$ are the $r^i$ with $i$ even (the parity of $i$ is well defined because the order $2m$ of $r$ is even), and $m$ is odd, so $r^m \notin N$.
- $|N| \cdot |Z| = 4m = |D_{2m}|$, so $NZ = D_{2m}$ ([[grp.products.semidirect-finite-criterion]]).

Two normal subgroups meeting only in $e$ whose product is the whole group make it their internal direct product ([[grp.products.internal-direct-product]]): $D_{2m} \cong N \times Z$. Finally $N \cong D_m$: the element $r^2$ has order $m$, $s$ has order $2$ and $s r^2 s^{-1} = r^{-2}$, so $(i, j) \mapsto r^{2i} s^j$ is a homomorphism $C_m \rtimes_{-1} C_2 \to N$ ([[grp.products.semidirect-universal-property]]), and it is a bijection because the $2m$ elements $r^{2i} s^j$, $0 \le i < m$, are different. And $Z \cong C_2$.

(c) $\operatorname{Aff}(\mathbb{F}_2)$ has $2 \cdot 1 = 2$ elements, so it is abelian. For every $q \ge 3$ the group is not abelian: choose $a \ne 0, 1$; then $f_{a,0} \circ t_1 = f_{a,a}$ and $t_1 \circ f_{a,0} = f_{a,1}$.

(d) In $D_4$ the elements $s$ and $rs$ are not conjugate: by Exercise 4 the elements $r^i s$ with $i$ even and those with $i$ odd form two classes. The statement is true exactly when $n$ is odd.

**Techniques.** [[tech.distinguish-by-an-invariant]] in (a); [[tech.recognise-a-product-from-inside]] in (b).

**Where else.** (b) and its failure for even $m$ are [[grp.products.false-d2n-is-dn-times-c2]]; the full list of ways to write $D_n$ as a direct product is [[grp.products.dihedral-direct-decomposition]]. The group $D_6 \cong S_3 \times C_2$ is [[grp.zoo.s3-times-c2]]. The centre as an invariant separates groups of order $12$ in [[grp.classification.order-12-five-distinct]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** (a) Let $G$ be a group and $A$ an abelian subgroup of index $2$ such that every element of $G$ outside $A$ has order $2$. Prove that $G \cong \operatorname{Dih}(A)$.

(b) Show that the conclusion can fail if only one element of $G$ outside $A$ is assumed to have order $2$.

<details>
<summary>Solution</summary>

(a) A subgroup of index $2$ is normal ([[grp.cosets.index-two-normal]]), so $A \trianglelefteq G$. Choose $t \in G$ outside $A$. By hypothesis $t^2 = e$, so $\langle t \rangle = \lbrace e, t \rbrace$ and $A \cap \langle t \rangle = \lbrace e \rbrace$. The two cosets of $A$ are $A$ and $At$, so $G = A \cup At = A\langle t \rangle$. Hence $G = A \rtimes \langle t \rangle$ ([[grp.products.semidirect-decomposition]]).

Now find the action. Let $a \in A$. The element $ta$ is outside $A$, since otherwise $t = (ta)a^{-1}$ would be in $A$. So $(ta)^2 = e$, that is, $t a t a = e$, which gives $t a t = a^{-1}$. Since $t = t^{-1}$, this says $t a t^{-1} = a^{-1}$: conjugation by $t$ is inversion on $A$.

By the recognition theorem ([[grp.products.internal-semidirect-product]]), $G \cong A \rtimes_\varphi \langle t \rangle$ with $\varphi_t = \iota$. Relabelling $\langle t \rangle$ as $C_2 = \lbrace e, s \rbrace$ ([[grp.products.semidirect-relabel-factors]]) gives $G \cong A \rtimes_\iota C_2 = \operatorname{Dih}(A)$. Nothing was assumed about the size of $G$.

(b) Let $G = C_4 \times C_2$, written additively, and $A = C_4 \times \lbrace 0 \rbrace$, an abelian subgroup of index $2$. The element $(0, 1)$ lies outside $A$ and has order $2$. But $G$ is abelian, and $\operatorname{Dih}(A) \cong \operatorname{Dih}(C_4) \cong D_4$ is not. Here the element $(1, 1)$ is outside $A$ and has order $4$.

**Techniques.** [[tech.recognise-a-product-from-inside]].

**Where else.** With part 1 of [[grp.products.generalised-dihedral]] this is a characterisation: the groups $\operatorname{Dih}(A)$ are exactly the groups with an abelian subgroup of index $2$ outside which every element has order $2$. For $A$ cyclic and finite it is close to [[grp.classification.dihedral-from-inverting-involution]]. The trick of squaring $ta$ to learn how $t$ acts on $a$ also proves that a group in which every element has square $e$ is abelian ([[grp.foundations.exponent-two-abelian]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $G = \operatorname{Dih}(C_3 \times C_3)$.

(a) Find $|G|$, the number of elements of each order, the centre, and the sizes of the conjugacy classes.
(b) Find the same data for $D_9$.
(c) Are $G$ and $D_9$ isomorphic?

<details>
<summary>Solution</summary>

**Answer.** (a) $|G| = 18$; one element of order $1$, eight of order $3$, nine of order $2$; trivial centre; class sizes $1, 2, 2, 2, 2, 9$. (b) $|D_9| = 18$; one element of order $1$, two of order $3$, six of order $9$, nine of order $2$; trivial centre; class sizes $1, 2, 2, 2, 2, 9$. (c) No.

(a) Put $A = C_3 \times C_3$, so $|G| = 2 \cdot 9 = 18$. The eight elements of $A$ other than $e$ have order $3$. The nine elements outside $A$ have order $2$ (part 1 of [[grp.products.generalised-dihedral]]). No element of $A$ other than $e$ has square $e$, so $A[2]$ is trivial and the centre is trivial (part 3). Squaring is a bijection of $A$, with inverse itself, since $a^4 = a$; so $A^2 = A$, and by part 4 the nine elements outside $A$ form one class. Inside $A$, conjugation by elements of $A$ does nothing and conjugation by elements outside $A$ inverts, so the class of $a \ne e$ is $\lbrace a, a^{-1} \rbrace$, of size $2$ because $a \ne a^{-1}$. That gives $1 + 2 + 2 + 2 + 2 + 9 = 18$.

(b) In $D_9$ the rotations $r^i$ have order $9/\gcd(i, 9)$: order $3$ for $i = 3, 6$ and order $9$ for $i = 1, 2, 4, 5, 7, 8$. The nine elements $r^i s$ have order $2$. By Exercise 4, with $n = 9$ odd, the centre is trivial and the classes are $\lbrace e \rbrace$, four pairs $\lbrace r^i, r^{-i} \rbrace$ and the nine reflections.

(c) $D_9$ has elements of order $9$ and $G$ has none, so they are not isomorphic. The two groups have the same order, the same class sizes, trivial centres and the same number of elements of order $2$.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Both groups are on the list of groups of order $18$ ([[grp.classification.order-18]]), and $\operatorname{Dih}(C_p \times C_p)$ for a prime $p$ is [[grp.classification.dih-cp-cp]]. Counting elements of each order as the first invariant to try is [[grp.classification.order-statistics]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.09 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 9.** Produce each of the following, or show that none exists.

(a) For each odd prime $p$: a non-abelian group $H$ of order $2p$ and a non-abelian group $G$ of order $p(p-1)$ with $H \le G$.
(b) A non-abelian group of order $21$.
(c) Two non-abelian groups of order $18$, not isomorphic to each other, each with exactly nine elements of order $2$.
(d) A field $F$ with more than two elements for which $\operatorname{Aff}(F)$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) $G = \operatorname{Aff}(\mathbb{F}_p)$ and $H$ its subgroup of maps $x \mapsto \pm x + b$, a copy of $D_p$. (b) The maps $x \mapsto ax + b$ of $\mathbb{F}_7$ with $a \in \lbrace 1, 2, 4 \rbrace$. (c) $D_9$ and $\operatorname{Dih}(C_3 \times C_3)$. (d) None exists.

(a) $G = \operatorname{Aff}(\mathbb{F}_p)$ has order $p(p-1)$. Let $H$ be the set of $f_{a,b}$ with $a = \pm 1$. It is the preimage of the subgroup $\lbrace 1, -1 \rbrace$ of $\mathbb{F}_p^\times$ under the multiplier homomorphism, so it is a subgroup, with $2p$ elements, since $1 \ne -1$ when $p$ is odd. It is not abelian: $f_{-1,0} \circ t_1 = f_{-1,-1}$ and $t_1 \circ f_{-1,0} = f_{-1,1}$, and $-1 \ne 1$. Then $G$ is not abelian either. (For $p = 3$, $H = G$.) In fact $H = T \rtimes \lbrace f_{1,0}, f_{-1,0} \rbrace$ with $f_{-1,0}$ acting on $T \cong C_p$ by $t_b \mapsto t_{-b}$, so $H \cong \operatorname{Dih}(C_p) \cong D_p$. This is why the affine group of $\mathbb{F}_p$ contains a dihedral group of order $2p$: the multiplier $-1$ is always available, and it acts on the translations by inversion.

(b) In $\mathbb{F}_7^\times$ the element $2$ has order $3$, so $\lbrace 1, 2, 4 \rbrace$ is a subgroup. Its preimage under the multiplier homomorphism of $\operatorname{Aff}(\mathbb{F}_7)$ is a subgroup with $3 \cdot 7 = 21$ elements. It is not abelian: $f_{2,0} \circ t_1 \circ f_{2,0}^{-1} = t_2 \ne t_1$.

(c) By Exercise 8, $D_9$ and $\operatorname{Dih}(C_3 \times C_3)$ have order $18$, are not abelian (their centres are trivial), have nine elements of order $2$ each, and are not isomorphic.

(d) If $F$ has more than two elements, choose $a \in F$ with $a \ne 0, 1$. Then $f_{a,0} \circ t_1 = f_{a,a}$ and $t_1 \circ f_{a,0} = f_{a,1}$ are different. So $\operatorname{Aff}(F)$ is abelian only for $F = \mathbb{F}_2$.

*A remark on (a) and (b).* The subgroups of $\operatorname{Aff}(F)$ that contain $T$ are the preimages of the subgroups of $F^\times$ ([[grp.homs.correspondence]]). For $F = \mathbb{F}_7$, where $F^\times$ is cyclic of order $6$, they have orders $7$, $14$, $21$ and $42$.

**Techniques.** [[tech.build-a-semidirect-product]], carried out inside one group: [[tech.realise-inside-a-concrete-group]].

**Where else.** The non-abelian group of order $pq$ is found in the same way inside the affine group of $\mathbb{F}_q$ ([[grp.products.order-pq-inside-affine-group]], [[grp.products.nonabelian-group-of-order-pq]]). The groups of order $2p$ are classified in [[grp.classification.order-2p]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Prove:

(a) $\operatorname{Aff}(\mathbb{F}_3) \cong S_3$.
(b) $\operatorname{Aff}(\mathbb{F}_4) \cong A_4$.
(c) $AGL_2(\mathbb{F}_2) \cong S_4$, by an isomorphism that carries the translations onto the subgroup $V$ of $S_4$.

<details>
<summary>Solution</summary>

In each part the group is a group of permutations of a set of points, so the inclusion into the group of all permutations of those points is an injective homomorphism. Numbering the $m$ points $1, \dots, m$ turns it into an injective homomorphism to $S_m$.

(a) $\operatorname{Aff}(\mathbb{F}_3)$ is a group of $3 \cdot 2 = 6$ permutations of the $3$ elements of $\mathbb{F}_3$. A subgroup of $S_3$ with $6$ elements is $S_3$.

(b) $\operatorname{Aff}(\mathbb{F}_4)$ is a group of $4 \cdot 3 = 12$ permutations of the $4$ elements of $\mathbb{F}_4$. We show that each of them is even. In $\mathbb{F}_4$, $x + x = 0$ for every $x$. So a translation $t_b$ with $b \ne 0$ exchanges $x$ and $x + b$ for every $x$: it is a product of two disjoint transpositions, which is even. A multiplication $f_{a,0}$ with $a \ne 1$ fixes $0$; it fixes no other point, since $ax = x$ with $x \ne 0$ gives $a = 1$; and it has order $3$, because $\mathbb{F}_4^\times$ has order $3$. A permutation of four points of order $3$ with one fixed point is a $3$-cycle, which is even. Every element is $t_b \circ f_{a,0}$, a product of even permutations. So the image lies in $A_4$, and it has $12 = |A_4|$ elements: the image is $A_4$.

(c) $GL_2(\mathbb{F}_2)$ has $(4 - 1)(4 - 2) = 6$ elements ([[grp.linear.order-of-gl]]) and there are $4$ translations of $\mathbb{F}_2^2$, so $AGL_2(\mathbb{F}_2)$ is a group of $4 \cdot 6 = 24$ permutations of the $4$ points of $\mathbb{F}_2^2$. A subgroup of $S_4$ with $24$ elements is $S_4$. As in (b), a translation by $b \ne 0$ exchanges $x$ and $x + b$, so it is a product of two disjoint transpositions. There are three such translations and three permutations of that cycle type in $S_4$; so the translations correspond to $V$.

Under the isomorphism in (c), the decomposition $AGL_2(\mathbb{F}_2) = \mathbb{F}_2^2 \rtimes GL_2(\mathbb{F}_2)$ becomes $S_4 = V \rtimes P$ of [[grp.products.sn-as-semidirect]], with $GL_2(\mathbb{F}_2)$, the stabiliser of the point $0$, in the part of $P \cong S_3$. Under (b), $\operatorname{Aff}(\mathbb{F}_4) = T \rtimes M$ becomes $A_4 = V \rtimes C_3$.

**Techniques.** [[tech.identify-by-a-faithful-action-and-order]]; [[tech.compare-sizes-to-force-equality]].

**Where else.** [[grp.linear.eg-gl2-f2-is-s3]] identifies $GL_2(\mathbb{F}_2)$ with $S_3$ by letting it act on the three non-zero vectors. The identification of the rotations of a cube with $S_4$ in [[grp.zoo.s4]] has the same shape: a faithful action on four objects and a count. The description of $S_4$ as $V_4 \rtimes \operatorname{Aut}(V_4)$ is [[grp.products.eg-s4-over-klein]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $F$ be a field, and let $x \ne y$ and $u \ne v$ be elements of $F$.

(a) Prove that exactly one element $f$ of $\operatorname{Aff}(F)$ has $f(x) = u$ and $f(y) = v$.
(b) For $F = \mathbb{F}_q$, prove the same statement again without solving any equation for $f$, from the order of the group.

<details>
<summary>Solution</summary>

(a) We need $a \in F^\times$ and $b \in F$ with $ax + b = u$ and $ay + b = v$. Subtracting, $a(x - y) = u - v$. Since $x \ne y$, this holds exactly when $a = (u - v)/(x - y)$, and this $a$ is not zero because $u \ne v$. Then $b = u - ax$ is forced, and with these values both equations hold: the first by the choice of $b$, the second because $ay + b = u - a(x - y) = u - (u - v) = v$. So there is exactly one such $f$.

(b) Let $G = \operatorname{Aff}(\mathbb{F}_q)$ act on the set $\Omega$ of ordered pairs $(x, y)$ of different elements of $\mathbb{F}_q$, by $f \cdot (x, y) = (f(x), f(y))$; the image is again a pair of different elements because $f$ is injective. The set $\Omega$ has $q(q - 1)$ elements.

*The action is transitive.* Given $(x, y) \in \Omega$, the translation $t_{-x}$ carries it to $(0, y - x)$ with $y - x \ne 0$, and the multiplication by $(y - x)^{-1}$ carries that to $(0, 1)$. So every pair is in the orbit of $(0, 1)$.

*Count.* By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), the stabiliser of a pair has order $|G| / |\Omega| = q(q-1)/q(q-1) = 1$. The set of elements carrying $(x, y)$ to $(u, v)$ is not empty, by transitivity, and it is a coset of the stabiliser of $(x, y)$ ([[grp.actions.transporter-is-coset]]); so it has exactly one element.

An action in which exactly one group element carries any ordered pair of different points to any other is called *sharply $2$-transitive*. Statement (a), with $u = x$ and $v = y$, says that only the identity fixes two different points; that is part 1 of [[grp.products.affine-group-classes]] seen from the other side.

**Techniques.** For (a), none from the registry: two linear equations are solved. For (b), [[tech.build-a-set-to-act-on]]: the set of ordered pairs is built so that its stabilisers answer the question, and the orbit–stabiliser theorem gives their order from the known order of the group.

**Where else.** Statement (a) is part of the planned unit [[grp.linear.affine-group-of-the-line]]. [[grp.linear.affine-two-transitive]] treats the affine groups in every dimension, where the action is $2$-transitive but no longer sharply so. Multiply transitive actions are defined in [[grp.permutations.k-transitive]], and the order of a sharply $k$-transitive group is counted in [[grp.permutations.order-of-k-transitive-group]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.12 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 12.** Write $\Pi_1 = 14 \mid 23$, $\Pi_2 = 24 \mid 13$, $\Pi_3 = 34 \mid 12$ for the three ways to split $1, 2, 3, 4$ into two pairs, and $V$ for the set consisting of $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$. The lines below, put in the right order, prove that $V$ is a normal subgroup of $S_4$ and that $S_4 / V \cong S_3$. Two lines do not belong. Give the order.

- A. Hence, by the first isomorphism theorem, the kernel of $\theta$ has $24/6 = 4$ elements.
- B. Since $V$ is abelian, $S_4/V$ is abelian.
- C. A permutation $\sigma$ carries the pairing $ab \mid cd$ to $\sigma(a)\sigma(b) \mid \sigma(c)\sigma(d)$; this is an action of $S_4$ on the three pairings, and it gives a homomorphism $\theta$ from $S_4$ to the group of permutations of the three pairings.
- D. Hence $\ker\theta = V$; in particular $V$ is a normal subgroup.
- E. If $\sigma$ fixes the point $4$, then $\sigma \cdot \Pi_j = \Pi_{\sigma(j)}$, because $\Pi_j$ is the pairing in which the partner of $4$ is $j$.
- F. Hence $S_4 / V$ is isomorphic to the group of permutations of three objects, which is $S_3$, by the first isomorphism theorem again.
- G. Each of $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ carries every pairing to itself; so these three and $e$ are four elements of the kernel, which by the line before has only four.
- H. Hence the six permutations fixing $4$ have six different images under $\theta$, so $\theta$ is surjective.
- I. Each transposition carries every pairing to itself.

<details>
<summary>Solution</summary>

**Answer.** C, E, H, A, G, D, F. Lines B and I do not belong.

C sets up the action and the homomorphism $\theta$. E computes $\theta$ on the permutations fixing $4$, and H draws from E that $\theta$ is onto a group with six elements. A then counts the kernel. G finds four elements in the kernel, and refers to the count in A; D concludes that the kernel is $V$, and a kernel is a normal subgroup. F applies the first isomorphism theorem to $\theta$, now that its kernel and image are known.

The order is forced: each of H, A, D, F begins with "Hence" and draws on the line placed before it, and G quotes the count made in A.

Line B is false: $S_4/V \cong S_3$ is not abelian. A quotient by an abelian subgroup need not be abelian. Line I is false: $(1\,2)$ carries $\Pi_1 = 14 \mid 23$ to $24 \mid 13 = \Pi_2$.

**Techniques.** [[tech.let-the-group-act]]; [[tech.show-normal-as-a-kernel]]; [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** This is Proof B of part 3 of [[grp.products.sn-as-semidirect]], and it is [[grp.permutations.s4-modulo-v4]] in the cluster on permutations. The same three moves identify $G/Z(G)$ with the group of inner automorphisms ([[grp.homs.inner-automorphisms]]), and the action of a group on the cosets of a subgroup gives a normal subgroup as a kernel in [[grp.actions.coset-action]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.13 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 13.** For $m = 3$ the following argument is a correct proof that $D_6 \cong D_3 \times C_2$. Here it is with $m = 2$, as a "proof" that $D_4 \cong D_2 \times C_2$. The conclusion is false, since $D_4$ is not abelian and $D_2 \times C_2$ is. Exactly one step is wrong. Which one, and why?

1. In $D_4 = D_{2m}$ let $N = \lbrace e, r^2, s, r^2 s \rbrace$, the set of elements $r^{2k} s^j$. By the product rule it is closed under products, so it is a subgroup. It has $2m = 4$ elements, so its index is $2$ and it is normal.
2. The map $(i, j) \mapsto r^{2i} s^j$ is an isomorphism from $C_m \rtimes_{-1} C_2$ to $N$, because $r^2$ has order $m$, $s$ has order $2$ and $s r^2 s^{-1} = r^{-2}$. So $N \cong D_m = D_2$.
3. Let $Z = \langle r^m \rangle = \lbrace e, r^2 \rbrace$. The element $r^m$ commutes with $r$, and $s r^m s^{-1} = r^{-m} = r^m$. So $r^m$ is central and $Z$ is a normal subgroup of order $2$.
4. $N \cap Z = \lbrace e \rbrace$, because $r^m$ is not among the elements $r^{2k} s^j$ of $N$.
5. Two normal subgroups that meet only in $e$ and whose orders multiply to the order of the group make the group their internal direct product. Here $|N| \cdot |Z| = 2m \cdot 2 = |D_{2m}|$. So $D_{2m} \cong N \times Z \cong D_m \times C_2$.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

For $m = 2$, $r^m = r^2 = r^{2 \cdot 1}$ is one of the elements $r^{2k}$ of $N$. So $Z \subseteq N$ and $N \cap Z = Z$, which has two elements. For $m = 3$ the step is right: $r^3$ is an odd power of $r$, the parity of an exponent is well defined modulo $6$, and the powers of $r$ in $N$ are the even ones. In general step 4 holds exactly when $m$ is odd.

The other steps are correct for $m = 2$. Step 1: the four elements are closed under products. Step 2: $C_2 \rtimes_{-1} C_2$ is $C_2 \times C_2$, and $N$ is a Klein four-group. Step 3: $r^2$ is central in $D_4$. Step 5 is a correct deduction from the steps before it; its conclusion is false only because step 4 is.

**Techniques.** None from the registry. The proof is read line by line against the smallest case.

**Where else.** [[grp.products.false-d2n-is-dn-times-c2]] states the false generalisation, and Exercise 6(b) the true one. A central subgroup of order $2$ that lies inside every candidate complement also prevents $Q_8$ and $C_4$ from splitting ([[grp.products.false-centre-has-complement]], [[grp.products.pair-c4-and-s3-over-c2]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** Let $n \ge 2$. Prove that $S_n$ is not the internal direct product of two normal subgroups $N$ and $K$ that are both different from $\lbrace e \rbrace$ and from $S_n$.

<details>
<summary>Solution</summary>

An internal direct product $S_n = N \times K$ requires $N \cap K = \lbrace e \rbrace$ ([[grp.products.internal-direct-product]]). We show that any two normal subgroups of $S_n$ other than $\lbrace e \rbrace$ have more than the identity in common, by listing the normal subgroups.

- $n = 2$: $S_2$ has order $2$; its only subgroups are $\lbrace e \rbrace$ and $S_2$, so there is no candidate.
- $n = 3$: a normal subgroup of order $2$ would be central (its one element other than $e$ is fixed by every conjugation), and $Z(S_3)$ is trivial ([[grp.permutations.centre-of-sn]]). The only subgroup of order $3$ is $A_3$. So the normal subgroups are $\lbrace e \rbrace$, $A_3$, $S_3$.
- $n = 4$: the normal subgroups are $\lbrace e \rbrace$, $V$, $A_4$, $S_4$ ([[grp.permutations.normal-subgroups-of-s4]]).
- $n \ge 5$: the normal subgroups are $\lbrace e \rbrace$, $A_n$, $S_n$ ([[grp.permutations.normal-subgroups-of-sn]]).

In every case the normal subgroups form a chain $\lbrace e \rbrace < \dots < S_n$: of any two, one contains the other. So if $N$ and $K$ are normal and neither is $\lbrace e \rbrace$, then $N \cap K$ is the smaller of the two, which is not $\lbrace e \rbrace$. Hence $S_n$ is not their internal direct product.

Consequently $S_n$ is not isomorphic to a direct product $G_1 \times G_2$ of two groups with more than one element each: such an isomorphism would carry $G_1 \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times G_2$ to normal subgroups $N$, $K$ of $S_n$ as above ([[grp.products.factors-in-product]]). This includes the statement that $S_n \not\cong A_n \times C_2$ for $n \ge 3$.

**Techniques.** None from the registry. The list of normal subgroups is consulted and found to be a chain.

**Where else.** This is [[grp.products.sn-indecomposable]], which the mixed sheet of this cluster returns to. Cyclic groups of prime power order also have their normal subgroups in a chain ([[grp.foundations.subgroups-of-cyclic]]). In $Q_8$, all non-trivial normal subgroups contain the centre, which is enough to rule out a direct product ([[grp.products.q8-is-no-product]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.15 form=compute marking=rule level=2 check=attacked -->
**Exercise 15.** By [[grp.products.eg-isometries-of-the-line]], the isometries of the line $\mathbb{R}$ are the translations $t_b : x \mapsto x + b$ and the maps $\rho_b : x \mapsto -x + b$, for $b \in \mathbb{R}$.

(a) For each isometry, find its fixed points and its order.
(b) Compute $\rho_b \circ \rho_c$ and $t_d \circ \rho_b \circ t_d^{-1}$.
(c) Let $X = \mathbb{Z} \cup \bigl(\mathbb{Z} + \tfrac14\bigr)$, the set of real numbers $k$ and $k + \tfrac14$ with $k$ an integer. Find all isometries of the line that carry $X$ onto itself. Which of them fix a point of $X$? Name the group they form.

<details>
<summary>Solution</summary>

**Answer.** (a) $t_0$ is the identity. For $b \ne 0$, $t_b$ has no fixed point and infinite order. Each $\rho_b$ has exactly one fixed point, $b/2$, and order $2$. (b) $\rho_b \circ \rho_c = t_{b - c}$ and $t_d \circ \rho_b \circ t_d^{-1} = \rho_{b + 2d}$. (c) The translations $t_k$ with $k \in \mathbb{Z}$ and the maps $\rho_b$ with $b \in \mathbb{Z} + \tfrac14$. Only the identity fixes a point of $X$. The group is isomorphic to $D_\infty$.

(a) $x + b = x$ only if $b = 0$, and $t_b^k = t_{kb}$ is the identity only if $kb = 0$. The equation $-x + b = x$ has the one solution $x = b/2$; and $\rho_b(\rho_b(x)) = -(-x + b) + b = x$, so $\rho_b$ has order $2$. Geometrically $\rho_b$ is the reflection of the line in the point $b/2$.

(b) $\rho_b(\rho_c(x)) = -(-x + c) + b = x + (b - c)$. And $t_d(\rho_b(t_d^{-1}(x))) = -(x - d) + b + d = -x + (b + 2d)$.

(c) *Translations.* If $t_b$ carries $X$ to itself then $b = t_b(0) \in X$. If $b \in \mathbb{Z} + \tfrac14$, then $t_b(\tfrac14) \in \mathbb{Z} + \tfrac12$, which is not in $X$. So $b \in \mathbb{Z}$; and each $t_k$ with $k \in \mathbb{Z}$ carries $\mathbb{Z}$ onto $\mathbb{Z}$ and $\mathbb{Z} + \tfrac14$ onto itself.

*Reflections.* If $\rho_b$ carries $X$ to itself then $b = \rho_b(0) \in X$. If $b \in \mathbb{Z}$, then $\rho_b(\tfrac14) = b - \tfrac14 \in \mathbb{Z} + \tfrac34$, which is not in $X$. So $b \in \mathbb{Z} + \tfrac14$. Conversely, for such $b$ and $k \in \mathbb{Z}$: $\rho_b(k) = b - k \in \mathbb{Z} + \tfrac14$ and $\rho_b(k + \tfrac14) = b - \tfrac14 - k \in \mathbb{Z}$. So $\rho_b$ maps $X$ into $X$, and onto $X$ because $\rho_b$ is its own inverse.

*Fixed points.* The fixed point of $\rho_b$ with $b = k + \tfrac14$ is $\tfrac{k}{2} + \tfrac18$, which is not in $X$. The translations $t_k$, $k \ne 0$, fix nothing.

*The group.* Let $G$ be this group, $N = \lbrace t_k : k \in \mathbb{Z} \rbrace$ and $\rho = \rho_{1/4}$. $N$ is the kernel of the homomorphism from $G$ to $\lbrace \pm 1 \rbrace$ recording the coefficient of $x$, so it is normal; it is infinite cyclic, generated by $t_1$. The subgroup $\langle \rho \rangle$ has order $2$ and meets $N$ only in the identity, and $\rho_{k + 1/4} = t_k \circ \rho$. Also $\rho \circ t_k \circ \rho^{-1}$ sends $x$ to $-\bigl((-x + \tfrac14) + k\bigr) + \tfrac14 = x - k$, so $\rho$ acts on $N$ by inversion. Hence $G = N \rtimes \langle \rho \rangle \cong \mathbb{Z} \rtimes_{-1} C_2 \cong D_\infty$.

So $X$ has the same symmetry group, up to isomorphism, as the set $\mathbb{Z}$, but it sits differently in $E(1)$: no symmetry of $X$ other than the identity fixes a point of $X$, while half of the reflections of $\mathbb{Z}$ fix an integer.

**Techniques.** [[tech.recognise-a-product-from-inside]] for the last step; the rest is direct computation.

**Where else.** The two classes of reflections of $\mathbb{Z}$, those that fix an integer and those that do not, are [[grp.products.eg-infinite-dihedral-complements]]. The models of $D_\infty$ are compared in [[grp.zoo.infinite-dihedral-models]]. The same classification one dimension up is [[grp.zoo.euclidean-plane-classification]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** For a real number $\theta$ let $R_\theta = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$, the rotation of the plane about the origin through the angle $\theta$; recall that $R_\theta R_\varphi = R_{\theta + \varphi}$.

(a) Let $f(x) = R_\theta\, x + b$ with $\theta$ not a multiple of $2\pi$. Prove that $f$ has exactly one fixed point $c$.
(b) Prove that $f = t_c \circ R_\theta \circ t_c^{-1}$. (So $f$ is the rotation through $\theta$ about the point $c$.)
(c) Let $f$ be the rotation through $\theta$ about a point $c$ and $g$ the rotation through $\varphi$ about a different point $c'$, in the sense of (b), with neither angle a multiple of $2\pi$. Prove that $f \circ g$ is a rotation about some point if $\theta + \varphi$ is not a multiple of $2\pi$, and a translation other than the identity if it is.

<details>
<summary>Solution</summary>

(a) A fixed point is a solution $x$ of $(I - R_\theta)\,x = b$. The determinant of $I - R_\theta$ is

$$(1 - \cos\theta)^2 + \sin^2\theta = 2 - 2\cos\theta ,$$

which is not $0$ because $\cos\theta \ne 1$ when $\theta$ is not a multiple of $2\pi$. So $I - R_\theta$ is invertible and there is exactly one solution, $c = (I - R_\theta)^{-1} b$.

(b) For every $x$,

$$t_c\bigl(R_\theta(t_c^{-1}(x))\bigr) = R_\theta(x - c) + c = R_\theta\, x + (I - R_\theta)\,c = R_\theta\, x + b = f(x) .$$

(c) By (b), $f(x) = R_\theta x + b$ and $g(x) = R_\varphi x + b'$ for some $b, b'$. The linear part is a homomorphism $E(2) \to O(2)$ ([[grp.products.euclidean-group]]), so $f \circ g$ has linear part $R_\theta R_\varphi = R_{\theta + \varphi}$.

If $\theta + \varphi$ is not a multiple of $2\pi$, then by (a) and (b) $f \circ g$ is the rotation through $\theta + \varphi$ about its one fixed point.

If $\theta + \varphi$ is a multiple of $2\pi$, the linear part of $f \circ g$ is $I$, so $f \circ g$ is in the kernel of the linear part, which is the group of translations: $f \circ g = t_v$ for some $v$. Suppose $v = 0$. Then $g = f^{-1}$, and since $f$ fixes $c$, so does $g$. But by (a) the only fixed point of $g$ is $c'$, and $c' \ne c$. So $v \ne 0$.

**Techniques.** None from the registry for (a) and (b). In (c) the question is pushed through the homomorphism to $O(2)$, where it is the addition of angles; this is the move of [[tech.work-in-a-quotient]], with the translations as the part made invisible.

**Where else.** (b) is [[grp.linear.eg-rotation-about-another-point]]. The classification of all plane isometries by linear part and fixed points is [[grp.zoo.euclidean-plane-classification]]. The witness to [[grp.products.false-isometry-with-nontrivial-linear-part-has-fixed-point]] is what happens when the linear part is a reflection: then $I - A$ is not invertible. Part 1 of [[grp.products.affine-group-classes]] is statement (a) in dimension one over any field.

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.17 form=prove marking=judged level=3 check=attacked -->
**Exercise 17.** Let $G$ be a group generated by two elements $a$ and $b$, each of order $2$ (they may be equal). Put $c = ab$. Prove that $G \cong D_n$ if $c$ has finite order $n$ (with the conventions for $D_1$ and $D_2$), and $G \cong D_\infty$ if $c$ has infinite order.

<details>
<summary>Solution</summary>

Let $N = \langle c \rangle$.

*$a$ inverts $c$.* Since $a^{-1} = a$ and $b^{-1} = b$: $a c a^{-1} = a(ab)a = ba = b^{-1} a^{-1} = (ab)^{-1} = c^{-1}$.

*$N$ is normal and $G = N \langle a \rangle$.* Since $b = a(ab) = ac$, the group $G$ is generated by $a$ and $c$. Conjugation by $c$ maps $N$ to itself, and conjugation by $a$ maps $c^k$ to $c^{-k}$, so it maps $N$ to itself. The elements $g$ with $g N g^{-1} = N$ form a subgroup, the normaliser of $N$ ([[grp.cosets.normaliser]]); it contains the generators $a$ and $c$, so it is $G$. So $N \trianglelefteq G$. Then $N\langle a \rangle$ is a subgroup ([[grp.cosets.product-is-subgroup]]) containing $a$ and $c$, so $N \langle a \rangle = G$.

*$a \notin N$.* Suppose $a \in N$. Since $N$ is abelian, $a$ commutes with $c$, so $c = a c a^{-1} = c^{-1}$ and $c^2 = e$. Then $N = \lbrace e, c \rbrace$, and since $a \in N$ and $a \ne e$ we get $a = c = ab$, so $b = e$. That contradicts $b$ having order $2$. Hence $a \notin N$, and $N \cap \langle a \rangle = \lbrace e \rbrace$.

*Conclusion.* $G = N \rtimes \langle a \rangle$ ([[grp.products.semidirect-decomposition]]), and $a$ acts on $N$ by inversion. By the recognition theorem and a relabelling of $\langle a \rangle$ as $C_2$ ([[grp.products.internal-semidirect-product]], [[grp.products.semidirect-relabel-factors]]), $G \cong \operatorname{Dih}(N)$. If $c$ has order $n$ then $N \cong C_n$ and $G \cong \operatorname{Dih}(C_n) \cong D_n$; if $c$ has infinite order then $N \cong \mathbb{Z}$ and $G \cong \operatorname{Dih}(\mathbb{Z}) \cong D_\infty$ ([[grp.products.generalised-dihedral]]).

The small cases: $n = 1$ means $a = b$ and $G$ has order $2$; $n = 2$ means $a \ne b$ and $ab = ba$, and $G$ is a Klein four-group.

*Remark.* The first two steps alone give a surjective homomorphism $\mathbb{Z} \rtimes_{-1} C_2 \to G$, $(k, j) \mapsto c^k a^j$, by [[grp.products.semidirect-universal-property]]. So every group generated by two elements of order $2$ is a quotient of $D_\infty$.

**Techniques.** [[tech.recognise-a-product-from-inside]]; [[tech.check-on-generators]] for the normality of $N$.

**Where else.** This is [[grp.zoo.dn-two-involutions]], proved there with the normal form of $D_n$. In a regular polygon, two reflections in adjacent axes generate all of $D_n$ and their product is the rotation $r$ or $r^{-1}$. The same statement is used to recognise $D_n$ among the groups of order $2n$ in [[grp.classification.dihedral-from-inverting-involution]]. In the plane, two reflections in lines through one point generate a finite group exactly when their product, a rotation, has finite order; the finite groups that arise are the dihedral groups of [[grp.linear.finite-subgroups-of-o2]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.18 form=compute marking=rule level=2 check=attacked -->
**Exercise 18.** The *derived subgroup* $G'$ of a group $G$ is the subgroup generated by all the commutators $x y x^{-1} y^{-1}$ with $x, y \in G$. Find $G'$ and the order of $G/G'$ for:

(a) $G = D_n$, $n \ge 3$; (b) $G = \operatorname{Aff}(\mathbb{F}_q)$; (c) $G = S_n$, $n \ge 2$.

<details>
<summary>Solution</summary>

**Answer.** (a) $G' = \langle r^2 \rangle$; $|G/G'|$ is $2$ for $n$ odd and $4$ for $n$ even. (b) $G' = T$ and $|G/G'| = q - 1$ for $q \ge 3$; $G'$ is trivial and $|G/G'| = 2$ for $q = 2$. (c) $G' = A_n$ and $|G/G'| = 2$.

One fact is used in each part: if $N \trianglelefteq G$ and $G/N$ is abelian, then $G' \le N$. Indeed the image of a commutator $x y x^{-1} y^{-1}$ in the abelian group $G/N$ is the identity, so every commutator lies in $N$, and so does the subgroup they generate ([[grp.solvable.abelian-quotient-criterion]]).

(a) *Lower bound.* $s r s^{-1} r^{-1} = r^{-1} r^{-1} = r^{-2}$ is a commutator, so $\langle r^2 \rangle \le G'$. *Upper bound.* $\langle r^2 \rangle$ is normal (Exercise 5). If $n$ is odd, $\langle r^2 \rangle = \langle r \rangle$ and the quotient has order $2$. If $n$ is even, $\langle r^2 \rangle$ has order $n/2$ and the quotient has order $4$. A group of order $2$ or $4$ is abelian ([[grp.pgroups.order-p-squared]]), so $G' \le \langle r^2 \rangle$. Hence $G' = \langle r^2 \rangle$. For $n$ even the quotient is a Klein four-group, since the square of every element of $D_n$ lies in $\langle r^2 \rangle$.

(b) *Upper bound.* $G/T \cong \mathbb{F}_q^\times$ is abelian, so $G' \le T$. *Lower bound.* For $a \ne 0$ and $b \in \mathbb{F}_q$,

$$f_{a,0} \circ t_b \circ f_{a,0}^{-1} \circ t_b^{-1} = t_{ab} \circ t_{-b} = t_{(a-1)b} .$$

If $q \ge 3$, choose $a \ne 0, 1$; then $(a - 1)b$ runs through all of $\mathbb{F}_q$ as $b$ does, so every translation is a commutator and $T \le G'$. Hence $G' = T$ and $G/G' \cong \mathbb{F}_q^\times$ has order $q - 1$. If $q = 2$, $G$ has order $2$, so it is abelian and $G'$ is trivial.

(c) *Upper bound.* $S_n/A_n$ has order $2$, so $G' \le A_n$. For $n = 2$ this gives $G' = \lbrace e \rbrace = A_2$. *Lower bound for $n \ge 3$.* The commutator of $(1\,2)$ and $(1\,3)$ is

$$(1\,2)(1\,3)(1\,2)^{-1}(1\,3)^{-1} = (1\,2)(1\,3)(1\,2)(1\,3) = (1\,2\,3) .$$

(Follow each point from right to left: $1 \mapsto 3 \mapsto 3 \mapsto 1 \mapsto 2$, $2 \mapsto 2 \mapsto 1 \mapsto 3 \mapsto 3$, $3 \mapsto 1 \mapsto 2 \mapsto 2 \mapsto 1$.) A conjugate of a commutator is a commutator, so $G'$ is normal, and it contains every conjugate of $(1\,2\,3)$, that is, every $3$-cycle ([[grp.permutations.conjugacy-is-cycle-type]]). The $3$-cycles generate $A_n$ ([[grp.permutations.an-generated-by-3-cycles]]). So $A_n \le G'$, and $G' = A_n$.

In all three families the derived subgroup lies in the normal factor of the semidirect product, and for $\operatorname{Aff}(\mathbb{F}_q)$ with $q \ge 3$ and for $S_n$ it is that factor. For $D_n$ with $n$ even it is smaller, because the complement acts on $\langle r \rangle$ without moving the coset of $r$ modulo $\langle r^2 \rangle$.

**Techniques.** None from the registry beyond the definition: a commutator is computed for the lower bound, and an abelian quotient gives the upper bound.

**Where else.** [[grp.solvable.derived-subgroup]] and [[grp.solvable.abelianisation]] develop the notion; [[grp.zoo.dn-derived-subgroup-and-quotients]] has part (a), and [[grp.permutations.commutators-in-sn]] part (c). The upper-and-lower-bound pattern is also how [[grp.solvable.an-perfect]] shows $A_n' = A_n$ for $n \ge 5$.

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.19 form=prove marking=judged level=3 check=attacked -->
**Exercise 19.** Let $p$ be a prime. Label the $p$ points that $S_p$ permutes by the elements of $\mathbb{F}_p$, and let $C$ be the subgroup generated by the $p$-cycle $\tau : x \mapsto x + 1$. Prove that the normaliser $N_{S_p}(C)$ is the group $\operatorname{Aff}(\mathbb{F}_p)$ of the maps $x \mapsto ax + b$, of order $p(p - 1)$.

<details>
<summary>Solution</summary>

Note first that $C = \lbrace \tau^b \rbrace = \lbrace t_b : b \in \mathbb{F}_p \rbrace = T$, the group of translations.

*$\operatorname{Aff}(\mathbb{F}_p) \le N_{S_p}(C)$.* The translations are a normal subgroup of $\operatorname{Aff}(\mathbb{F}_p)$ ([[grp.products.affine-group]]), so every affine map normalises $T = C$.

*$N_{S_p}(C) \le \operatorname{Aff}(\mathbb{F}_p)$, first solution.* Let $g \in S_p$ with $g C g^{-1} = C$. Then $g \tau g^{-1}$ is an element of $C$ other than $e$, so $g \tau g^{-1} = \tau^a$ for some $a \in \mathbb{F}_p^\times$; that is, $g \circ \tau = \tau^a \circ g$. Applied to a point $x$ this says

$$g(x + 1) = g(x) + a .$$

By induction $g(k \cdot 1) = g(0) + ka$ for $k = 0, 1, \dots, p - 1$, and every element of $\mathbb{F}_p$ is $k \cdot 1$ for such a $k$. So $g(x) = ax + g(0)$: $g = f_{a, g(0)}$ is affine.

*Second solution, by counting.* An element of order $p$ in $S_p$ is a $p$-cycle, because its order is the least common multiple of its cycle lengths, which are at most $p$ ([[grp.permutations.order-from-cycle-type]]). There are $(p-1)!$ different $p$-cycles: write the cycle starting from a fixed point, and arrange the other $p - 1$ points after it. Each subgroup of order $p$ contains $p - 1$ of them, and two different subgroups of order $p$ share only $e$. So $S_p$ has $(p-1)!/(p-1) = (p-2)!$ subgroups of order $p$. Any two $p$-cycles are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), so these subgroups form one orbit under conjugation, and the stabiliser of $C$ in this action is $N_{S_p}(C)$. By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]),

$$|N_{S_p}(C)| = \frac{p!}{(p-2)!} = p(p - 1) = |\operatorname{Aff}(\mathbb{F}_p)| .$$

With the inclusion proved first, the two groups are equal.

**Techniques.** First solution: [[tech.act-on-normal-subgroup-by-automorphisms]], in that $g$ is pinned down by the automorphism $\tau \mapsto \tau^a$ it induces on $C$. Second solution: [[tech.act-by-conjugation-on-subgroups]] and [[tech.compare-sizes-to-force-equality]].

**Where else.** $C$ is a Sylow $p$-subgroup of $S_p$, so the count $(p-2)!$ is the number of Sylow $p$-subgroups, and $(p-2)! \equiv 1 \pmod p$ is Wilson's theorem ([[grp.sylow.sylow-of-sn]], [[grp.sylow.counting]]). The group $\operatorname{Aff}(\mathbb{F}_p)$ as the normaliser of the translations inside the group of all permutations is the case $G = C_p$ of [[grp.products.holomorph-as-normaliser]]. The centraliser of $\tau$ is $C$ itself ([[grp.permutations.centraliser-of-n-cycle]]), and $N/C \cong \mathbb{F}_p^\times$ is an instance of [[grp.homs.n-over-c]].

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.20 form=explore marking=judged level=3 check=attacked -->
**Exercise 20.** Let $G$ be a group of permutations of a finite set $X$ that carries any point to any other, and fix a point $x_0$ with stabiliser $G_{x_0}$. Call a normal subgroup $K$ of $G$ a *normal complement of the point stabiliser* if $G = K \rtimes G_{x_0}$.

(a) Describe such subgroups $K$ in terms of how $K$ itself acts on $X$.
(b) Find one for each of: $D_n$ acting on the corners of the $n$-gon; $\operatorname{Aff}(\mathbb{F}_q)$ acting on $\mathbb{F}_q$; $A_4$ acting on four points.
(c) For which $n \ge 3$ does $A_n$, acting on $n$ points, have one?
(d) Compare the subgroups $K$ you have found, and those of [[grp.products.point-stabiliser-normal-complement]]. What do their orders suggest, and which of the groups $G$ spoil the pattern?

<details>
<summary>Solution</summary>

One line of development.

(a) *Claim: a normal subgroup $K$ is a normal complement of the point stabiliser exactly when $K$ carries $x_0$ to every point and only the identity of $K$ fixes $x_0$.* (Then $K$ acts regularly on $X$, in the sense of [[grp.actions.regular-action]], and $|K| = |X|$.)

Suppose $K$ has the two properties. Then $K \cap G_{x_0} = \lbrace e \rbrace$. For $g \in G$ choose $k \in K$ with $k(x_0) = g(x_0)$; then $k^{-1} g$ fixes $x_0$, so $g \in K G_{x_0}$. Hence $G = K \rtimes G_{x_0}$. Conversely, suppose $G = K \rtimes G_{x_0}$. The elements of $K$ fixing $x_0$ form $K \cap G_{x_0} = \lbrace e \rbrace$. And any point is $g(x_0)$ for some $g = k h$ with $k \in K$, $h \in G_{x_0}$, so it is $k(x_0)$.

(b) For $D_n$: $K = \langle r \rangle$. It is normal, the rotations carry the corner $0$ to every corner, and only the identity rotation fixes it. For $\operatorname{Aff}(\mathbb{F}_q)$: $K = T$, since $t_b(0) = b$. For $A_4$: $K = V$, by part 3 of [[grp.products.sn-as-semidirect]]; for any two points exactly one element of $V$ carries the first to the second.

(c) For $n = 3$: $A_3$ has order $3$ and its point stabiliser is trivial, so $K = A_3$. For $n = 4$: $K = V$. For $n \ge 5$ there is none: $A_n$ is simple ([[grp.permutations.an-simple]]), so its only normal subgroups are $\lbrace e \rbrace$ and $A_n$, of orders $1$ and $n!/2$, and by (a) $K$ would have order $n$. So the answer is $n \le 4$, the same as for $S_n$.

(d) The subgroups found are:

| $G$ | $K$ | order of $K$ |
|---|---|---|
| $S_2$, $S_3$, $S_4$ | $S_2$, $A_3$, $V$ | $2$, $3$, $4$ |
| $A_3$, $A_4$ | $A_3$, $V$ | $3$, $4$ |
| $\operatorname{Aff}(\mathbb{F}_q)$ | $T \cong (\mathbb{F}_q, +)$ | $q$, a prime power |
| $D_n$ | $\langle r \rangle \cong C_n$ | any $n \ge 3$ |

Apart from the last row, every $K$ is abelian, its order is a power of a prime $p$, and all its elements other than $e$ have order $p$: $C_2$, $C_3$, $C_2 \times C_2$, and the additive group of a field of characteristic $p$. The last row spoils the pattern: $C_n$ for any $n$. What separates $D_n$, $n \ge 4$, from the others is how the point stabiliser acts on the remaining points. In $S_n$, $A_4$ and $\operatorname{Aff}(\mathbb{F}_q)$ the stabiliser of a point carries any other point to any other (for the affine group this is Exercise 11). The group $A_3$ fits the pattern without having this property: its point stabiliser is trivial, and $K = A_3$ has prime order for the plain reason that $3$ is prime. In $D_n$ the stabiliser of the corner $0$ is $\lbrace e, s \rbrace$, which cannot carry the corner $1$ to the corner $2$ when $n \ge 4$.

*Conjecture.* If the set has at least two points and the stabiliser of a point carries any other point to any other, then a normal complement of the point stabiliser has prime power order, is abelian, and has all its elements other than $e$ of the same prime order. Exercise 21 proves this.

*What else a reader might find.* For $n = 3$ the group $D_3 = S_3$ does fit the pattern. In $D_n$ with $n$ even, there is a second normal regular subgroup, $\langle r^2,rs\rangle$. It has index $2$ and does not contain $s$, so it too is a normal complement of the stabiliser $\langle s\rangle$ of $0$. And (a) does not need $K$ to be normal: a subgroup $K$ with the two properties always satisfies $K \cap G_{x_0} = \lbrace e \rbrace$ and $G = K G_{x_0}$.

**Techniques.** [[tech.frattini-argument]] in (a): an element of $G$ is corrected by an element of the transitive subgroup $K$ so that it fixes $x_0$. [[tech.tabulate-and-guess]] in (d). Part (c) uses the simplicity of $A_n$ directly.

**Where else.** [[grp.sylow.frattini-argument]] is the same correction with the set of Sylow subgroups of a normal subgroup in place of $X$. Regular normal subgroups of permutation groups are studied in [[grp.permutations.regular-normal-subgroup]]. A group acting on itself by left translation is the standard regular action ([[grp.permutations.regular-representation]]), and the holomorph is built by adding a point stabiliser to it ([[grp.products.holomorph]]).

</details>

<!-- unit: kind=exercise id=x.grp.products.semidirect-families.21 form=prove marking=judged level=4 check=attacked -->
**Exercise 21.** Let $G$ be a group of permutations of a finite set $X$ with at least two points, carrying any point to any other. Let $x_0 \in X$, and suppose that the stabiliser $G_{x_0}$ carries any point other than $x_0$ to any other point other than $x_0$. Let $K$ be a normal subgroup of $G$ with $G = K \rtimes G_{x_0}$. Prove that there is a prime $p$ such that every element of $K$ other than $e$ has order $p$, that $K$ is abelian, and that $|X|$ is a power of $p$.

<details>
<summary>Solution</summary>

*Step 1: match $K$ with $X$.* Define $\beta : K \to X$ by $\beta(k) = k(x_0)$. If $\beta(k) = \beta(k')$ then $k'^{-1}k \in K \cap G_{x_0} = \lbrace e \rbrace$, so $\beta$ is injective. Every point is $g(x_0)$ for some $g = kh$ with $k \in K$ and $h \in G_{x_0}$, hence is $k(x_0)$; so $\beta$ is surjective. Thus $|K| = |X| \ge 2$, and $\beta(e) = x_0$.

*Step 2: conjugation by the stabiliser.* For $h \in G_{x_0}$ let $\gamma_h$ be conjugation by $h$ restricted to $K$; it is an automorphism of $K$ because $K$ is normal. For $k \in K$,

$$\beta(\gamma_h(k)) = h k h^{-1}(x_0) = h\bigl(k(x_0)\bigr) = h\bigl(\beta(k)\bigr) .$$

Let $k, k' \in K$ be two elements other than $e$. Then $\beta(k)$ and $\beta(k')$ are points other than $x_0$, so by hypothesis some $h \in G_{x_0}$ has $h(\beta(k)) = \beta(k')$, and then $\gamma_h(k) = k'$. So any element of $K$ other than $e$ is carried to any other by an automorphism of $K$.

*Step 3: one prime.* An automorphism preserves the order of an element, so all elements of $K$ other than $e$ have the same order, $m$ say. Let $p$ be a prime dividing $|K|$. By Cauchy's theorem ([[grp.actions.cauchy]]) $K$ has an element of order $p$, so $m = p$. If another prime $q$ divided $|K|$, Cauchy's theorem would give an element of order $q \ne p$. So $|K|$ is a power of $p$, and so is $|X| = |K|$.

*Step 4: $K$ is abelian.* A group whose order is a power of a prime, with more than one element, has a centre with more than one element ([[grp.pgroups.centre-nontrivial]]). Choose $z \in Z(K)$ with $z \ne e$. An automorphism of $K$ maps the centre to itself ([[grp.homs.centre-characteristic]]). By step 2 every element of $K$ other than $e$ is $\gamma_h(z)$ for some $h$, so it is central. Hence $K$ is abelian.

So $K$ is an abelian group in which every element other than $e$ has order $p$: an elementary abelian $p$-group ([[grp.pgroups.elementary-abelian]]).

*Check against the examples.* For $S_n$ acting on $n$ points the hypothesis on the stabiliser holds, so a normal complement can exist only when $n$ is a prime power; this excludes $n = 6, 10, 12, \dots$ but not $n = 5, 7, 8, 9$, which Proof B of [[grp.products.point-stabiliser-normal-complement]] excludes with a finer argument using two fixed elements.

**Techniques.** [[tech.frattini-argument]] in step 1; [[tech.act-on-normal-subgroup-by-automorphisms]] in steps 2 to 4; [[tech.pass-through-a-characteristic-subgroup]] in step 4, with the centre of $K$.

**Where else.** This is the first half of the planned unit [[grp.permutations.regular-normal-subgroup]]. The affine groups $AGL_n(\mathbb{F}_p)$ acting on $\mathbb{F}_p^n$ show that every elementary abelian group does occur ([[grp.linear.affine-two-transitive]]). The same conclusion, elementary abelian, is reached for a minimal normal subgroup of a finite solvable group in [[grp.solvable.minimal-normal-elementary-abelian]]; there the lever is that a characteristic subgroup of a minimal normal subgroup is trivial or everything, and here it is a group of automorphisms that moves any non-identity element to any other. A normal subgroup of order $p$ acted on by the rest of the group is the starting point of [[grp.products.holomorph-of-elementary-abelian]].

</details>

## Techniques in this lesson

**[[tech.recognise-a-product-from-inside]]: a normal subgroup $N$ and a subgroup $H$ with $N \cap H$ trivial and $NH = G$ make $G = N \rtimes H$, direct exactly when $H$ is normal too.** This is the main move of the lesson. Used in Proof A of [[grp.products.dihedral-as-semidirect]] (rotations and one reflection), in the proof of parts 1 and 2 and in Proof A of part 3 of [[grp.products.sn-as-semidirect]], in part 3 of [[grp.products.euclidean-group]] (translations and the isometries fixing the origin), and in Exercises 6(b), 7, 15 and 17. Where else: [[grp.products.internal-semidirect-product]]; [[grp.products.internal-direct-product]]; the groups of order $pq$ in [[grp.sylow.order-pq]].

**[[tech.realise-inside-a-concrete-group]]: model a group as maps $x \mapsto ax + b$, as permutations or as symmetries, and compute there.** Used in the pair and in both proofs of [[grp.products.dihedral-as-semidirect]], where $D_n$ is the group of maps $x \mapsto \pm x + b$ of $\mathbb{Z}/n$; in [[grp.products.eg-affine-maps-of-z4]]; and in Exercise 9, where groups of order $2p$ and $21$ are found inside affine groups. Where else: [[grp.zoo.dn-vertex-labelling]]; [[grp.products.order-pq-inside-affine-group]]; [[grp.zoo.d4-realisations]].

**[[tech.build-a-semidirect-product]]: choose $N$, $H$ and a non-trivial homomorphism $H \to \operatorname{Aut}(N)$ to get a non-abelian group of a wanted order.** Used in Exercise 9. The groups $\operatorname{Dih}(A)$ and $\operatorname{Aff}(F)$ are the two simplest outputs of this move: $C_2$ acting by inversion, and $F^\times$ acting by multiplication. Where else: [[grp.products.nonabelian-group-of-order-pq]]; [[grp.products.metacyclic-construction]].

**[[tech.show-normal-as-a-kernel]]: exhibit a subgroup as the kernel of a homomorphism.** Used in [[grp.products.affine-group]] (the translations are the kernel of the multiplier), in the proof of [[grp.products.euclidean-group]] (the translations are the kernel of the linear part), in Proof A of [[grp.products.dihedral-as-semidirect]] for $D_\infty$, in Proof B of part 3 of [[grp.products.sn-as-semidirect]] ($V$ is the kernel of the action on pairings), and in Exercise 12. Where else: [[grp.homs.kernel-normal]]; [[grp.permutations.alternating-group]].

**[[tech.let-the-group-act]]: find a set for the group to act on, and read the question off the orbits, stabilisers or kernel.** Used in Proof B of part 3 of [[grp.products.sn-as-semidirect]] and in Exercise 12, with the three pairings. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.actions.coset-action]].

**[[tech.build-a-set-to-act-on]]: construct a set whose orbits or stabilisers are the objects wanted.** Used in Exercise 11(b), with the ordered pairs of different points. Where else: [[grp.actions.cauchy]], where the set is the tuples with product $e$; [[grp.permutations.k-transitive]].

**[[tech.identify-a-quotient-by-a-surjection]]: to show $G/N \cong H$, build a surjection $G \to H$ with kernel $N$.** Used in Proof B of part 3 of [[grp.products.sn-as-semidirect]] and in Exercise 12 for $S_4/V \cong S_3$. Where else: [[grp.homs.first-isomorphism]]; [[grp.products.direct-factor-quotient]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed a group in $S_n$ by a faithful action and compare orders.** Used in Exercise 10 for $\operatorname{Aff}(\mathbb{F}_3)$, $\operatorname{Aff}(\mathbb{F}_4)$ and $AGL_2(\mathbb{F}_2)$. Where else: [[grp.linear.eg-gl2-f2-is-s3]]; [[grp.sylow.simple-of-order-60]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion, or injectivity, between finite sets of the same size and let the count finish.** Used in Proof B of [[grp.products.dihedral-as-semidirect]] (an injective homomorphism between groups of order $2n$), in Proof B of [[grp.products.affine-group-classes]] (a class trapped in a set of its own size), and in Exercises 10 and 19. Where else: [[grp.products.semidirect-finite-criterion]]; [[grp.products.crt]].

**[[tech.act-by-conjugation-on-elements]]: the class of an element is an orbit, and its centraliser the stabiliser.** Used in Proof B of [[grp.products.affine-group-classes]], where each centraliser is found and the class size is its index. Where else: [[grp.actions.class-equation]]; [[grp.pgroups.centre-nontrivial]].

**[[tech.act-by-conjugation-on-subgroups]]: a subgroup has as many conjugates as the index of its normaliser.** Used in the second solution of Exercise 19, to find the order of the normaliser of a subgroup of order $p$ in $S_p$. Where else: [[grp.sylow.counting]]; [[grp.actions.orbit-stabiliser]], Exercise 9 there.

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation gives a homomorphism into $\operatorname{Aut}(N)$, and what is known about $\operatorname{Aut}(N)$ limits the rest of the group.** Used in Proof B of [[grp.products.point-stabiliser-normal-complement]] (a group of order at least $5$ has too few automorphisms), in the first solution of Exercise 19 and in Exercise 21. Where else: [[grp.homs.n-over-c]]; [[grp.products.unique-nontrivial-action-of-prime]].

**[[tech.frattini-argument]]: when a subgroup $K$ carries a point to every point, correct any element by an element of $K$ so that it fixes the point; then $G = K G_x$.** Used in Exercise 20(a) and step 1 of Exercise 21, and read backwards in Proof B of [[grp.products.point-stabiliser-normal-complement]]. Where else: [[grp.sylow.frattini-argument]]; [[grp.permutations.regular-normal-subgroup]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup of $N$ defined without choices is carried to itself by every automorphism of $N$.** Used in step 4 of Exercise 21, with the centre of $K$. Where else: [[grp.homs.characteristic-in-normal]]; [[grp.pgroups.normal-meets-centre]].

**[[tech.distinguish-by-an-invariant]]: show two groups are not isomorphic by computing something an isomorphism preserves.** Used in part 2 of [[grp.products.sn-as-semidirect]] (the centre), in the false statements [[grp.products.false-d2n-is-dn-times-c2]] and [[grp.products.false-inverting-element-gives-dihedral]] (the centre; the number of elements of order $2$), and in Exercises 6(a) and 8. Where else: [[grp.classification.order-12-five-distinct]]; [[grp.homs.isomorphism-invariants]].

**[[tech.work-in-a-quotient]]: pass to $G/N$ so that what lies in $N$ becomes invisible.** Used in Exercise 16(c), where the composite of two rotations is first computed modulo translations. Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.products.semidirect-unique-factorisation]], part 3.

**[[tech.check-on-generators]]: a property that holds on a subgroup's worth of elements need only be checked on generators.** Used in Exercise 17 (the normaliser of $N$ contains $a$ and $c$) and, without the name, wherever an element is shown to be central by testing it against $r$ and $s$. Where else: [[grp.products.semidirect-centre.proof-test-on-two-kinds-of-generator]]; [[grp.homs.determined-on-generators]].

**[[tech.tabulate-and-guess]]: compute small cases, tabulate, conjecture.** Used in Exercises 5 and 20. Where else: [[grp.products.count-semidirect-products]]; Exercise 20 of [[lesson.grp.products.complements-and-splitting]].

## Connections

*Inside this lesson.* The dihedral groups are the generalised dihedral groups of cyclic groups, and every generalised dihedral group is a semidirect product by a group of order $2$ ([[grp.products.semidirect-product]]). The affine groups and the Euclidean groups are built in the same way: the translations are normal, the stabiliser of the origin is a complement, and the complement acts on the translations as it acts on the space. $E(n)$ is a subgroup of $AGL_n(\mathbb{R})$, and $E(1) = \operatorname{Dih}(\mathbb{R})$ joins the affine and the dihedral families. The decomposition $S_4 = V \rtimes S_3$ is the affine decomposition of $AGL_2(\mathbb{F}_2)$ (Exercise 10), and $S_n = A_n \rtimes C_2$ is of the same kind as $D_n = C_n \rtimes C_2$: a subgroup of index $2$ with a complement generated by an element of order $2$.

*What the results use.* Everything rests on the recognition theorem and the finite criterion of the lesson before last ([[grp.products.internal-semidirect-product]], [[grp.products.semidirect-finite-criterion]]). The data sheet of $D_n$ in the cluster on standard groups ([[grp.zoo.dn]]) supplies the order $2n$ and the action on labels; in return this lesson explains the normal form on that sheet. The case $n \ge 5$ of [[grp.products.point-stabiliser-normal-complement]] uses the list of normal subgroups of $S_n$ in Proof A, and nothing of the kind in Proof B.

*The same statements elsewhere.* Three statements of this lesson are also units of other clusters, written there from another side: the affine groups are [[grp.linear.affine-group]]; the decomposition of plane isometries is [[grp.linear.euclidean-group-decomposition]], which the theorem here extends to $\mathbb{R}^n$; and part 3 of the theorem on symmetric groups is [[grp.permutations.s4-modulo-v4]]. Proof B on point stabilisers is the special case for $S_n$ of the planned [[grp.permutations.regular-normal-subgroup]].

*What uses them.* The next lesson takes the affine maps of $\mathbb{Z}/n$ and of a general group as the holomorph ([[grp.products.holomorph]], [[grp.products.holomorph-of-cyclic]]). The non-abelian groups of order $pq$ are found inside affine groups ([[grp.products.order-pq-inside-affine-group]]). The mixed sheet returns to the direct decompositions of $D_n$ and $S_n$ ([[grp.products.dihedral-direct-decomposition]], [[grp.products.sn-indecomposable]]).

*Easily confused.* A semidirect product is not a direct product: $D_n \not\cong C_n \times C_2$ and $S_n \not\cong A_n \times C_2$ for $n \ge 3$. A factorisation $G = KH$ with $K \cap H$ trivial is not a semidirect product unless one factor is normal: the subgroup generated by an $n$-cycle and the point stabiliser in $S_n$, for $n \ge 4$ ([[grp.products.false-exact-factorisation-is-semidirect]] works out $n = 4$). An element that inverts a cyclic normal subgroup of index $2$ gives a dihedral group only if it has order $2$ ([[grp.products.false-inverting-element-gives-dihedral]]). And the fixed-point statement for affine maps of a line belongs to fields and to dimension one: it fails over $\mathbb{Z}/4$ and for glide reflections.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the product decompositions, Euclidean linearity argument, and normal-complement proofs. [SageMath checks](../../audit/cas/sage/products-10.py) independently enumerate dihedral and affine examples, point-stabiliser complements, and the distance-preserving permutations in the finite geometric examples.

**Script.** `checks/semidirect_families.py` (plain Python, standard library only) builds each group by brute force and asserts the following.

Units marked `script`, all of whose concrete claims it asserts:

- the pair: the composition rule on $\mathbb{Z}/5$, the fixed points (including the table of reflections and the fixed point $4$ of $x \mapsto 2x + 1$), the conjugation formulas, the orders of the ten and of the twenty maps, and that the translations are normal;
- [[grp.products.eg-dihedral-element-orders]]: the table for $D_4$, $D_5$, $D_6$, and the fixed corners of the reflections of the square;
- [[grp.products.eg-generalised-dihedral-small]]: the five groups, the centres, and the explicit isomorphism $\operatorname{Dih}(C_4 \times C_2) \to \operatorname{Dih}(C_4) \times C_2$;
- [[grp.products.eg-affine-group-of-f5]]: class sizes, centre, derived subgroup, element orders, the subgroup of index $2$;
- [[grp.products.eg-affine-maps-of-z4]] and [[grp.products.false-affine-fixed-point-over-rings]]: the eight maps of $\mathbb{Z}/4$ as the symmetries of the square, the fixed points over $\mathbb{Z}/4$ and $\mathbb{Z}/8$, the order $32$;
- the witnesses of [[grp.products.false-dihedral-is-direct]], [[grp.products.false-sn-is-an-times-c2]], [[grp.products.false-generalised-dihedral-nonabelian]] and [[grp.products.false-inverting-element-gives-dihedral]];
- the answers to Exercises 1, 2, 8, 10, 12 and 13.

Four of these units also contain a general sentence that the script does not assert in general, each derived in the text from a theorem of this lesson: the rule $\operatorname{Dih}(A \times B) \cong \operatorname{Dih}(A) \times B$ at the end of [[grp.products.eg-generalised-dihedral-small]] (asserted only for $A = C_4$, $B = C_2$); the description of the maps of $\mathbb{Z}/n$ for general $n$ in [[grp.products.eg-affine-maps-of-z4]] (asserted for $n = 4, 8$); the count of elements of order $2$ in a general $D_n$ in [[grp.products.eg-dihedral-element-orders]] (asserted for $n = 3, \dots, 12$); and the two conjugation formulas for every $D_n$ at the end of Exercise 1 (asserted in $D_8$).

Instances only, which do not earn the mark `script` because the unit's claim is general:

- [[grp.products.dihedral-as-semidirect]] for $n = 3, \dots, 12$ and $n = 1, 2$; [[grp.products.generalised-dihedral]] for eleven groups $A$; [[grp.products.affine-group]]: composition against the matrix product for $q = 5, 7$ only, and the formula $(\dagger)$, the inverse and $f_{a,b} = t_b \circ f_{a,0}$ for $q = 2, 3, 4, 5, 7, 8, 9, 11$; [[grp.products.affine-group-classes]] with both proofs (fixed points, classes, centralisers, orders) for the same eight values of $q$; nothing is checked for $AGL_n$ beyond the order and the faithful action of $AGL_2(\mathbb{F}_2)$ in Exercise 10;
- [[grp.products.sn-as-semidirect]]: part 1 for $n = 2, \dots, 6$, part 3 in full, with both proofs (so part 3 is fully asserted, though the unit has no `script` mark because parts 1 and 2 are general);
- [[grp.products.point-stabiliser-normal-complement]] for $n = 1, \dots, 6$, and the steps of Proof B (the matching $\beta$ and the automorphisms) for $n = 3, 4$;
- [[grp.products.false-d2n-is-dn-times-c2]] for $n = 1, \dots, 8$;
- Exercise 3(c) and, for (a) and (b), a model of the rectangle and the rhombus inside $D_4$; Exercise 4 and Exercise 5 for $n = 3, \dots, 12$; Exercise 6; the witness of Exercise 7(b); Exercise 9 for $p = 3, 5, 7, 11$; Exercise 11 for the eight fields; Exercise 14 for $n = 3, 4, 5$; the formulas of Exercise 15 at sample values and the set $X$ on a finite window; the determinant in Exercise 16 at sample angles, in floating point; Exercise 17 for pairs of involutions in $S_4$, $S_5$, $S_6$; Exercise 18 for $n \le 10$, the eight fields and $S_2, \dots, S_5$; Exercise 19 for $p = 5, 7$; Exercise 20 for $S_n$ and $A_n$ with $3 \le n \le 6$; Exercise 21 for the affine groups of the eight fields.

Not touched by the script: [[grp.products.euclidean-group]] and its proof; [[grp.products.eg-isometries-of-the-line]]; the witness of [[grp.products.false-isometry-with-nontrivial-linear-part-has-fixed-point]] beyond sample points; Exercise 3(d); the proofs in Exercises 7(a), 16 and 21.

**Objections.** None yet: there has been no attack. Nothing is disputed.
