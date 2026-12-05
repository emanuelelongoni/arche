---
id: lesson.grp.products.homs-and-automorphisms-of-products
title: Homomorphisms of products, automorphisms and cancellation
cluster: grp.products
state: draft
assumes:
  - id: grp.products.direct-product
    reason: Every statement is about the direct product G x H, its projections p_1, p_2 and, for abelian groups, the additive notation A ⊕ B.
  - id: grp.products.product-universal-property
    reason: The proof of the theorem on maps between sums of abelian groups, Proof A of cancellation and the solution of Exercise 18 treat a homomorphism into a product as a tuple of homomorphisms into the factors.
  - id: x.grp.products.direct-product.10
    reason: Proof A of cancellation, fact (ii), and line C of Exercise 18 use the n-factor form of the universal property, which is part (a) of that exercise.
  - id: grp.products.factors-in-product
    reason: The proof of the theorem on maps out of a product uses that the inclusions are homomorphisms, that G x 1 and 1 x H commute elementwise and that (g, h) = (g, e)(e, h); the proof of the theorem on factorwise automorphisms uses the inclusions and the subgroups G x 1 and 1 x H; the solution of Exercise 13 uses that G x 1 and 1 x H are normal, commute elementwise and have product G x H.
  - id: grp.products.product-commutative-associative
    reason: The definition of a cancellable group uses that isomorphic factors give isomorphic products (part 4), that A x G is isomorphic to G x A (part 1) and that A x 1 is isomorphic to A (part 3); the proof that the three forms of cancellation agree uses part 4; Exercise 8 uses the swap (part 1); Proof B of cancellation reorders, regroups and replaces factors (parts 1, 2 and 4); the solutions of Exercises 6 and 21, and the remark on the hypotheses of the theorem on automorphisms of a power, regroup factors (parts 1 and 2).
  - id: grp.products.centre-of-product
    reason: The example of S_3 x C_2, the proof of part 3 of the theorem on automorphisms of a power and the remark on its hypotheses, and the solutions of Exercises 8 and 14 compute centres, centralisers and derived subgroups of a product factor by factor.
  - id: grp.products.internal-direct-product
    reason: The proof that the three forms of cancellation agree passes between internal and external products by both parts of the recognition theorem; the solution of Exercise 19 uses part 1 to pass from its internal decompositions to external products; the solution of Exercise 8(b) uses that two normal subgroups meeting only in the identity have a product with |M||N| elements.
  - id: grp.products.internal-product-of-many
    reason: Parts 2 and 3 of the proof of the theorem on automorphisms of a power (part 2 for the normality of each factor) and Proof B of cancellation treat G^n and products of several indecomposable factors as internal products of n normal subgroups, and Proof B passes from the internal decompositions of A and B to external products.
  - id: grp.products.direct-factor
    reason: The solution of Exercise 19 checks the three conditions of an internal direct product of two subgroups.
  - id: grp.products.direct-factor-quotient
    reason: The remark after the three forms of cancellation uses that a direct complement of K in W is isomorphic to W/K.
  - id: grp.products.direct-sum
    reason: The witness to the false statement on cancellation for infinite groups and Exercise 19 use the direct sum of countably many groups.
  - id: grp.products.infinite-direct-product
    reason: Part (d) of Exercise 19 repeats the construction in the product of countably many copies of C_2.
  - id: grp.products.crt
    reason: The solutions of Exercises 6 and 21 split cyclic groups of composite order into products of cyclic groups of coprime orders; the solution of Exercise 15 uses that C_m x C_n is cyclic when gcd(m, n) = 1.
  - id: grp.products.product-of-cyclics-cyclic-iff
    reason: The solution of Exercise 15 uses that a product of cyclic groups of pairwise coprime orders is cyclic.
  - id: grp.homs.homomorphism
    reason: Homomorphisms, kernels and images are used throughout; Hom(G, K) is the set of homomorphisms from G to K.
  - id: grp.homs.kernel-normal
    reason: The proof that homomorphism counts determine a finite group sorts homomorphisms by their kernels, which are normal subgroups.
  - id: grp.homs.first-isomorphism
    reason: The proof that homomorphism counts determine a finite group factors each homomorphism through the quotient by its kernel; the solution of Exercise 16 finds the order of an image.
  - id: grp.homs.automorphism-group
    reason: Aut(G) and its group structure under composition are used throughout.
  - id: grp.homs.determined-on-generators
    reason: Proof B on automorphisms of C_p^n, the proof of the theorem on automorphisms of a power and the solutions of Exercises 2(b), 3, 4, 9 and 12 fix a homomorphism by the images of generators.
  - id: grp.homs.homs-between-cyclic
    reason: The pair, the example on Hom(C_m x C_n, C_k) and the solution of Exercise 2 count homomorphisms between cyclic groups.
  - id: grp.homs.homs-from-cyclic
    reason: The solutions of Exercises 12 and 17 use that a homomorphism from C_n is the choice of an element x with x^n = e.
  - id: grp.homs.aut-of-cyclic
    reason: The solutions of Exercises 6 and 15 use that Aut(C_n) is isomorphic to the unit group of Z/n.
  - id: grp.homs.aut-of-v4
    reason: The example on permutations that are not automorphisms and the solution of Exercise 17 use that Aut(V_4) is S_3, acting on the three non-identity elements.
  - id: grp.homs.aut-of-s3
    reason: The example of S_3 x C_2 uses that Aut(S_3) is isomorphic to S_3, of order 6; the solution of Exercise 8 and the remark on the hypotheses of the theorem on automorphisms of a power use the order 6.
  - id: grp.homs.characteristic-subgroup
    reason: Exercise 14 asks which subgroups of a product are characteristic, and the false statement that automorphisms preserve the factors contrasts normal with characteristic; both use the definition.
  - id: grp.homs.centre-characteristic
    reason: The example of S_3 x C_2 and the solution of Exercise 14 use that every automorphism carries the centre onto itself.
  - id: grp.homs.simple-group
    reason: Part 2 of the theorem on automorphisms of a power and Exercise 13 are about non-abelian simple groups.
  - id: grp.homs.image-of-normal-subgroup
    reason: The solution of Exercise 13 uses that a surjective homomorphism carries normal subgroups to normal subgroups.
  - id: grp.cosets.centre
    reason: The theorem on central automorphisms is built from homomorphisms into Z(G).
  - id: grp.cosets.lagrange
    reason: Part 3 of the theorem on factorwise automorphisms and the solution of Exercise 14(c) use that the order of an element divides the order of the group; Step 2 of Proof B on automorphisms of C_p^n and the solutions of Exercises 4, 9(b), 10 and 12(a) use that the order of a subgroup divides the order of the group, in Proof B and Exercises 9(b), 10 and 12(a) in the form that a subgroup of a group of prime order p is trivial or everything.
  - id: grp.pgroups.elementary-abelian
    reason: Proof A on automorphisms of C_p^n identifies C_p^n with the vector space F_p^n; the identification is checked again there.
  - id: grp.linear.order-of-gl
    reason: Proof A on automorphisms of C_p^n ends by quoting the order of GL_n(F_p).
  - id: grp.classification.order-8
    reason: The example of C_4 x C_2 and the solution of Exercise 4 use that D_4 and Q_8 are the only non-abelian groups of order 8.
  - id: grp.series.indecomposable-group
    reason: Proof B of cancellation and part 3 of the theorem on automorphisms of a power use the definition of an indecomposable group.
  - id: grp.series.direct-decomposition-exists
    reason: Proof B of cancellation writes each finite group as a product of finitely many indecomposable groups.
  - id: grp.series.krull-remak-schmidt
    reason: Proof B of cancellation compares two decompositions into indecomposable factors.
  - id: grp.series.unique-decomposition-without-central-automorphisms
    reason: Part 3 of the theorem on automorphisms of a power is deduced from it.
  - id: grp.abelian.primary-decomposition
    reason: The solution of Exercise 15 writes a finite abelian group as the direct sum of its p-parts.
  - id: grp.abelian.finite-structure
    reason: The solution of Exercise 15 uses that a non-cyclic finite abelian p-group has two cyclic direct summands.
techniques: [tech.pin-down-a-map-by-generator-images, tech.count-by-successive-choices, tech.map-into-a-product-by-components, tech.induct-on-the-order, tech.compare-sizes-to-force-equality, tech.do-linear-algebra-over-fp, tech.show-normal-by-uniqueness, tech.trap-a-commutator-in-two-normal-subgroups, tech.distinguish-by-an-invariant, tech.argue-one-prime-at-a-time, tech.partition-and-compare-sizes, tech.test-against-infinite-groups]
connections:
  - from: grp.products.homs-out-of-product
    rel: contrasts-with
    to: grp.products.product-universal-property
    reason: Every pair of homomorphisms K -> G and K -> H gives a homomorphism into G x H, but a pair G -> K and H -> K gives a homomorphism out of G x H only when the two images commute elementwise; the false statement on maps out of a product is the witness.
  - from: grp.products.homs-from-sum-commuting-images
    rel: generalises
    to: grp.products.homs-out-of-product
    reason: For a family of two groups the direct sum is G x H, and the condition that the images of distinct members commute is the condition here.
  - from: grp.products.endomorphisms-as-matrices
    rel: uses
    to: grp.products.homs-out-of-product
    reason: A homomorphism out of A ⊕ B into an abelian group is a pair of homomorphisms with no condition, because images in an abelian group always commute; this gives the columns of the matrix.
  - from: grp.products.aut-of-elementary-abelian
    rel: uses
    to: grp.pgroups.elementary-abelian
    reason: An elementary abelian p-group is a vector space over F_p, so its automorphisms are the invertible linear maps.
  - from: grp.products.aut-of-elementary-abelian
    rel: illuminates
    to: grp.linear.order-of-gl
    reason: Proof B counts the automorphisms of C_p^n as the ordered generating n-tuples, and these are the ordered bases whose number is the order of GL_n(F_p).
  - from: grp.products.aut-of-product-factorwise
    rel: illuminates
    to: grp.homs.false-aut-of-product
    reason: It says exactly which automorphisms of G x H come from pairs, namely those keeping both factors, so every automorphism that moves a factor is a witness to that false statement.
  - from: grp.products.aut-of-product-factorwise
    rel: same-idea-as
    to: grp.products.aut-of-coprime-product
    reason: For coprime orders both see G x 1 as the set of elements whose order divides |G|, which every automorphism keeps.
  - from: grp.products.central-automorphisms-of-product
    rel: specialises
    to: grp.series.central-automorphism
    reason: The automorphism (g, h) -> (g f(h), h) is x -> x z(x) for the homomorphism z(g, h) = (f(h), e) from G x H into its centre.
  - from: grp.products.aut-of-power
    rel: illuminates
    to: grp.products.wreath-product
    reason: The automorphisms of G^n that permute the coordinates and apply an automorphism of G in each form a copy of the wreath product of Aut(G) by S_n, of order |Aut(G)|^n n!.
  - from: grp.products.cancellation
    rel: uses
    to: grp.products.hom-counts-determine-group
    reason: Proof A divides the counts of homomorphisms into A x G by the counts into G and then concludes A ≅ B from equal counts.
  - from: grp.products.cancellation.proof-unique-indecomposable-factors
    rel: uses
    to: grp.series.krull-remak-schmidt
    reason: The two lists of indecomposable factors of A x G and of B x H agree up to isomorphism and order by that theorem, and removing the factors of G leaves those of A and B.
  - from: grp.series.cancellation-and-roots
    rel: generalises
    to: grp.products.cancellation
    reason: That theorem assumes only the chain conditions on normal subgroups, which every finite group satisfies.
  - from: grp.products.false-cancellation-for-infinite-groups
    rel: same-idea-as
    to: grp.series.false-cancellation-in-all-groups
    reason: Both rest on Z x K being isomorphic to K for the direct sum K of countably many copies of Z, so that a factor is absorbed.
checks:
  scripts: [checks/homs_and_automorphisms.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 21 changed units, the units with an error or gap in round 1, and the assumes list"}
---

# Homomorphisms of products, automorphisms and cancellation

Throughout, $G$, $H$, $K$ are groups with identity $e$, and $G \times H$ is their direct product with projections $p_1, p_2$ and inclusions $\iota_1(g) = (g, e)$, $\iota_2(h) = (e, h)$ ([[grp.products.direct-product]], [[grp.products.factors-in-product]]). We write $G \times 1 = \iota_1(G)$ and $1 \times H = \iota_2(H)$. $\operatorname{Hom}(G, K)$ is the set of homomorphisms from $G$ to $K$. Abelian groups are written additively when that is said, with $A \oplus B$ for their product. For a prime $p$, $\mathbb{F}_p$ is the field $\mathbb{Z}/p$, and $C_p^n$ is the product of $n$ copies of $C_p$.

## Two cases first

<!-- unit: kind=pair id=grp.products.pair-klein-and-c2-c3 check=attacked,script -->
**Two automorphism groups, written as arrays.**

*Case 1: $C_2 \times C_2$.* Write the group additively: its elements are the pairs $(x, y)$ with $x, y \in \lbrace 0, 1 \rbrace$, added modulo $2$. Put $e_1 = (1, 0)$ and $e_2 = (0, 1)$. Every element is $x e_1 + y e_2$, so a homomorphism $\varphi$ from the group to itself is fixed by $\varphi(e_1)$ and $\varphi(e_2)$: $\varphi(x, y) = x \varphi(e_1) + y \varphi(e_2)$. Conversely every choice of $\varphi(e_1)$ and $\varphi(e_2)$ gives a homomorphism by this formula, since the group is abelian and every element added to itself gives $0$. Record $\varphi$ as the array whose first column is $\varphi(e_1)$ and whose second column is $\varphi(e_2)$. The map $\varphi$ is bijective exactly when $\varphi(e_1)$ and $\varphi(e_2)$ are non-zero and different: then $\varphi(e_1)$, $\varphi(e_2)$ and $\varphi(e_1) + \varphi(e_2)$ are the three non-zero elements, so $\varphi$ is onto, and a map from a set of four elements onto itself is bijective; if instead one image is $0$ or the two are equal, the image has at most two elements. So there are $3 \times 2 = 6$ automorphisms, with arrays

$$\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \quad \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \quad \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \quad \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}, \quad \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} .$$

These are exactly the $2 \times 2$ matrices over $\mathbb{F}_2$ with determinant $1$. Only the first has both off-diagonal entries equal to $0$. The second exchanges the two factors $C_2 \times 0$ and $0 \times C_2$; the third fixes $e_1$ and sends $e_2$ to $(1, 1)$, so it carries the factor $0 \times C_2$ onto the diagonal subgroup. Five of the six automorphisms move at least one factor.

*Case 2: $C_2 \times C_3$.* Write the elements as pairs $(x, y)$ with $x$ modulo $2$ and $y$ modulo $3$. An automorphism preserves the order of every element. The only element of order $2$ is $(1, 0)$, and the elements of order $3$ are $(0, 1)$ and $(0, 2)$. So an automorphism $\varphi$ has $\varphi(1, 0) = (1, 0)$ and $\varphi(0, 1) \in \lbrace (0, 1), (0, 2) \rbrace$, and these two images fix $\varphi$ because $(1, 0)$ and $(0, 1)$ generate the group. Both choices give automorphisms: the identity and $(x, y) \mapsto (x, -y)$. Written as arrays in the same way, with the first column the image of $(1, 0)$ and the second the image of $(0, 1)$, they are

$$\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \qquad \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} ,$$

and both carry each factor onto itself.

**Prompt.** In both cases an automorphism was recorded as a $2 \times 2$ array. What kind of object is each entry of the array: from where to where does it go? Why could five automorphisms in Case 1 move a factor, and none in Case 2?

<details>
<summary>What the two cases share</summary>

Each entry is a homomorphism between factors. The entry in row $i$ and column $j$ records the $i$-th coordinate of the image of the $j$-th generator, which is the homomorphism "include the $j$-th factor, apply $\varphi$, project to the $i$-th factor". So the diagonal entries go from a factor to itself and the two other entries go from one factor to the other.

In Case 1 every entry is a homomorphism $C_2 \to C_2$, of which there are two, and the arrays that give automorphisms are the invertible matrices over $\mathbb{F}_2$. In Case 2 the off-diagonal entries are homomorphisms $C_3 \to C_2$ and $C_2 \to C_3$, and each of these is trivial, since the image of an element has order dividing both $2$ and $3$ ([[grp.homs.homs-between-cyclic]]). So every array is diagonal, every automorphism keeps both factors, and the automorphism group is $\operatorname{Aut}(C_2) \times \operatorname{Aut}(C_3) \cong C_2$.

The general statements are [[grp.products.endomorphisms-as-matrices]] (every homomorphism between products of abelian groups is such an array) and [[grp.products.aut-of-product-factorwise]] (the automorphisms keeping both factors are the pairs of automorphisms of the factors).

</details>

## Statements

<!-- unit: kind=theorem id=grp.products.homs-out-of-product check=attacked -->
**Theorem (maps out of a product).** Let $G$, $H$ and $K$ be groups.

1. If $\varphi : G \times H \to K$ is a homomorphism, then $\alpha = \varphi \circ \iota_1 : G \to K$ and $\beta = \varphi \circ \iota_2 : H \to K$ are homomorphisms whose images commute elementwise, that is, $\alpha(g) \beta(h) = \beta(h) \alpha(g)$ for all $g \in G$ and $h \in H$, and $\varphi(g, h) = \alpha(g) \beta(h)$.
2. Conversely, if $\alpha : G \to K$ and $\beta : H \to K$ are homomorphisms whose images commute elementwise, then $\varphi(g, h) = \alpha(g) \beta(h)$ defines a homomorphism $G \times H \to K$, and it is the only homomorphism with $\varphi \circ \iota_1 = \alpha$ and $\varphi \circ \iota_2 = \beta$.

So $\varphi \mapsto (\varphi \circ \iota_1, \varphi \circ \iota_2)$ is a bijection from $\operatorname{Hom}(G \times H, K)$ onto the set of pairs $(\alpha, \beta)$ in $\operatorname{Hom}(G, K) \times \operatorname{Hom}(H, K)$ with elementwise commuting images. When $K$ is abelian every pair qualifies, and $\operatorname{Hom}(G \times H, K)$ is in bijection with $\operatorname{Hom}(G, K) \times \operatorname{Hom}(H, K)$.

Maps *into* a product correspond to all pairs of maps ([[grp.products.product-universal-property]]); maps *out of* a product need the condition on images, and [[grp.products.false-homs-out-are-pairs]] shows that it cannot be dropped.

<!-- unit: kind=theorem id=grp.products.endomorphisms-as-matrices check=attacked -->
**Theorem (maps between sums of abelian groups are matrices).** Let $A$, $B$, $C$, $D$ be abelian groups, written additively. For abelian groups $X$ and $Y$, $\operatorname{Hom}(X, Y)$ is an abelian group under $(f + g)(x) = f(x) + g(x)$: the sum is a homomorphism because $Y$ is abelian, $(f + g)(x + x') = f(x) + f(x') + g(x) + g(x') = (f + g)(x) + (f + g)(x')$, and the group laws hold because they hold in $Y$ at each $x$, with the zero map as identity and $x \mapsto -f(x)$ as the inverse of $f$.

1. Given homomorphisms $f_{11} : A \to C$, $f_{12} : B \to C$, $f_{21} : A \to D$ and $f_{22} : B \to D$, the rule

$$\varphi(a, b) = \big( f_{11}(a) + f_{12}(b),\ f_{21}(a) + f_{22}(b) \big)$$

defines a homomorphism $\varphi : A \oplus B \to C \oplus D$. Every homomorphism $A \oplus B \to C \oplus D$ arises in this way from exactly one array, namely $f_{ij} = q_i \circ \varphi \circ \iota_j$, where $\iota_1, \iota_2$ are the inclusions of $A$ and $B$ into $A \oplus B$ and $q_1, q_2$ are the projections of $C \oplus D$. We write $\varphi = \begin{pmatrix} f_{11} & f_{12} \\ f_{21} & f_{22} \end{pmatrix}$.

2. Composition is matrix multiplication. Let $E$ and $F$ also be abelian groups. If $\psi : C \oplus D \to E \oplus F$ has array $(g_{ij})$, then $\psi \circ \varphi$ has array with entries

$$(\psi \circ \varphi)_{ik} = g_{i1} \circ f_{1k} + g_{i2} \circ f_{2k} ,$$

where composition plays the part of multiplication and the sum of homomorphisms the part of addition.

3. In particular the endomorphisms of $A \oplus B$ are the arrays with $f_{11} \in \operatorname{Hom}(A, A)$, $f_{12} \in \operatorname{Hom}(B, A)$, $f_{21} \in \operatorname{Hom}(A, B)$ and $f_{22} \in \operatorname{Hom}(B, B)$, composed as matrices; the identity is $\begin{pmatrix} \mathrm{id}_A & 0 \\ 0 & \mathrm{id}_B \end{pmatrix}$; and the automorphisms of $A \oplus B$ are the arrays that have an inverse array.

The hypothesis that the groups are abelian is used twice: to add homomorphisms, and to know that the images of $A$ and $B$ commute so that the hypothesis of part 2 of [[grp.products.homs-out-of-product]], that the images commute elementwise, always holds.

<!-- unit: kind=theorem id=grp.products.aut-of-elementary-abelian check=attacked -->
**Theorem (automorphisms of $C_p^n$).** Let $p$ be prime and $n \ge 1$. Write $C_p^n$ additively as $V = (\mathbb{Z}/p)^n$, with $e_k$ the element whose $k$-th entry is $1$ and whose other entries are $0$.

1. The homomorphisms $V \to V$ are exactly the $\mathbb{F}_p$-linear maps of the vector space $\mathbb{F}_p^n$, and sending an automorphism to its matrix with respect to $e_1, \dots, e_n$ is an isomorphism $\operatorname{Aut}(C_p^n) \to GL_n(\mathbb{F}_p)$.
2. $|\operatorname{Aut}(C_p^n)| = (p^n - 1)(p^n - p)(p^n - p^2) \cdots (p^n - p^{n-1})$.
3. An $n$-tuple $(v_1, \dots, v_n)$ of elements of $V$ is $(\varphi(e_1), \dots, \varphi(e_n))$ for some automorphism $\varphi$ if and only if $v_k \notin \langle v_1, \dots, v_{k-1} \rangle$ for each $k = 1, \dots, n$ (for $k = 1$ the condition is $v_1 \ne 0$); and then $\varphi$ is unique.

<!-- unit: kind=theorem id=grp.products.aut-of-product-factorwise check=attacked -->
**Theorem (automorphisms that keep both factors).** Let $G$ and $H$ be groups.

1. For $\alpha \in \operatorname{Aut}(G)$ and $\beta \in \operatorname{Aut}(H)$, the map $\alpha \times \beta : (g, h) \mapsto (\alpha(g), \beta(h))$ is an automorphism of $G \times H$, and $(\alpha, \beta) \mapsto \alpha \times \beta$ is an injective homomorphism $\operatorname{Aut}(G) \times \operatorname{Aut}(H) \to \operatorname{Aut}(G \times H)$.
2. Its image is exactly the set of automorphisms $\varphi$ of $G \times H$ with $\varphi(G \times 1) \subseteq G \times 1$ and $\varphi(1 \times H) \subseteq 1 \times H$; for these, both inclusions are equalities.
3. If $G$ and $H$ are finite of coprime orders, then every automorphism of $G \times H$ satisfies the condition in 2, so $\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$. This is also part of [[grp.products.aut-of-coprime-product]].

Without the condition in 3 the image in 2 can be a proper subgroup: [[grp.homs.false-aut-of-product]] and [[grp.products.false-automorphisms-preserve-factors]].

<!-- unit: kind=theorem id=grp.products.central-automorphisms-of-product check=attacked -->
**Theorem (central automorphisms of a product).** Let $f : H \to Z(G)$ be a homomorphism into the centre of $G$. Then

$$\varphi_f(g, h) = (g\, f(h),\ h)$$

is an automorphism of $G \times H$. The set $\operatorname{Hom}(H, Z(G))$ is an abelian group under $(f f')(h) = f(h) f'(h)$, and $f \mapsto \varphi_f$ is an injective homomorphism $\operatorname{Hom}(H, Z(G)) \to \operatorname{Aut}(G \times H)$. Each $\varphi_f$ is the identity on $G \times 1$ and carries $1 \times H$ onto the graph $\lbrace (f(h), h) : h \in H \rbrace$; so $\varphi_f$ lies in the image of $\operatorname{Aut}(G) \times \operatorname{Aut}(H)$ only when $f$ is trivial. In the same way each homomorphism $k : G \to Z(H)$ gives the automorphism $(g, h) \mapsto (g,\ k(g)\, h)$.

<!-- unit: kind=theorem id=grp.products.aut-of-power check=attacked -->
**Theorem (automorphisms of a direct power).** Let $G$ be a group, $n \ge 1$, and $G^n = G \times \dots \times G$ with $n$ factors. Write $G_i$ for the set of tuples whose entries other than the $i$-th are $e$, and $\iota_i : G \to G_i$ for the inclusion into the $i$-th place.

1. For $\alpha_1, \dots, \alpha_n \in \operatorname{Aut}(G)$ and $\sigma \in S_n$ the map

$$\Phi(\alpha; \sigma) : (g_1, \dots, g_n) \mapsto \big( \alpha_1(g_{\sigma^{-1}(1)}),\ \dots,\ \alpha_n(g_{\sigma^{-1}(n)}) \big)$$

is an automorphism of $G^n$ that carries $G_j$ onto $G_{\sigma(j)}$. These automorphisms form a subgroup of $\operatorname{Aut}(G^n)$, with $\Phi(\alpha; \sigma) \circ \Phi(\beta; \tau) = \Phi(\gamma; \sigma\tau)$ where $\gamma_i = \alpha_i \circ \beta_{\sigma^{-1}(i)}$. If $G$ is non-trivial, different data $(\alpha; \sigma)$ give different maps, and for finite non-trivial $G$ the subgroup has order $|\operatorname{Aut}(G)|^n \, n!$. (The multiplication rule is that of the wreath product of $\operatorname{Aut}(G)$ by $S_n$, defined in [[grp.products.wreath-product]]; no argument in this lesson uses it.)
2. If $G$ is a non-abelian simple group, every automorphism of $G^n$ is one of these.
3. More generally, every automorphism of $G^n$ is one of these if $G$ is finite, $Z(G) = 1$, and $G$ is not the internal direct product of two non-trivial normal subgroups. This part is deduced from [[grp.series.unique-decomposition-without-central-automorphisms]] of a later cluster.

The hypotheses of 2 and 3 cannot be dropped. For $G = C_2$ and $n = 2$ the subgroup of part 1 has order $1^2 \cdot 2! = 2$, while $\operatorname{Aut}(C_2 \times C_2)$ has order $6$ (Case 1 of the pair); $C_2$ is finite and indecomposable but abelian, with $Z(C_2) \ne 1$, so neither "non-abelian" in 2 nor "$Z(G) = 1$" in 3 can be dropped. Nor can indecomposability in 3. Take $G = S_3 \times S_3$, which is finite with trivial centre ([[grp.products.centre-of-product]]) but decomposable, and $n = 2$. By Exercise 8, $|\operatorname{Aut}(G)| = 72$, so the subgroup of part 1 has order $72^2 \cdot 2 = 10368$. But $G^2 \cong S_3^4$ by regrouping factors ([[grp.products.product-commutative-associative]], part 2), and part 3 applies to $S_3$, which is finite, centreless and not a product of two non-trivial normal subgroups (its normal subgroups are $1$, $A_3$ and $S_3$); so $|\operatorname{Aut}(G^2)| = 6^4 \cdot 4! = 31104$, using $|\operatorname{Aut}(S_3)| = 6$ ([[grp.homs.aut-of-s3]]), and part 1 misses most automorphisms of $G^2$.

<!-- unit: kind=definition id=grp.products.cancellable check=attacked -->
**Definition (cancellable group).** A group $G$ is *cancellable in direct products*, or *cancellable* for short, if for all groups $A$, $B$ and $H$ with $H \cong G$,

$$A \times G \cong B \times H \quad \text{implies} \quad A \cong B .$$

A finite group $G$ is *cancellable among finite groups* if this implication holds whenever $A$ and $B$ are finite.

Since $B \times H \cong B \times G$ whenever $H \cong G$ ([[grp.products.product-commutative-associative]], part 4), $G$ is cancellable exactly when $A \times G \cong B \times G$ always implies $A \cong B$, and whether $G$ is cancellable depends only on the isomorphism class of $G$. Since $A \times G \cong G \times A$ (part 1 of the same theorem), it makes no difference on which side $G$ stands. The trivial group is cancellable, since $A \times 1 \cong A$ (part 3). This lesson proves only the weaker property for finite groups ([[grp.products.cancellation]]) and shows that some infinite groups are not cancellable ([[grp.products.false-cancellation-for-infinite-groups]]).

<!-- unit: kind=theorem id=grp.products.cancellation-forms-equivalent check=attacked -->
**Theorem (three forms of cancellation).** For a group $G$ the following are equivalent.

- (a) *External form.* $G$ is cancellable: whenever $A \times G \cong B \times H$ and $H \cong G$, then $A \cong B$.
- (b) *Internal form, two groups.* Whenever $W$ is the internal direct product of subgroups $A$ and $G_1$, and $W'$ is the internal direct product of subgroups $B$ and $H_1$, with $G_1 \cong G \cong H_1$ and $W \cong W'$, then $A \cong B$.
- (c) *Internal form, one group.* Whenever one group $W$ is the internal direct product of $A$ and $G_1$ and also the internal direct product of $B$ and $H_1$, with $G_1 \cong G \cong H_1$, then $A \cong B$.

For a finite group $G$, the same three statements with every group finite (in (a): $A$ and $B$ finite; in (b) and (c): $W$ and $W'$ finite) are also equivalent; the first of them says that $G$ is cancellable among finite groups.

In (c), if $G_1 = H_1$ as subgroups, then $A \cong W/G_1 = W/H_1 \cong B$ by [[grp.products.direct-factor-quotient]], for every group $W$. So (c) has content only when $G_1$ and $H_1$ are different subgroups of $W$.

<!-- unit: kind=theorem id=grp.products.hom-counts-determine-group check=attacked -->
**Theorem (homomorphism counts determine a finite group).** For finite groups $L$ and $T$ write $\hom(L, T)$ for the number of homomorphisms $L \to T$ and $\operatorname{inj}(L, T)$ for the number of injective ones. Let $G$ and $H$ be finite groups such that

$$\hom(L, G) = \hom(L, H) \quad \text{for every finite group } L .$$

Then $G \cong H$. It is enough to know the equality for every $L$ with $|L| \le \max(|G|, |H|)$.

<!-- unit: kind=theorem id=grp.products.cancellation check=attacked -->
**Theorem (cancellation and roots for finite groups).** Let $A$, $B$, $G$, $H$ be finite groups.

1. If $A \times G \cong B \times H$ and $G \cong H$, then $A \cong B$. So every finite group is cancellable among finite groups, and by [[grp.products.cancellation-forms-equivalent]] the internal forms (b) and (c) hold whenever all the groups in them are finite.
2. If $n \ge 1$ and $A^n \cong B^n$, then $A \cong B$.

Proof B below uses that all four groups are finite. Proof A uses less: that $A$ and $B$ are finite, and that $G$ and $H$ receive only finitely many homomorphisms from each finite group, which holds for some infinite groups, such as $\mathbb{Z}$. The conclusion of part 1 can fail when $G$ is infinite: in Exercise 19, $C_2 \times W \cong W \cong 1 \times W$ for an infinite group $W$, with $A = C_2$ and $B = 1$ finite and only $G = H = W$ infinite; and [[grp.products.false-cancellation-for-infinite-groups]] gives a witness with $A$ infinite as well. Whether a finite $G$ is cancellable in the full sense of [[grp.products.cancellable]], with $A$ and $B$ allowed to be infinite, is a different question, which neither proof below reaches. It is not an open question: the answer, yes for every finite $G$, is attributed to R. Hirshon (*On cancellation in groups*, American Mathematical Monthly 76, 1969), by a harder argument that is not given, or checked, here.

## Proofs

<!-- unit: kind=proof id=grp.products.homs-out-of-product.proof-restrict-to-factors of=grp.products.homs-out-of-product check=attacked -->
**Proof of the theorem on maps out of a product.**

*Idea.* Restrict $\varphi$ to the two factors. The restrictions have commuting images because the factors commute. Conversely, the product $\alpha(g)\beta(h)$ respects multiplication exactly when $\beta(h)$ can be moved past $\alpha(g')$.

*Part 1.* The inclusions $\iota_1$ and $\iota_2$ are homomorphisms ([[grp.products.factors-in-product]]), so $\alpha$ and $\beta$ are homomorphisms, being composites of homomorphisms. For $g \in G$ and $h \in H$, the elements $(g, e)$ and $(e, h)$ commute and their product is $(g, h)$. Applying $\varphi$ to $(g, e)(e, h) = (g, h) = (e, h)(g, e)$ gives

$$\alpha(g) \beta(h) = \varphi(g, h) = \beta(h) \alpha(g) .$$

*Part 2.* Let $(g, h), (g', h') \in G \times H$. Then

$$\varphi\big( (g, h)(g', h') \big) = \alpha(g g') \beta(h h') = \alpha(g) \alpha(g') \beta(h) \beta(h') ,$$

because $\alpha$ and $\beta$ are homomorphisms, while

$$\varphi(g, h) \varphi(g', h') = \alpha(g) \beta(h) \alpha(g') \beta(h') .$$

The two agree because $\beta(h) \alpha(g') = \alpha(g') \beta(h)$ by hypothesis. So $\varphi$ is a homomorphism. Also $\varphi(\iota_1(g)) = \alpha(g) \beta(e) = \alpha(g)$ and $\varphi(\iota_2(h)) = \beta(h)$. If $\varphi'$ is any homomorphism with $\varphi' \circ \iota_1 = \alpha$ and $\varphi' \circ \iota_2 = \beta$, then $\varphi'(g, h) = \varphi'(g, e) \varphi'(e, h) = \alpha(g) \beta(h) = \varphi(g, h)$.

*The bijection.* Part 1 says that $\varphi \mapsto (\varphi \circ \iota_1, \varphi \circ \iota_2)$ lands in the set of pairs with commuting images and that $\varphi$ is recovered from the pair, so the map is injective; part 2 says every such pair is reached. If $K$ is abelian, any two of its elements commute, so every pair qualifies. $\blacksquare$

*Uses.* [[grp.products.factors-in-product]], [[grp.homs.homomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.endomorphisms-as-matrices.proof-both-universal-properties of=grp.products.endomorphisms-as-matrices check=attacked -->
**Proof that maps between sums are matrices.**

*Idea.* A homomorphism into $C \oplus D$ is a pair of homomorphisms into $C$ and into $D$ (the universal property of the product). A homomorphism out of $A \oplus B$ into an abelian group is a pair of homomorphisms out of $A$ and out of $B$ (the theorem on maps out of a product, with nothing to check). Doing both at once gives four homomorphisms.

*Part 1.* Let $\varphi : A \oplus B \to C \oplus D$ be a homomorphism. By [[grp.products.product-universal-property]], $\varphi$ is determined by the two homomorphisms $q_1 \circ \varphi : A \oplus B \to C$ and $q_2 \circ \varphi : A \oplus B \to D$, and $\varphi(x) = (q_1 \varphi(x), q_2 \varphi(x))$. Since $C$ is abelian, part 1 of [[grp.products.homs-out-of-product]] gives $q_1 \varphi(a, b) = f_{11}(a) + f_{12}(b)$ with $f_{11} = q_1 \circ \varphi \circ \iota_1$ and $f_{12} = q_1 \circ \varphi \circ \iota_2$; likewise $q_2 \varphi(a, b) = f_{21}(a) + f_{22}(b)$. So $\varphi$ is given by the formula, with $f_{ij} = q_i \circ \varphi \circ \iota_j$. This also shows the array is unique, since it is recovered from $\varphi$.

Conversely, let four homomorphisms $f_{ij}$ be given. Since $C$ is abelian, part 2 of [[grp.products.homs-out-of-product]] makes $(a, b) \mapsto f_{11}(a) + f_{12}(b)$ a homomorphism $A \oplus B \to C$, and likewise $(a, b) \mapsto f_{21}(a) + f_{22}(b)$ is a homomorphism into $D$. By [[grp.products.product-universal-property]] the pair of them is a homomorphism into $C \oplus D$, and that pair is $\varphi$.

*Part 2.* Let $(a, b) \in A \oplus B$ and write $\varphi(a, b) = (c, d)$ with $c = f_{11}(a) + f_{12}(b)$ and $d = f_{21}(a) + f_{22}(b)$. The first coordinate of $\psi(c, d)$ is

$$g_{11}(c) + g_{12}(d) = g_{11} f_{11}(a) + g_{11} f_{12}(b) + g_{12} f_{21}(a) + g_{12} f_{22}(b) ,$$

because $g_{11}$ and $g_{12}$ are homomorphisms of additive groups. Regrouping, it is $(g_{11} f_{11} + g_{12} f_{21})(a) + (g_{11} f_{12} + g_{12} f_{22})(b)$. By the uniqueness in part 1, applied to the homomorphism $\psi \circ \varphi : A \oplus B \to E \oplus F$ (part 1 holds for any four abelian groups in place of $A$, $B$, $C$, $D$), the first row of the array of $\psi \circ \varphi$ is $g_{11} f_{11} + g_{12} f_{21}$ and $g_{11} f_{12} + g_{12} f_{22}$. The second row is found in the same way from the second coordinate.

*Part 3.* Take $C = A$ and $D = B$. The identity map has $q_i \circ \mathrm{id} \circ \iota_j$ equal to the identity of the factor when $i = j$ and to the zero map when $i \ne j$. A homomorphism is an automorphism exactly when it has a two-sided inverse homomorphism, and by part 2 this means that its array has a two-sided inverse array. $\blacksquare$

*Uses.* [[grp.products.product-universal-property]], [[grp.products.homs-out-of-product]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.aut-of-elementary-abelian.proof-additive-maps-are-linear of=grp.products.aut-of-elementary-abelian check=attacked -->
**Proof A of the theorem on $\operatorname{Aut}(C_p^n)$: additive maps are linear.**

*Idea.* In $\mathbb{F}_p^n$, multiplying by a scalar is adding a vector to itself a number of times. A map that respects addition therefore respects scalars, so the group automorphisms are the invertible linear maps, and linear algebra does the rest.

*Part 1.* For $k \in \lbrace 0, 1, \dots, p - 1 \rbrace$, representing an element of $\mathbb{F}_p$, and $v \in V$, the scalar multiple $kv$ (multiply every entry by $k$ modulo $p$) equals the sum $v + v + \dots + v$ of $k$ copies of $v$, since both have $i$-th entry $k v_i$ modulo $p$. Let $f : V \to V$ be a homomorphism. Then $f(kv) = f(v + \dots + v) = f(v) + \dots + f(v) = k f(v)$, and $f(v + w) = f(v) + f(w)$; so $f$ is linear. Conversely a linear map respects addition, so it is a homomorphism. This is the identification of [[grp.pgroups.elementary-abelian]]. So the endomorphisms of $C_p^n$ are the linear maps and its automorphisms are the bijective linear maps. Sending a linear map to its matrix with respect to $e_1, \dots, e_n$ is a bijection from linear maps $V \to V$ to $n \times n$ matrices over $\mathbb{F}_p$, it sends composites to products, and it sends bijective maps exactly to invertible matrices. So it restricts to an isomorphism $\operatorname{Aut}(C_p^n) \to GL_n(\mathbb{F}_p)$.

*Part 2.* $|GL_n(\mathbb{F}_p)| = (p^n - 1)(p^n - p) \cdots (p^n - p^{n-1})$ by [[grp.linear.order-of-gl]].

*Part 3.* The $k$-th column of the matrix of $\varphi$ is $\varphi(e_k)$. A square matrix is invertible exactly when its columns form a basis, that is, when no column is a linear combination of the columns before it. The linear combinations of $v_1, \dots, v_{k-1}$ are the sums $c_1 v_1 + \dots + c_{k-1} v_{k-1}$ with $c_i \in \mathbb{F}_p$; each $c_i v_i$ is a sum of copies of $v_i$, so these sums are exactly the elements of $\langle v_1, \dots, v_{k-1} \rangle$. A linear map is fixed by the images of a basis, which gives uniqueness. $\blacksquare$

*Uses.* [[grp.pgroups.elementary-abelian]], [[grp.linear.order-of-gl]].
*Packaging.* Direct; a translation into linear algebra.

<!-- unit: kind=proof id=grp.products.aut-of-elementary-abelian.proof-count-ordered-bases of=grp.products.aut-of-elementary-abelian check=attacked -->
**Proof B of parts 2 and 3: count the images of the generators.**

*Idea.* An automorphism is fixed by the images of $e_1, \dots, e_n$. Choose them one at a time: each new image must avoid the subgroup generated by the ones before, and that subgroup has $p^{k-1}$ elements. No vector space is mentioned.

*Step 1: every choice gives a homomorphism.* Let $v_1, \dots, v_n \in V$. Each element of $V$ is $x_1 e_1 + \dots + x_n e_n$ with $x_i \in \mathbb{Z}/p$. Put

$$f(x_1 e_1 + \dots + x_n e_n) = x_1 v_1 + \dots + x_n v_n ,$$

where $x_i v_i$ is the sum of $x_i$ copies of $v_i$, for $x_i$ represented by an integer from $0$ to $p - 1$. Since $p v_i = 0$ (every element of $V$ has order $1$ or $p$), $x_i v_i$ depends only on $x_i$ modulo $p$, and $(x_i + y_i) v_i = x_i v_i + y_i v_i$. As $V$ is abelian, $f$ respects addition. So $f$ is a homomorphism with $f(e_k) = v_k$, and it is the only one, since the $e_k$ generate $V$ ([[grp.homs.determined-on-generators]]).

*Step 2: the size of the subgroup generated.* Put $W_k = \langle v_1, \dots, v_k \rangle$, which is the set of sums $x_1 v_1 + \dots + x_k v_k$, and $W_0 = \lbrace 0 \rbrace$. Suppose $v_j \notin W_{j-1}$ for $j = 1, \dots, k$. We show $|W_k| = p^k$ by induction on $k$; the case $k = 0$ holds. For $k \ge 1$: $v_k \ne 0$, since $0 \in W_{k-1}$, so $\langle v_k \rangle$ has order $p$. The intersection $W_{k-1} \cap \langle v_k \rangle$ is a subgroup of $\langle v_k \rangle$, so its order divides $p$ ([[grp.cosets.lagrange]]), and it does not contain $v_k$; so it is $\lbrace 0 \rbrace$. Every element of $W_k$ is $w + x v_k$ with $w \in W_{k-1}$ and $x \in \mathbb{Z}/p$, and these are all different: if $w + x v_k = w' + x' v_k$ then $(x - x') v_k = w' - w$ lies in the intersection, so it is $0$, and $x = x'$, $w = w'$. So $|W_k| = p \cdot |W_{k-1}| = p^k$.

If instead $v_k \in W_{k-1}$ for some $k$, then $W_n$ is generated by the $n - 1$ elements other than $v_k$, so it is the set of sums of $n - 1$ terms $x_i v_i$, and $|W_n| \le p^{n-1}$.

*Step 3: which choices give automorphisms.* The image of $f$ is $W_n$. Since $V$ is finite, $f$ is bijective exactly when it is onto, that is, when $|W_n| = p^n$. By Step 2 this happens exactly when $v_k \notin W_{k-1}$ for every $k$. With Step 1 this proves part 3.

*Step 4: the count.* Choose $v_1, \dots, v_n$ in turn. Once $v_1, \dots, v_{k-1}$ are chosen with the condition, $|W_{k-1}| = p^{k-1}$ by Step 2, so there are $p^n - p^{k-1}$ choices for $v_k$. Multiplying the numbers of choices gives the number of good $n$-tuples, and by Step 3 different good tuples give different automorphisms and every automorphism comes from a good tuple. This is part 2. $\blacksquare$

*Uses.* [[grp.homs.determined-on-generators]], [[grp.cosets.lagrange]].
*Packaging.* Direct, with an induction on $k$ inside Step 2.

**Comparing the two proofs.** Proof A identifies the group with $GL_n(\mathbb{F}_p)$ and then quotes linear algebra for everything else, including the count. Proof B proves the count and the description of generating tuples from scratch, using only that every non-zero element has prime order $p$; its Step 2 is the proof that independent vectors span a subspace of size $p^k$, done with subgroups. The two count the same objects, ordered bases, so for the count they are one idea; Proof A adds the isomorphism with a matrix group, which Proof B does not give. Proof B is the one that generalises to groups that are not vector spaces, such as $C_p \times C_{p^2}$ in Exercise 12, where the images of generators still have to be counted but there is no field of scalars.

<!-- unit: kind=proof id=grp.products.aut-of-product-factorwise.proof-restrict-and-assemble of=grp.products.aut-of-product-factorwise check=attacked -->
**Proof of the theorem on automorphisms that keep both factors.**

*Idea.* An automorphism that keeps both factors restricts to an automorphism of each, and is rebuilt from the two restrictions. For coprime orders the factors are defined by element orders, so every automorphism keeps them.

*Part 1.* $\alpha \times \beta$ is a homomorphism because the multiplication of $G \times H$ is done in each coordinate. It has inverse $\alpha^{-1} \times \beta^{-1}$, so it is an automorphism. Composites match: $(\alpha \times \beta) \circ (\alpha' \times \beta') = (\alpha \alpha') \times (\beta \beta')$, so $(\alpha, \beta) \mapsto \alpha \times \beta$ is a homomorphism. If $\alpha \times \beta$ is the identity, then $\alpha(g) = g$ and $\beta(h) = h$ for all $g, h$, so the homomorphism is injective.

*Part 2.* Each $\alpha \times \beta$ carries $(g, e)$ to $(\alpha(g), e)$ and $(e, h)$ to $(e, \beta(h))$, so it keeps both factors. Conversely let $\varphi$ be an automorphism with $\varphi(G \times 1) \subseteq G \times 1$ and $\varphi(1 \times H) \subseteq 1 \times H$. Define $\alpha = p_1 \circ \varphi \circ \iota_1 : G \to G$ and $\beta = p_2 \circ \varphi \circ \iota_2 : H \to H$, which are homomorphisms. By the hypothesis, $\varphi(g, e) = (\alpha(g), e)$ and $\varphi(e, h) = (e, \beta(h))$, so

$$\varphi(g, h) = \varphi(g, e)\, \varphi(e, h) = (\alpha(g), \beta(h)) .$$

$\alpha$ is injective because $\varphi$ is. $\alpha$ is onto: given $g' \in G$, choose $(x, y)$ with $\varphi(x, y) = (g', e)$; then $(\alpha(x), \beta(y)) = (g', e)$, so $g' = \alpha(x)$. Likewise $\beta$ is bijective. So $\varphi = \alpha \times \beta$ with $\alpha \in \operatorname{Aut}(G)$ and $\beta \in \operatorname{Aut}(H)$, and $\varphi(G \times 1) = \alpha(G) \times 1 = G \times 1$, and similarly for $1 \times H$.

*Part 3.* Let $m = |G|$ and $n = |H|$ with $\gcd(m, n) = 1$. We show $G \times 1 = \lbrace x \in G \times H : x^m = e \rbrace$. If $g \in G$ then $g^m = e$ ([[grp.cosets.lagrange]]), so $(g, e)^m = e$. Conversely, if $(g, h)^m = (g^m, h^m) = (e, e)$, then $h^m = e$ and also $h^n = e$; choosing integers $u, v$ with $um + vn = 1$ gives $h = (h^m)^u (h^n)^v = e$. Now if $\varphi$ is an automorphism and $x^m = e$ then $\varphi(x)^m = \varphi(x^m) = e$, so $\varphi(G \times 1) \subseteq G \times 1$. The same argument with $n$ gives $\varphi(1 \times H) \subseteq 1 \times H$. (Put another way: $G \times 1$ is the only subgroup of order $|G|$, since every element of such a subgroup $S$ satisfies $x^{|G|} = e$, so $S \subseteq G \times 1$, and the orders are equal; an automorphism carries it to a subgroup of the same order, hence to itself.) By part 2, $\varphi$ is in the image of the injective homomorphism of part 1, which is therefore an isomorphism onto $\operatorname{Aut}(G \times H)$. $\blacksquare$

*Uses.* [[grp.products.factors-in-product]], [[grp.homs.automorphism-group]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.central-automorphisms-of-product.proof-check-directly of=grp.products.central-automorphisms-of-product check=attacked -->
**Proof of the theorem on central automorphisms.**

*Idea.* The correction $f(h)$ is central, so it can be moved past anything; that is all a computation needs.

*$\varphi_f$ is a homomorphism.* For $(g, h), (g', h') \in G \times H$,

$$\varphi_f(g, h)\, \varphi_f(g', h') = (g f(h) g' f(h'),\ h h') = (g g' f(h) f(h'),\ h h') = (g g' f(h h'),\ h h') = \varphi_f(g g', h h') ,$$

where the second step moves $f(h) \in Z(G)$ past $g'$ and the third uses that $f$ is a homomorphism.

*The group $\operatorname{Hom}(H, Z(G))$.* For $f, f' \in \operatorname{Hom}(H, Z(G))$ the map $ff' : h \mapsto f(h) f'(h)$ is a homomorphism: $f(hh') f'(hh') = f(h) f(h') f'(h) f'(h') = f(h) f'(h) f(h') f'(h')$ since $Z(G)$ is abelian. The product is associative and commutative because it is computed in $Z(G)$; the identity is the trivial homomorphism $1$; and $\bar f : h \mapsto f(h)^{-1}$ is a homomorphism (again since $Z(G)$ is abelian) with $f \bar f = 1$. So $\operatorname{Hom}(H, Z(G))$ is an abelian group.

*$f \mapsto \varphi_f$ is an injective homomorphism into $\operatorname{Aut}(G \times H)$.* $\varphi_f(\varphi_{f'}(g, h)) = \varphi_f(g f'(h), h) = (g f'(h) f(h), h) = \varphi_{ff'}(g, h)$, using that $Z(G)$ is abelian; and $\varphi_1$ is the identity. So $\varphi_f \circ \varphi_{\bar f} = \varphi_1 = \varphi_{\bar f} \circ \varphi_f$, which makes $\varphi_f$ bijective, an automorphism, and $f \mapsto \varphi_f$ a homomorphism. If $\varphi_f$ is the identity then $(f(h), h) = \varphi_f(e, h) = (e, h)$ for all $h$, so $f = 1$.

*The factors.* $\varphi_f(g, e) = (g f(e), e) = (g, e)$, so $\varphi_f$ is the identity on $G \times 1$. And $\varphi_f(e, h) = (f(h), h)$, so $\varphi_f(1 \times H)$ is the graph of $f$, which equals $1 \times H$ only if $f(h) = e$ for all $h$. By part 2 of [[grp.products.aut-of-product-factorwise]], $\varphi_f$ is of the form $\alpha \times \beta$ only when $f$ is trivial. The statement for $k : G \to Z(H)$ is the same computation with the coordinates exchanged. $\blacksquare$

*Uses.* [[grp.cosets.centre]], [[grp.products.aut-of-product-factorwise]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.aut-of-power.proof-permute-minimal-normal-factors of=grp.products.aut-of-power check=attacked -->
**Proof of the theorem on automorphisms of a power.**

*Idea.* For a non-abelian simple $G$, the $n$ factors $G_i$ are the minimal normal subgroups of $G^n$, a description that uses no choices. So an automorphism permutes them, and once the permutation is known, what it does on each factor is an automorphism of $G$.

*Part 1.* $\Phi = \Phi(\alpha; \sigma)$ is a homomorphism because the product in $G^n$ is computed entry by entry and each $\alpha_i$ is a homomorphism. For $g \in G$, the tuple $\iota_j(g)$ has entry $g$ in place $j$ only, and its image has $i$-th entry $\alpha_i(g)$ when $\sigma^{-1}(i) = j$, that is $i = \sigma(j)$, and $e$ otherwise; so

$$\Phi(\alpha; \sigma)(\iota_j(g)) = \iota_{\sigma(j)}(\alpha_{\sigma(j)}(g)) ,$$

and $\Phi$ carries $G_j$ onto $G_{\sigma(j)}$. For the composite, let $x = (g_1, \dots, g_n)$ and $y = \Phi(\beta; \tau)(x)$, so $y_j = \beta_j(g_{\tau^{-1}(j)})$. The $i$-th entry of $\Phi(\alpha; \sigma)(y)$ is $\alpha_i(y_{\sigma^{-1}(i)}) = \alpha_i\big(\beta_{\sigma^{-1}(i)}(g_{\tau^{-1}\sigma^{-1}(i)})\big)$, and $\tau^{-1}\sigma^{-1} = (\sigma\tau)^{-1}$; this is the stated rule. With $\delta_i = \alpha_{\sigma(i)}^{-1}$, the rule gives $\Phi(\alpha; \sigma) \circ \Phi(\delta; \sigma^{-1}) = \Phi(\gamma; e)$ with $\gamma_i = \alpha_i \circ \alpha_i^{-1} = \mathrm{id}$, which is the identity map; the composite in the other order is computed the same way. So each $\Phi$ is bijective, and the set of all $\Phi$ is closed under composition and inverses: a subgroup. If $G$ is non-trivial and $\Phi(\alpha; \sigma) = \Phi(\beta; \tau)$, choose $g \ne e$; the image of $\iota_j(g)$ has its non-identity entry in place $\sigma(j)$ and in place $\tau(j)$, so $\sigma = \tau$, and then $\alpha_{\sigma(j)}(g) = \beta_{\sigma(j)}(g)$ for all $g$ and $j$, so $\alpha = \beta$. Counting the data gives $|\operatorname{Aut}(G)|^n \, n!$.

*Part 2.* Let $G$ be non-abelian simple. Its centre is a normal subgroup other than $G$, so $Z(G) = 1$.

First, every non-trivial normal subgroup $N$ of $G^n$ contains some $G_i$. Take $x = (x_1, \dots, x_n) \in N$ with $x \ne e$, and $i$ with $x_i \ne e$. As $x_i \notin Z(G)$, there is $y \in G$ with $x_i y \ne y x_i$. Put $\hat y = \iota_i(y)$. The commutator $c = x \hat y x^{-1} \hat y^{-1}$ lies in $N$, since $x \in N$ and $\hat y x^{-1} \hat y^{-1} \in N$ by normality. Its $j$-th entry is $x_j e x_j^{-1} e = e$ for $j \ne i$ and $x_i y x_i^{-1} y^{-1} \ne e$ for $j = i$. So $N \cap G_i$ is not trivial. It is normal in $G_i$, and $G_i \cong G$ is simple, so $N \cap G_i = G_i$ and $G_i \subseteq N$.

So the minimal normal subgroups of $G^n$ are exactly $G_1, \dots, G_n$. Each $G_i$ is normal ([[grp.products.internal-product-of-many]], part 2). It is minimal: a non-trivial normal subgroup of $G^n$ inside $G_i$ contains some $G_j$, and $G_j \subseteq G_i$ forces $j = i$ because $G_j \cap G_i$ is trivial for $j \ne i$ and $G$ is not. And a minimal normal subgroup contains some $G_i$, so equals it.

An automorphism $\varphi$ of $G^n$ carries normal subgroups to normal subgroups and preserves inclusion, and so does $\varphi^{-1}$; so $\varphi$ permutes the minimal normal subgroups. Let $\sigma \in S_n$ be the permutation with $\varphi(G_j) = G_{\sigma(j)}$. Define $\alpha_{\sigma(j)} = p_{\sigma(j)} \circ \varphi \circ \iota_j : G \to G$. It is an injective homomorphism, because $\varphi \circ \iota_j$ is injective with image in $G_{\sigma(j)}$, on which $p_{\sigma(j)}$ is injective; and it is onto, because $\varphi(G_j) = G_{\sigma(j)}$. So $\alpha_{\sigma(j)} \in \operatorname{Aut}(G)$, and $\varphi(\iota_j(g)) = \iota_{\sigma(j)}(\alpha_{\sigma(j)}(g))$. By the formula in part 1, $\varphi$ and $\Phi(\alpha; \sigma)$ agree on every $G_j$. The union of the $G_j$ generates $G^n$, so $\varphi = \Phi(\alpha; \sigma)$ ([[grp.homs.determined-on-generators]]).

*Part 3.* Let $G$ be finite, with $Z(G) = 1$, and not the internal direct product of two non-trivial normal subgroups. If $G$ is trivial, $G^n$ is trivial and its only automorphism is $\Phi(\alpha; \sigma)$ for any data, so there is nothing to prove. Otherwise $G$ is indecomposable ([[grp.series.indecomposable-group]]), and $G^n$ is the internal direct product of $G_1, \dots, G_n$ ([[grp.products.internal-product-of-many]]), each isomorphic to $G$ and so indecomposable, and $Z(G^n) = Z(G)^n = 1$ ([[grp.products.centre-of-product]], applied $n - 1$ times). Let $\varphi$ be an automorphism. Then $G^n$ is also the internal direct product of $\varphi(G_1), \dots, \varphi(G_n)$, again indecomposable factors. A finite group with trivial centre has its indecomposable direct factors unique as subgroups ([[grp.series.unique-decomposition-without-central-automorphisms]]): any two decompositions into indecomposable factors have the same set of factors. So $\lbrace \varphi(G_1), \dots, \varphi(G_n) \rbrace = \lbrace G_1, \dots, G_n \rbrace$, and since $\varphi$ is injective and the $G_j$ are different, $\varphi(G_j) = G_{\sigma(j)}$ for a permutation $\sigma \in S_n$. The end of the proof of part 2 now applies word for word. $\blacksquare$

*Uses.* [[grp.homs.simple-group]], [[grp.products.internal-product-of-many]], [[grp.homs.determined-on-generators]]; for part 3 also [[grp.series.indecomposable-group]], [[grp.products.centre-of-product]] and [[grp.series.unique-decomposition-without-central-automorphisms]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.cancellation-forms-equivalent.proof-cycle-of-implications of=grp.products.cancellation-forms-equivalent check=attacked -->
**Proof that the three forms of cancellation agree.**

*Idea.* An internal decomposition and an external product are the same thing up to isomorphism, by the recognition theorem. So (a) gives (b) by passing to external products; (b) gives (c) by taking $W' = W$; and (c) gives (a) by looking at one isomorphism $A \times G \to B \times H$ as two decompositions of the group $B \times H$.

*(a) implies (b).* Let $W = A \times G_1$ and $W' = B \times H_1$ internally, with $G_1 \cong G \cong H_1$ and an isomorphism $W \to W'$. By part 1 of [[grp.products.internal-direct-product]] the multiplication maps give isomorphisms from the external products $A \times G_1$ and $B \times H_1$ onto $W$ and $W'$. By part 4 of [[grp.products.product-commutative-associative]], $A \times G \cong A \times G_1$. So

$$A \times G \cong A \times G_1 \cong W \cong W' \cong B \times H_1 ,$$

with $H_1 \cong G$, and (a) gives $A \cong B$.

*(b) implies (c).* Take $W' = W$, with the identity as the isomorphism $W \to W'$.

*(c) implies (a).* Let $\theta : A \times G \to B \times H$ be an isomorphism, with $H \cong G$, and put $W = B \times H$. By part 2 of [[grp.products.internal-direct-product]], with the identity map, $W$ is the internal direct product of $B \times 1$ and $1 \times H$. By the same part with $\theta$, $W$ is the internal direct product of $\theta(A \times 1)$ and $\theta(1 \times G)$, and $\theta(A \times 1) \cong A$, $\theta(1 \times G) \cong G$. Apply (c) with $\theta(A \times 1)$ and $G_1 = \theta(1 \times G)$ in one decomposition, and $B \times 1$ and $H_1 = 1 \times H \cong H \cong G$ in the other: it gives $\theta(A \times 1) \cong B \times 1$, so $A \cong B$.

*The finite version.* In "(a) implies (b)", $A$ and $B$ are subgroups of the finite groups $W$ and $W'$, so they are finite, and the finite form of (a) applies. In "(c) implies (a)", $W = B \times H$ is finite when $B$ is finite and $H \cong G$ is finite. "(b) implies (c)" introduces no new group. So each implication stays inside finite groups. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]], [[grp.products.product-commutative-associative]].
*Packaging.* A cycle of three implications.

<!-- unit: kind=proof id=grp.products.hom-counts-determine-group.proof-count-injective-homomorphisms of=grp.products.hom-counts-determine-group check=attacked -->
**Proof that homomorphism counts determine a finite group.**

*Idea.* Sort the homomorphisms from $L$ by their kernels. Those with kernel $N$ are the injective homomorphisms from $L/N$, so the total count is the injective count for $L$ plus injective counts for smaller groups. By induction on $|L|$, $G$ and $H$ then receive equally many *injective* homomorphisms from every $L$. Taking $L = G$ and $L = H$ gives injections both ways.

*Step 1: sorting by kernel.* Let $L$ and $T$ be finite groups. Every homomorphism $\varphi : L \to T$ has a kernel, which is a normal subgroup of $L$ ([[grp.homs.kernel-normal]]). Fix $N \trianglelefteq L$ and let $\pi : L \to L/N$ be the quotient map. If $\varphi$ has kernel exactly $N$, then $\bar\varphi(xN) = \varphi(x)$ is a well-defined injective homomorphism $L/N \to T$ with $\varphi = \bar\varphi \circ \pi$ ([[grp.homs.first-isomorphism]]). Conversely, if $\psi : L/N \to T$ is an injective homomorphism, then $\psi \circ \pi$ has kernel exactly $N$, and $\overline{\psi \circ \pi} = \psi$. So the homomorphisms with kernel $N$ are in bijection with the injective homomorphisms $L/N \to T$, and summing over all normal subgroups,

$$\hom(L, T) = \sum_{N \trianglelefteq L} \operatorname{inj}(L/N, T) . \qquad (\ast)$$

*Step 2: equal injective counts.* We prove, by strong induction on $m$, that $\operatorname{inj}(L, G) = \operatorname{inj}(L, H)$ for every group $L$ of order $m$ with $m \le \max(|G|, |H|)$. Let $L$ have order $m$ and suppose the claim for all smaller orders. In $(\ast)$ the term for $N = \lbrace e \rbrace$ is $\operatorname{inj}(L/\lbrace e \rbrace, T) = \operatorname{inj}(L, T)$, since $x \mapsto x\lbrace e \rbrace$ is an isomorphism $L \to L/\lbrace e \rbrace$. So

$$\operatorname{inj}(L, T) = \hom(L, T) - \sum_{N \trianglelefteq L,\ N \ne \lbrace e \rbrace} \operatorname{inj}(L/N, T) .$$

Put $T = G$ and then $T = H$. The first terms agree by hypothesis. In the sum, each $L/N$ has order $|L|/|N| < m$, so $\operatorname{inj}(L/N, G) = \operatorname{inj}(L/N, H)$ by the induction hypothesis. So $\operatorname{inj}(L, G) = \operatorname{inj}(L, H)$. When $m = 1$ the sum is empty and nothing is assumed.

*Step 3: injections both ways.* Take $L = G$: $\operatorname{inj}(G, H) = \operatorname{inj}(G, G) \ge 1$, because the identity map is injective. So there is an injective homomorphism $G \to H$, and $|G| \le |H|$. Taking $L = H$ gives $|H| \le |G|$. So $|G| = |H|$, and an injective homomorphism $G \to H$ is a bijection between finite sets of the same size, hence an isomorphism.

Steps 2 and 3 used $\hom(L, G) = \hom(L, H)$ only for groups $L$ of order at most $\max(|G|, |H|)$. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]], [[grp.homs.first-isomorphism]].
*Packaging.* Strong induction on $|L|$, then a comparison of sizes.

<!-- unit: kind=proof id=grp.products.cancellation.proof-divide-the-hom-counts of=grp.products.cancellation check=attacked -->
**Proof A of cancellation: divide the homomorphism counts.**

*Idea.* Counting homomorphisms from a test group $L$ turns a direct product into a product of numbers. The number of homomorphisms into $G$ is at least $1$, so it can be divided out, and the counts for $A$ and $B$ agree for every $L$.

*Two facts about counts.* Let $L$ be a finite group. (i) If $\theta : X \to Y$ is an isomorphism, then $f \mapsto \theta \circ f$ is a bijection $\operatorname{Hom}(L, X) \to \operatorname{Hom}(L, Y)$, with inverse $f \mapsto \theta^{-1} \circ f$; so isomorphic groups receive equally many homomorphisms from $L$. (ii) By [[grp.products.product-universal-property]], $f \mapsto (p_1 \circ f, p_2 \circ f)$ is a bijection $\operatorname{Hom}(L, X \times Y) \to \operatorname{Hom}(L, X) \times \operatorname{Hom}(L, Y)$, so $\hom(L, X \times Y) = \hom(L, X) \hom(L, Y)$; with $n$ factors the same holds by the $n$-factor form ([[x.grp.products.direct-product.10]], part (a)), so $\hom(L, X^n) = \hom(L, X)^n$.

*Part 1.* For every finite $L$, (i) and (ii) give

$$\hom(L, A) \hom(L, G) = \hom(L, A \times G) = \hom(L, B \times H) = \hom(L, B) \hom(L, H) ,$$

and $\hom(L, G) = \hom(L, H)$ by (i). This number is at least $1$, since the map sending everything to $e$ is a homomorphism. Dividing by it gives $\hom(L, A) = \hom(L, B)$ for every finite $L$. As $A$ and $B$ are finite, [[grp.products.hom-counts-determine-group]] gives $A \cong B$.

*Part 2.* For every finite $L$, (i) and (ii) give $\hom(L, A)^n = \hom(L, A^n) = \hom(L, B^n) = \hom(L, B)^n$. Both counts are positive whole numbers, and $t \mapsto t^n$ is strictly increasing on them, so $\hom(L, A) = \hom(L, B)$, and [[grp.products.hom-counts-determine-group]] gives $A \cong B$.

*Where finiteness is used.* Twice. The counts $\hom(L, G)$, $\hom(L, A)$ and $\hom(L, B)$ must be finite numbers for the division in part 1 to mean anything; and [[grp.products.hom-counts-determine-group]] needs $A$ and $B$ finite, since its last step tests with $L = A$ and $L = B$. Finiteness of $G$ and $H$ themselves is not used: the proof goes through word for word when $A$ and $B$ are finite and $G$, $H$ are any groups receiving finitely many homomorphisms from each finite $L$ (for $G = H = \mathbb{Z}$, every count $\hom(L, \mathbb{Z})$ is $1$). Exercise 19 shows the first use failing and [[grp.products.false-cancellation-for-infinite-groups]] the second. $\blacksquare$

*Uses.* [[grp.products.product-universal-property]], [[grp.products.hom-counts-determine-group]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.products.cancellation.proof-unique-indecomposable-factors of=grp.products.cancellation check=attacked -->
**Proof B of cancellation: compare the indecomposable factors.**

*Idea.* Break every group into indecomposable pieces. The Krull–Remak–Schmidt theorem says the pieces of a finite group are determined up to isomorphism and order. The pieces of $A \times G$ are those of $A$ together with those of $G$; remove the pieces of $G$.

Call a non-trivial group *indecomposable* if it is not the internal direct product of two non-trivial normal subgroups ([[grp.series.indecomposable-group]]). Every non-trivial finite group is an internal direct product of finitely many indecomposable subgroups ([[grp.series.direct-decomposition-exists]]); for finite groups this is an induction on the order, since a group that is not indecomposable is the product of two non-trivial normal subgroups of smaller order. The trivial group is the product of no factors.

*Part 1.* Write $A = A_1 \times \dots \times A_r$, $G = G_1 \times \dots \times G_s$, $B = B_1 \times \dots \times B_t$ and $H = H_1 \times \dots \times H_u$, all internally, with every factor indecomposable. In the external product $A \times G$, the subgroups $A_i \times 1$ and $1 \times G_j$ are normal, isomorphic to $A_i$ and $G_j$, independent and generate it; so $A \times G$ is their internal direct product ([[grp.products.internal-product-of-many]]), a decomposition into indecomposable factors. Do the same for $B \times H$ and carry its decomposition into $A \times G$ by the given isomorphism. The Krull–Remak–Schmidt theorem ([[grp.series.krull-remak-schmidt]]) says that two decompositions of one finite group into indecomposable factors have the same number of factors, isomorphic in pairs after renumbering. So the list $A_1, \dots, A_r, G_1, \dots, G_s$ and the list $B_1, \dots, B_t, H_1, \dots, H_u$ agree up to isomorphism and order. Applied to $G$ and its decomposition carried over from $H \cong G$, the same theorem makes the lists $G_1, \dots, G_s$ and $H_1, \dots, H_u$ agree up to isomorphism and order. Think of each list as a multiset of isomorphism types, each type counted with its multiplicity. The first comparison says the multiset of $A_1, \dots, A_r, G_1, \dots, G_s$ equals that of $B_1, \dots, B_t, H_1, \dots, H_u$, and the second that the multisets of the $G_j$ and of the $H_j$ are equal; subtracting multiplicities, the lists $A_1, \dots, A_r$ and $B_1, \dots, B_t$ agree up to isomorphism and order, so $r = t$ and $A_i \cong B_{\pi(i)}$ for a permutation $\pi$. By [[grp.products.internal-product-of-many]], $A \cong A_1 \times \dots \times A_r$ and $B \cong B_1 \times \dots \times B_t$ as external products. Reordering the factors of the second (part 1 of [[grp.products.product-commutative-associative]], with part 2 to regroup) gives $B \cong B_{\pi(1)} \times \dots \times B_{\pi(r)}$, and replacing each factor by an isomorphic one (part 4) gives $A \cong B$.

*Part 2.* If $A^n \cong B^n$, the list for $A^n$ is the list $A_1, \dots, A_r$ repeated $n$ times, and that for $B^n$ is $B_1, \dots, B_t$ repeated $n$ times. They agree up to isomorphism and order, so each isomorphism type occurs among the $A_i$ exactly $1/n$ as often as in the long list, and the same for the $B_j$; so the lists $A_1, \dots, A_r$ and $B_1, \dots, B_t$ agree, and $A \cong B$. $\blacksquare$

*Uses.* [[grp.series.indecomposable-group]], [[grp.series.direct-decomposition-exists]], [[grp.series.krull-remak-schmidt]], [[grp.products.internal-product-of-many]], [[grp.products.product-commutative-associative]].
*Packaging.* Direct, from a deep theorem.

**Comparing the two proofs.** Proof A uses only the universal property of the product and a count by kernels; it never looks inside the groups. The same counting argument works for finite algebraic structures of other kinds, provided there is always at least one homomorphism into the structure being cancelled, so that its count can be divided out: for instance finite rings without identity, where the zero map is a homomorphism, with kernels replaced by ideals. It does not work as it stands for rings with identity and homomorphisms keeping it, since then there may be no homomorphism at all (none from $\mathbb{Z}/2$ to $\mathbb{Z}/3$), and an equation $x \cdot 0 = y \cdot 0$ cannot be divided. So Proof A is the one that generalises across kinds of structure, within that limit. Proof B rests on the Krull–Remak–Schmidt theorem, which is much harder, and it gives much more: the factors themselves, not only the conclusion. The two reach different infinite groups. Proof B extends to groups, all four of them possibly infinite, with the ascending and descending chain conditions on normal subgroups: the Krull–Remak–Schmidt theorem holds for them, and so does cancellation, which is [[grp.series.cancellation-and-roots]] of a later cluster and is not used by any argument here; this allows infinite $A$ and $B$. Proof A needs $A$ and $B$ finite and the counts $\hom(L, G)$ finite; it covers some infinite $G$, such as $\mathbb{Z}$, which fails the descending chain condition (as $\mathbb{Z} \supset 2\mathbb{Z} \supset 4\mathbb{Z} \supset \cdots$ shows) and so is out of Proof B's reach, but no case in which $A$ or $B$ is infinite. Neither applies to the groups of [[grp.products.false-cancellation-for-infinite-groups]], and the failures are of different kinds: there the counts cannot be divided or do not determine the group, and the groups have no finite decomposition to compare.

## Examples and false neighbours

<!-- unit: kind=example id=grp.products.eg-aut-of-klein check=attacked,script -->
**Example ($\operatorname{Aut}(C_2 \times C_2) \cong GL_2(\mathbb{F}_2) \cong S_3$).** By [[grp.products.aut-of-elementary-abelian]] with $p = n = 2$, $\operatorname{Aut}(C_2 \times C_2) \cong GL_2(\mathbb{F}_2)$, of order $(4 - 1)(4 - 2) = 6$: the six matrices of Case 1 of the pair. Each automorphism permutes the three non-zero elements $(1, 0)$, $(0, 1)$, $(1, 1)$, and the six automorphisms give the six permutations of these three elements. So $\operatorname{Aut}(C_2 \times C_2) \cong S_3$, which is non-abelian. This is [[grp.homs.aut-of-v4]] seen through matrices.

<!-- unit: kind=example id=grp.products.eg-aut-of-c4-times-c2 check=attacked,script -->
**Example ($\operatorname{Aut}(C_4 \times C_2)$ has order $8$ and is $D_4$).** Write $C_4 \times C_2$ additively as $\mathbb{Z}/4 \oplus \mathbb{Z}/2$. By [[grp.products.endomorphisms-as-matrices]] an endomorphism is an array

$$\begin{pmatrix} u & \beta \\ \gamma & \delta \end{pmatrix}, \qquad u \in \operatorname{Hom}(C_4, C_4),\ \beta \in \operatorname{Hom}(C_2, C_4),\ \gamma \in \operatorname{Hom}(C_4, C_2),\ \delta \in \operatorname{Hom}(C_2, C_2) .$$

Here $u$ is multiplication by some $u \in \mathbb{Z}/4$; $\beta$ sends $1$ to $0$ or $2$; $\gamma$ is zero or reduction modulo $2$; $\delta$ is zero or the identity. So there are $4 \cdot 2 \cdot 2 \cdot 2 = 32$ endomorphisms. With $a = (1, 0)$ and $b = (0, 1)$, the endomorphism sends $a$ to $(u, \gamma(1))$ and $b$ to $(\beta(1), \delta(1))$. It is an automorphism exactly when $u$ is a unit, $1$ or $3$, and $\delta$ is the identity; the other two entries are free. (This is found in Exercise 4 by counting images of generators.) So $|\operatorname{Aut}(C_4 \times C_2)| = 2 \cdot 2 \cdot 2 = 8$. Write $(u, \beta(1), \gamma(1))$ for the automorphism with these entries, and $\delta = \mathrm{id}$; it sends $(s, t)$ to $(us + \beta(1) t,\ \gamma(1) s + t)$, with $\gamma(1) s$ read modulo $2$. The group is non-abelian: Exercise 4 exhibits two automorphisms $\psi = (1, 2, 0)$ and $\mu = (1, 0, 1)$ with $\psi \mu \ne \mu \psi$. It has five elements of order $2$, namely $(1, 0, 1)$, $(1, 2, 0)$, $(3, 0, 0)$, $(3, 0, 1)$ and $(3, 2, 0)$; for the identification below it is enough that $\psi$ and $\chi = (3, 0, 0)$ are two different ones, each of which applied twice gives the identity (Exercise 4). Of the two non-abelian groups of order $8$, $D_4$ and $Q_8$ ([[grp.classification.order-8]]), only $D_4$ has more than one element of order $2$. So $\operatorname{Aut}(C_4 \times C_2) \cong D_4$.

<!-- unit: kind=example id=grp.products.eg-aut-of-s3-times-c2 check=attacked,script -->
**Example ($\operatorname{Aut}(S_3 \times C_2)$ has order $12$).** Write $C_2 = \lbrace 0, 1 \rbrace$ additively and $\operatorname{sgn} : S_3 \to C_2$ for the sign, with value $0$ on even and $1$ on odd permutations. Let $W = S_3 \times C_2$.

*Two kinds of automorphism.* For $\alpha \in \operatorname{Aut}(S_3)$, the map $\alpha \times \mathrm{id}$ is an automorphism ([[grp.products.aut-of-product-factorwise]]); there are $6$ of them, and they form a subgroup isomorphic to $\operatorname{Aut}(S_3) \cong S_3$ (part 1 of that theorem, and [[grp.homs.aut-of-s3]]), while $\operatorname{Aut}(C_2)$ is trivial. And $\operatorname{sgn}$ is a homomorphism $S_3 \to C_2 = Z(C_2)$, so by [[grp.products.central-automorphisms-of-product]] (in its second form) $\psi(g, c) = (g, c + \operatorname{sgn}(g))$ is an automorphism. It carries $S_3 \times 1$ onto the graph $\Gamma = \lbrace (g, \operatorname{sgn} g) : g \in S_3 \rbrace$, so it is not of the form $\alpha \times \mathrm{id}$.

*There are no others.* Let $\varphi \in \operatorname{Aut}(W)$. The centre is $Z(W) = Z(S_3) \times C_2 = 1 \times C_2$ ([[grp.products.centre-of-product]]), and $\varphi$ carries it onto itself ([[grp.homs.centre-characteristic]]). The subgroup $T = \varphi(S_3 \times 1)$ is isomorphic to $S_3$. The kernel of $p_1$ restricted to $T$ is $T \cap (1 \times C_2)$, a normal subgroup of $T$ of order at most $2$; $S_3$ has no normal subgroup of order $2$, so the kernel is trivial and $p_1$ maps $T$ injectively, hence by orders bijectively, onto $S_3$. So $T = \lbrace (g, f(g)) : g \in S_3 \rbrace$ for the homomorphism $f = p_2 \circ (p_1|_T)^{-1} : S_3 \to C_2$, which is trivial or the sign (the solution of Exercise 2(b) finds these two). So $T = S_3 \times 1$ or $T = \Gamma$. In the second case $\psi \circ \varphi$ carries $S_3 \times 1$ onto $\psi(\Gamma) = S_3 \times 1$, since $\psi$ has order $2$. So in either case $\psi^\epsilon \circ \varphi$ (with $\epsilon$ equal to $0$ or $1$) carries $S_3 \times 1$ onto itself. It also carries $1 \times C_2$ onto itself: $\varphi$ carries $1 \times C_2 = Z(W)$ onto itself, as said above, and $\psi$ fixes $1 \times C_2$ pointwise, since $\psi(e, c) = (e, c + \operatorname{sgn} e) = (e, c)$. So $\psi^\epsilon \circ \varphi$ keeps both factors, and it is $\alpha \times \mathrm{id}$ by part 2 of [[grp.products.aut-of-product-factorwise]].

So $\operatorname{Aut}(W)$ consists of the $6$ maps $\alpha \times \mathrm{id}$ and the $6$ maps $\psi \circ (\alpha \times \mathrm{id})$, which differ from the first six because they move $S_3 \times 1$: $12$ in all. An automorphism $\alpha$ of $S_3$ keeps the order of every element, and in $S_3$ the odd permutations are exactly the elements of order $2$ (the three transpositions), while the even ones have order $1$ or $3$; so $\operatorname{sgn}(\alpha(g)) = \operatorname{sgn}(g)$ for every $g$. Hence $\psi \circ (\alpha \times \mathrm{id})(g, c) = (\alpha(g), c + \operatorname{sgn} g) = (\alpha \times \mathrm{id}) \circ \psi(g, c)$: $\psi$ commutes with every $\alpha \times \mathrm{id}$, and $\operatorname{Aut}(W)$ is the internal direct product of the subgroup of maps $\alpha \times \mathrm{id}$, a copy of $S_3$ of index $2$, and the central subgroup $\lbrace \mathrm{id}, \psi \rbrace$. So $\operatorname{Aut}(S_3 \times C_2) \cong S_3 \times C_2$.

<!-- unit: kind=example id=grp.products.eg-gl-small check=attacked,script -->
**Example (two larger automorphism groups).** By [[grp.products.aut-of-elementary-abelian]], $\operatorname{Aut}(C_3 \times C_3) \cong GL_2(\mathbb{F}_3)$ has order $(9 - 1)(9 - 3) = 48$, and $\operatorname{Aut}(C_2 \times C_2 \times C_2) \cong GL_3(\mathbb{F}_2)$ has order $(8 - 1)(8 - 2)(8 - 4) = 168$. The first acts on the four subgroups of order $3$ of $C_3 \times C_3$, which is Exercise 16.

<!-- unit: kind=example id=grp.products.eg-hom-counts-of-cyclic-products check=attacked -->
**Example ($|\operatorname{Hom}(C_m \times C_n, C_k)| = \gcd(m, k) \gcd(n, k)$).** $C_k$ is abelian, so by [[grp.products.homs-out-of-product]] the homomorphisms $C_m \times C_n \to C_k$ are the pairs of homomorphisms $C_m \to C_k$ and $C_n \to C_k$, with no condition. There are $\gcd(m, k)$ of the first and $\gcd(n, k)$ of the second ([[grp.homs.homs-between-cyclic]]). For instance $|\operatorname{Hom}(C_4 \times C_6, C_8)| = 4 \cdot 2 = 8$. Into a non-abelian group the count can be smaller than the product of the two counts, as Exercise 2 shows for $C_2 \times C_2 \to S_3$: $10$ rather than $4 \cdot 4 = 16$. It need not be smaller: every homomorphism $C_3 \to S_3$ has image in the abelian subgroup $A_3$, so every pair commutes and $|\operatorname{Hom}(C_3 \times C_3, S_3)| = 3 \cdot 3 = 9$.

<!-- unit: kind=example id=grp.products.eg-permutations-not-automorphisms check=attacked,script -->
**Non-example (a permutation fixing $0$ need not be an automorphism).** In $C_2 \times C_2$ every permutation of the three non-zero elements, with $0$ fixed, is an automorphism ([[grp.homs.aut-of-v4]]): the only rule for addition among non-zero elements is that the sum of two different ones is the third, and every permutation respects that. In $C_3 \times C_3$ this fails. There are $8! = 40320$ permutations of the eight non-zero elements, but only $48$ automorphisms. For instance, let $\tau$ exchange $(1, 0)$ and $(2, 0)$ and fix every other element. Then $\tau(1, 0) + \tau(0, 1) = (2, 0) + (0, 1) = (2, 1)$, while $\tau\big((1, 0) + (0, 1)\big) = \tau(1, 1) = (1, 1)$. So $\tau$ is not a homomorphism.

<!-- unit: kind=false-statement id=grp.products.false-homs-out-are-pairs check=attacked,script -->
**False: "every pair of homomorphisms $G \to K$ and $H \to K$ comes from a homomorphism $G \times H \to K$."**

*Why it is tempting.* The dual statement for maps into a product is true ([[grp.products.product-universal-property]]), and the formula $(g, h) \mapsto \alpha(g) \beta(h)$ looks like the obvious candidate.

*Witness.* $G = H = C_2 = \lbrace 0, 1 \rbrace$ and $K = S_3$, with $\alpha(1) = (1\,2)$ and $\beta(1) = (1\,3)$. Any homomorphism $\varphi$ restricting to $\alpha$ and $\beta$ would have $\varphi(1, 1) = \varphi(1, 0) \varphi(0, 1) = (1\,2)(1\,3) = (1\,3\,2)$, of order $3$. But $(1, 1)$ has order $2$ in $C_2 \times C_2$, and a homomorphism sends an element of order $2$ to an element whose order divides $2$. So no such $\varphi$ exists.

*Where the argument fails.* In part 2 of [[grp.products.homs-out-of-product]], the formula respects multiplication only if $\beta(h)$ commutes with $\alpha(g')$. Here $(1\,2)(1\,3) = (1\,3\,2)$ while $(1\,3)(1\,2) = (1\,2\,3)$.

<!-- unit: kind=false-statement id=grp.products.false-automorphisms-preserve-factors check=attacked,script -->
**False: "every automorphism of $G \times H$ carries $G \times 1$ onto itself."**

*Why it is tempting.* The automorphisms one writes down first, $\alpha \times \beta$, do; and $G \times 1$ is normal, which is easily confused with being characteristic, that is, carried onto itself by every automorphism ([[grp.homs.characteristic-subgroup]]).

*Witness.* The swap $(x, y) \mapsto (y, x)$ of $C_2 \times C_2$ carries $C_2 \times 0$ onto $0 \times C_2$. A witness in which the two factors are not isomorphic: the automorphism $\psi(g, c) = (g, c + \operatorname{sgn} g)$ of $S_3 \times C_2$ from [[grp.products.eg-aut-of-s3-times-c2]] carries $S_3 \times 1$ onto the graph of the sign, a different subgroup isomorphic to $S_3$.

*Where the argument fails.* Normality of $G \times 1$ says only that inner automorphisms keep it. An automorphism keeps it when it is defined without choices, for instance by element orders when $|G|$ and $|H|$ are coprime (part 3 of [[grp.products.aut-of-product-factorwise]]).

<!-- unit: kind=false-statement id=grp.products.false-centreless-product-aut check=attacked,script -->
**False: "if $G$ and $H$ have trivial centre, then $\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$."**

*Why it is tempting.* With trivial centres there are no central automorphisms ([[grp.products.central-automorphisms-of-product]] gives only the identity), and these were what moved a factor in $S_3 \times C_2$.

*Witness.* $G = H = S_3$. $\operatorname{Aut}(S_3) \times \operatorname{Aut}(S_3)$ has order $36$, while $\operatorname{Aut}(S_3 \times S_3)$ has order $72$; Exercise 8 proves this. The swap $(g, h) \mapsto (h, g)$ is one of the $36$ extra automorphisms.

*Where the argument fails.* The central automorphisms are one way to move a factor, not the only way: when $G \cong H$ an automorphism can exchange the two factors. For centreless finite $G$ that is not itself a direct product, part 3 of [[grp.products.aut-of-power]] says the exchanges and the pairs are all there is.

<!-- unit: kind=false-statement id=grp.products.false-cancellation-for-infinite-groups check=attacked -->
**False: "every group is cancellable": "if $A \times G \cong B \times H$ and $G \cong H$, then $A \cong B$, for all groups."**

*Why it is tempting.* It holds whenever all the groups are finite ([[grp.products.cancellation]]), and in the internal form (c) it holds for every group as soon as the two copies of $G$ are the same subgroup ([[grp.products.cancellation-forms-equivalent]]).

*Witness.* Let $K$ be the direct sum of countably many copies of $\mathbb{Z}$ ([[grp.products.direct-sum]]): the sequences $(k_1, k_2, \dots)$ of integers with only finitely many non-zero entries, added entry by entry. The map

$$\mathbb{Z} \times K \to K, \qquad (m, (k_1, k_2, \dots)) \mapsto (m, k_1, k_2, \dots)$$

adds entry by entry, so it is a homomorphism; it keeps the number of non-zero entries finite; and it is bijective, with inverse that splits off the first entry. So $\mathbb{Z} \times K \cong K \cong 1 \times K$, with $K \cong K$, although $\mathbb{Z} \not\cong 1$. So $K$ is not cancellable. Exercise 19 gives a witness of another shape: every element has order at most $2$, the two factors that are cancelled are given as different subgroups of one group (the internal form (c) of [[grp.products.cancellation-forms-equivalent]]), its closing remark turns it into the isomorphism $C_2 \times W \cong W \cong 1 \times W$, in which $A = C_2$ and $B = 1$ are finite and only the cancelled group $W$ is infinite; in that form, with $A$ and $B$ finite, it breaks the first use of finiteness in Proof A rather than the second. (As posed, with $B$ the infinite group of sequences that are $0$ in odd places, it breaks both.)

*Where the arguments fail.* Proof A of [[grp.products.cancellation]] needs finiteness twice, and this witness breaks the second use. Every element of $K$ other than $0$ has infinite order, so a homomorphism from a finite group into $K$ or into $\mathbb{Z}$ is trivial, and $\hom(L, \mathbb{Z}) = \hom(L, 1) = 1$ for every finite $L$. The counts divide perfectly, but [[grp.products.hom-counts-determine-group]] cannot be applied, because $\mathbb{Z}$ is not finite: its Step 3 tests with $L = \mathbb{Z}$. In Exercise 19 the first use breaks: there $\operatorname{Hom}(C_2, G)$ is infinite, and an equation between infinite counts cannot be divided. Proof B cannot start: $K$ has the strictly descending chain $K \supset K_1 \supset K_2 \supset \cdots$ of normal subgroups, where $K_m$ is the set of sequences whose first $m$ entries are $0$, so $K$ fails the descending chain condition that [[grp.series.krull-remak-schmidt]] needs.

## Exercises

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Find the orders of $GL_2(\mathbb{F}_2)$, $GL_2(\mathbb{F}_3)$, $GL_3(\mathbb{F}_2)$ and $GL_2(\mathbb{F}_5)$. Show that $GL_2(\mathbb{F}_2)$ permutes the three non-zero vectors of $\mathbb{F}_2^2$ and that this gives an isomorphism $GL_2(\mathbb{F}_2) \cong S_3$.

<details>
<summary>Solution</summary>

**Answer.** $6$, $48$, $168$, $480$.

By [[grp.products.aut-of-elementary-abelian]] (or [[grp.linear.order-of-gl]]), $|GL_n(\mathbb{F}_p)| = (p^n - 1)(p^n - p) \cdots (p^n - p^{n-1})$. So $|GL_2(\mathbb{F}_2)| = 3 \cdot 2 = 6$, $|GL_2(\mathbb{F}_3)| = 8 \cdot 6 = 48$, $|GL_3(\mathbb{F}_2)| = 7 \cdot 6 \cdot 4 = 168$ and $|GL_2(\mathbb{F}_5)| = 24 \cdot 20 = 480$.

An invertible matrix $M$ sends non-zero vectors to non-zero vectors and is injective, so it permutes the set $X$ of the three non-zero vectors of $\mathbb{F}_2^2$. Since $(MN)v = M(Nv)$, sending $M$ to this permutation is a homomorphism $\rho$ from $GL_2(\mathbb{F}_2)$ to the group of permutations of $X$, which is a copy of $S_3$. If $\rho(M)$ is the identity, then $M e_1 = e_1$ and $M e_2 = e_2$, so $M$ is the identity matrix: $\rho$ is injective. Both groups have $6$ elements, so the injective map $\rho$ is bijective, an isomorphism.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: only injectivity of $\rho$ was proved, and the equal orders gave the rest.

**Where else.** [[grp.products.internal-direct-product]], where the multiplication map is shown injective and onto by counting; [[grp.products.crt]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Count the homomorphisms, and describe them, in each case: (a) from $C_4 \times C_2$ to $C_4$; (b) from $S_3 \times C_2$ to $C_2$; (c) from $C_2 \times C_2$ to $S_3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $8$. (b) $4$. (c) $10$.

All three use [[grp.products.homs-out-of-product]]: a homomorphism out of a product is a pair of homomorphisms out of the factors with commuting images.

(a) The target is abelian, so every pair counts. A homomorphism $C_4 \to C_4$ sends a generator to any of the $4$ elements, and a homomorphism $C_2 \to C_4$ sends a generator to an element $v$ with $2v = 0$, that is $v \in \lbrace 0, 2 \rbrace$ ([[grp.homs.homs-between-cyclic]]). So there are $4 \cdot 2 = 8$, namely $(s, t) \mapsto su + tv$ with $u \in \mathbb{Z}/4$ and $v \in \lbrace 0, 2 \rbrace$.

(b) Again every pair counts. There are two homomorphisms $S_3 \to C_2$, the trivial one and the sign. Indeed a homomorphism $f : S_3 \to C_2$ sends each $3$-cycle, of order $3$, to an element whose order divides both $3$ and $2$, so to $0$; and $f$ is fixed by its values on the generators $(1\,2)$ and $(1\,2\,3)$ ([[grp.homs.determined-on-generators]]), so by $f((1\,2)) \in \lbrace 0, 1 \rbrace$. Both values occur: $0$ gives the trivial map and $1$ the sign. There are also two homomorphisms $C_2 \to C_2$. So there are $4$: $(g, c) \mapsto \epsilon \operatorname{sgn}(g) + \delta c$ with $\epsilon, \delta \in \lbrace 0, 1 \rbrace$, written additively in $C_2$.

(c) A homomorphism $C_2 \to S_3$ is fixed by the image $x$ of the generator, which must satisfy $x^2 = e$: $x$ is $e$ or one of the three transpositions. So pairs of homomorphisms are pairs $(x, y)$ of such elements, and the condition is $xy = yx$. If $x = e$ or $y = e$ the pair commutes: $4 + 4 - 1 = 7$ pairs. If both are transpositions, they commute only when equal, because two different transpositions share exactly one point and their product is a $3$-cycle in one order and its inverse in the other; for example $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$. That gives $3$ more. Total $10$: the trivial homomorphism, and for each transposition $t$ the three homomorphisms onto $\lbrace e, t \rbrace$, given by $(x, y) = (t, e)$, $(e, t)$ and $(t, t)$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]: in (a) and (c) each homomorphism out of a cyclic factor was listed by the possible images of its generator, and in (b) the homomorphisms $S_3 \to C_2$ were fixed by the images of two generators.

**Where else.** [[grp.homs.aut-of-cyclic]]; [[grp.zoo.q8]]; Exercise 4 of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Find all automorphisms of $C_4 \times C_2$ that fix every element of $C_4 \times 1$. Which of them carry $1 \times C_2$ onto a different subgroup?

<details>
<summary>Solution</summary>

**Answer.** Two: the identity and $\psi(s, t) = (s + 2t, t)$. The second carries $1 \times C_2$ onto $\lbrace (0, 0), (2, 1) \rbrace$.

Write the group additively with $a = (1, 0)$ and $b = (0, 1)$, which generate it. An automorphism $\varphi$ fixing $C_4 \times 1$ pointwise has $\varphi(a) = a$, and is then fixed by $\varphi(b)$ ([[grp.homs.determined-on-generators]]). $\varphi(b)$ has order $2$, like $b$; the elements of order $2$ are $(2, 0)$, $(0, 1)$ and $(2, 1)$. It cannot be $(2, 0) = \varphi(2a)$, because $\varphi$ is injective and $b \ne 2a$. So $\varphi(b)$ is $(0, 1)$, which gives the identity, or $(2, 1)$, which gives $\psi$.

$\psi$ is an automorphism. It is the central automorphism of [[grp.products.central-automorphisms-of-product]] for the homomorphism $f : C_2 \to C_4 = Z(C_4)$ with $f(1) = 2$: $\psi(s, t) = (s + f(t), t)$. It sends $(0, 1)$ to $(2, 1)$, so it carries $1 \times C_2$ onto $\lbrace (0, 0), (2, 1) \rbrace$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]: the automorphism was fixed by the image of $b$, and the candidates were the elements of order $2$.

**Where else.** [[grp.homs.aut-of-cyclic]]; Exercise 4 of this lesson; [[grp.products.semidirect-isomorphism-criterion]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find $|\operatorname{Aut}(C_4 \times C_2)|$, and decide which group of order $8$ it is.

<details>
<summary>Solution</summary>

**Answer.** $8$; the group is $D_4$.

Write $C_4 \times C_2$ additively, with generators $a = (1, 0)$ of order $4$ and $b = (0, 1)$ of order $2$. An automorphism $\varphi$ is fixed by $(\varphi(a), \varphi(b))$ ([[grp.homs.determined-on-generators]]).

*Necessary conditions.* $\varphi(a)$ has order $4$: it is one of $(1, 0)$, $(3, 0)$, $(1, 1)$, $(3, 1)$. $\varphi(b)$ has order $2$ and is not in $\langle \varphi(a) \rangle$, since otherwise the image of $\varphi$ would be inside $\langle \varphi(a) \rangle$, of order $4$. For each of the four choices of $x = \varphi(a)$, $2x = (2, 0)$, so $\langle x \rangle$ contains $(2, 0)$, and $\varphi(b)$ must be $(0, 1)$ or $(2, 1)$. That leaves at most $4 \cdot 2 = 8$ candidates.

*Each candidate is an automorphism.* Given $x$ of order $4$ and $y \in \lbrace (0, 1), (2, 1) \rbrace$, the rule $(s, t) \mapsto s x + t y$ is a homomorphism: the target is abelian, and $s \mapsto sx$ and $t \mapsto ty$ are homomorphisms from $\mathbb{Z}/4$ and $\mathbb{Z}/2$ because $4x = 0$ and $2y = 0$ ([[grp.products.homs-out-of-product]]). Its image contains $\langle x \rangle$, with $4$ elements, and $y \notin \langle x \rangle$; so it is a subgroup with more than $4$ elements, and its order divides $8$ ([[grp.cosets.lagrange]]); so it is everything. A map from a finite set onto itself is bijective. So $|\operatorname{Aut}(C_4 \times C_2)| = 8$.

*Which group.* Consider $\psi(s, t) = (s + 2t, t)$, $\chi(s, t) = (-s, t)$ and $\mu(s, t) = (s, s + t)$, three of the eight. Then $\psi \mu (a) = \psi(1, 1) = (3, 1)$ while $\mu \psi (a) = \mu(1, 0) = (1, 1)$, so the group is not abelian. $\psi$ and $\chi$ are different and each has order $2$: $\psi^2(s, t) = (s + 4t, t) = (s, t)$ and $\chi^2(s, t) = (s, t)$. The non-abelian groups of order $8$ are $D_4$ and $Q_8$ ([[grp.classification.order-8]]), and $Q_8$ has only one element of order $2$. So $\operatorname{Aut}(C_4 \times C_2) \cong D_4$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] to bound the number of automorphisms by the candidates for $\varphi(a)$ and $\varphi(b)$; [[tech.count-by-successive-choices]] for the count $4 \cdot 2$, where the options for $\varphi(b)$ depend on the choice of $\varphi(a)$.

**Where else.** [[grp.homs.automorphism-group]]; [[grp.linear.order-of-gl]]; Exercise 12 of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.05 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 5.** The following argument claims that $C_4 \times C_2$ has $12$ automorphisms. Here $a = (1, 0)$ and $b = (0, 1)$. Find the step that is wrong, and say why.

1. An automorphism $\varphi$ is fixed by $\varphi(a)$ and $\varphi(b)$, because $a$ and $b$ generate the group.
2. $\varphi(a)$ has order $4$ and $\varphi(b)$ has order $2$, because an automorphism preserves orders.
3. The group has $4$ elements of order $4$ and $3$ elements of order $2$.
4. For any $x$ of order $4$ and any $y$ of order $2$, the rule $(s, t) \mapsto sx + ty$ is a homomorphism, because the group is abelian, $4x = 0$ and $2y = 0$.
5. A homomorphism from a finite group to itself that sends each generator to an element of the same order is bijective.
6. So there are $4 \times 3 = 12$ automorphisms.

<details>
<summary>Solution</summary>

**Answer.** Step 5 is wrong.

Steps 1 to 4 are true. Step 5 is false: take $x = (1, 0)$ and $y = (2, 0)$. The homomorphism $(s, t) \mapsto s x + t y = (s + 2t, 0)$ sends $a$ to an element of order $4$ and $b$ to an element of order $2$, but its image is $C_4 \times 0$, with $4$ elements, so it is not bijective. The argument chose $\varphi(a)$ and $\varphi(b)$ independently, as if each generator could go anywhere of the right order. The second image must also avoid the subgroup generated by the first, so that together they generate. For every $x$ of order $4$, $2x = (2, 0)$, so the choice $y = (2, 0)$ is bad for every $x$: exactly $4$ of the $12$ homomorphisms are not bijective, and $12 - 4 = 8$ is the correct count (Exercise 4).

**Techniques.** None from the registry; the flaw is found with one witness.

**Where else.** The same oversight is ruled out in [[grp.products.aut-of-elementary-abelian]] (part 3) and in [[grp.homs.false-two-generators-free-choice]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** For each group, find the order of its automorphism group and write the automorphism group as a product of cyclic and symmetric groups: (a) $C_2 \times C_3 \times C_5$; (b) $C_6 \times C_2$; (c) $C_{12} \times C_5$.

<details>
<summary>Solution</summary>

**Answer.** (a) Order $8$, $C_2 \times C_4$. (b) Order $12$, $C_2 \times S_3$. (c) Order $16$, $C_2 \times C_2 \times C_4$.

The tool is part 3 of [[grp.products.aut-of-product-factorwise]]: for finite groups of coprime orders, $\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$. First split each group into factors of coprime prime power orders, using $C_{mn} \cong C_m \times C_n$ for coprime $m, n$ ([[grp.products.crt]]) and regrouping factors ([[grp.products.product-commutative-associative]]). Also $\operatorname{Aut}(C_n)$ is the unit group of $\mathbb{Z}/n$ ([[grp.homs.aut-of-cyclic]]): $\operatorname{Aut}(C_2)$ is trivial, $\operatorname{Aut}(C_3) \cong C_2$, $\operatorname{Aut}(C_4) \cong C_2$ (the units $1, 3$), and $\operatorname{Aut}(C_5) \cong C_4$ (the units $1, 2, 3, 4$ are the powers of $2$).

(a) $C_2 \times C_3 \times C_5 = C_2 \times (C_3 \times C_5)$ with coprime orders $2$ and $15$, and $C_3 \times C_5$ has coprime orders $3$ and $5$. So the automorphism group is $1 \times C_2 \times C_4 \cong C_2 \times C_4$, of order $8$.

(b) $C_6 \times C_2 \cong C_3 \times C_2 \times C_2 \cong C_3 \times (C_2 \times C_2)$, with coprime orders $3$ and $4$. So the automorphism group is $\operatorname{Aut}(C_3) \times \operatorname{Aut}(C_2 \times C_2) \cong C_2 \times S_3$ ([[grp.products.eg-aut-of-klein]]), of order $12$.

(c) $C_{12} \times C_5 \cong C_4 \times C_3 \times C_5$, with pairwise coprime orders. So the automorphism group is $C_2 \times C_2 \times C_4$, of order $16$. (It is also the unit group of $\mathbb{Z}/60$, since $C_{12} \times C_5 \cong C_{60}$, and that unit group has $16$ elements.)

**Techniques.** [[tech.argue-one-prime-at-a-time]]: each group was split into its parts of prime power order, the automorphisms were found part by part, and the answers were multiplied.

**Where else.** [[grp.abelian.primary-decomposition]]; [[grp.products.crt-units]]; Exercise 15 of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.07 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 7.** True or false: if $\operatorname{Aut}(G)$ and $\operatorname{Aut}(H)$ are abelian, then $\operatorname{Aut}(G \times H)$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** False.

Take $G = H = C_2$. $\operatorname{Aut}(C_2)$ is trivial, hence abelian, but $\operatorname{Aut}(C_2 \times C_2) \cong S_3$ ([[grp.products.eg-aut-of-klein]]) is not abelian. The statement is true when $G$ and $H$ are finite of coprime orders, since then $\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$ (part 3 of [[grp.products.aut-of-product-factorwise]]), a product of abelian groups.

**Techniques.** None from the registry; the smallest case is a witness.

**Where else.** [[grp.homs.false-aut-of-product]]; [[grp.homs.false-aut-of-abelian-is-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.08 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 8.** (a) Show that for every non-trivial group $G$, the automorphisms of $G \times G$ of the form $\alpha \times \beta$ with $\alpha, \beta \in \operatorname{Aut}(G)$ form a proper subgroup of $\operatorname{Aut}(G \times G)$.

(b) Let $W = S_3 \times S_3$. Show that the only normal subgroups of $W$ isomorphic to $S_3$ are $F_1 = S_3 \times 1$ and $F_2 = 1 \times S_3$. Deduce that $|\operatorname{Aut}(W)| = 72$, so that the subgroup in (a) has index $2$ when $G = S_3$.

<details>
<summary>Solution</summary>

(a) The swap $\sigma(g, h) = (h, g)$ is an automorphism of $G \times G$ ([[grp.products.product-commutative-associative]], part 1). Choose $g \ne e$ in $G$. Then $\sigma(g, e) = (e, g) \notin G \times 1$. By part 2 of [[grp.products.aut-of-product-factorwise]], the maps $\alpha \times \beta$ carry $G \times 1$ into itself, so $\sigma$ is not one of them.

(b) *The normal subgroups.* $F_1$ and $F_2$ are normal and isomorphic to $S_3$. Let $N \trianglelefteq W$ with $N \cong S_3$. The intersections $N \cap F_1$ and $N \cap F_2$ are normal in $W$, being intersections of normal subgroups, and they meet only in the identity, since $F_1 \cap F_2$ is trivial.

Suppose $N \cap F_1$ is trivial. For $n \in N$ and $f \in F_1$, the element $n f n^{-1} f^{-1}$ lies in $N$ (it is $n \cdot (f n^{-1} f^{-1})$ and $f n^{-1} f^{-1} \in N$) and in $F_1$ (it is $(n f n^{-1}) \cdot f^{-1}$ and $n f n^{-1} \in F_1$). So it is $e$, and $N$ commutes elementwise with $F_1$. The elements of $W$ commuting with every element of $F_1$ form $Z(S_3) \times S_3$ ([[grp.products.centre-of-product]], part 1, intersected over all $(g, e)$), which is $F_2$ since $Z(S_3)$ is trivial. So $N \subseteq F_2$, and both have $6$ elements, so $N = F_2$. In the same way, if $N \cap F_2$ is trivial then $N = F_1$.

Suppose both intersections are non-trivial. $N \cap F_1$ is a non-trivial normal subgroup of $W$ inside $F_1$, so its image under $p_1$ is a non-trivial normal subgroup of $S_3$, which is $A_3$ or $S_3$; so $|N \cap F_1| \ge 3$, and likewise $|N \cap F_2| \ge 3$. The two are normal subgroups of $N$ meeting only in the identity, so their product is a subgroup of $N$ with $|N \cap F_1| \cdot |N \cap F_2| \ge 9$ elements ([[grp.products.internal-direct-product]]). But $|N| = 6$. This case is impossible.

*The count.* An automorphism $\varphi$ of $W$ carries normal subgroups isomorphic to $S_3$ to normal subgroups isomorphic to $S_3$, so it permutes $\lbrace F_1, F_2 \rbrace$. If it fixes both, it is $\alpha \times \beta$ with $\alpha, \beta \in \operatorname{Aut}(S_3)$ (part 2 of [[grp.products.aut-of-product-factorwise]]); there are $6 \cdot 6 = 36$ of these ([[grp.homs.aut-of-s3]]). If it exchanges them, $\sigma \circ \varphi$ fixes both, so $\varphi = \sigma \circ (\alpha \times \beta)$ for some $\alpha, \beta$, using $\sigma^{-1} = \sigma$. The two sets are disjoint, since one keeps $F_1$ and the other does not, and each has $36$ elements. So $|\operatorname{Aut}(W)| = 72$, and the subgroup of maps $\alpha \times \beta$ has index $2$.

**Techniques.** [[tech.trap-a-commutator-in-two-normal-subgroups]]: the commutator of $n \in N$ and $f \in F_1$ was placed in $N \cap F_1$.

**Where else.** [[grp.products.normal-trivial-intersection-commute]]; [[grp.products.goursat]]; the proof of [[grp.products.aut-of-power]], part 2, which uses a commutator with one factor in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $p$ be prime and $n \ge 1$. (a) Show that for any two non-zero elements $v, w$ of $C_p^n$ there is an automorphism sending $v$ to $w$, and that for any two $n$-tuples that generate $C_p^n$ there is exactly one automorphism sending the first to the second, entry by entry. (b) Show that $C_p^n$ has exactly $(p^n - 1)/(p - 1)$ subgroups of order $p$.

<details>
<summary>Solution</summary>

Write $V = C_p^n$ additively, with $e_1, \dots, e_n$ as in [[grp.products.aut-of-elementary-abelian]].

(a) First, any non-zero $v$ is the first entry of a tuple $(x_1, \dots, x_n)$ with $x_1 = v$ and $x_k \notin \langle x_1, \dots, x_{k-1} \rangle$ for every $k$: choose $x_2, \dots, x_n$ in turn, which is possible because $\langle x_1, \dots, x_{k-1} \rangle$ has $p^{k-1} < p^n$ elements (Step 2 of Proof B of that theorem). By part 3 of the theorem there is an automorphism $\theta$ with $\theta(e_k) = x_k$, in particular $\theta(e_1) = v$. Likewise there is an automorphism $\theta'$ with $\theta'(e_1) = w$. Then $\theta' \circ \theta^{-1}$ is an automorphism sending $v$ to $w$.

An $n$-tuple $(x_1, \dots, x_n)$ generates $V$ exactly when it satisfies the condition of part 3: if it fails the condition, Step 2 of Proof B shows it generates at most $p^{n-1}$ elements, and if it satisfies it, it generates $p^n$. So for two generating tuples $(x_1, \dots, x_n)$ and $(y_1, \dots, y_n)$ there are automorphisms $\theta_x$ and $\theta_y$ with $\theta_x(e_k) = x_k$ and $\theta_y(e_k) = y_k$ for every $k$, and $\theta_y \circ \theta_x^{-1}$ sends each $x_k$ to $y_k$. It is the only such automorphism, since an automorphism is fixed by the images of the generators $x_1, \dots, x_n$ ([[grp.homs.determined-on-generators]]).

(b) Every non-zero element has order $p$, so it generates a subgroup of order $p$. Every subgroup of order $p$ is cyclic, generated by each of its $p - 1$ non-zero elements, and two different subgroups of order $p$ meet only in $0$, since their intersection is a subgroup of each, so of order dividing $p$ ([[grp.cosets.lagrange]]), and not equal to either. So the $p^n - 1$ non-zero elements fall into disjoint sets of $p - 1$, one for each subgroup of order $p$, and there are $(p^n - 1)/(p - 1)$ such subgroups. For $n = 2$ this is $p + 1$, which agrees with the count found by other means in [[grp.products.subgroups-of-cp-squared]]; nothing here depends on it.

**Techniques.** [[tech.partition-and-compare-sizes]]: in (b) the non-zero elements were split into disjoint pieces of equal size $p - 1$.

**Where else.** [[grp.cosets.lagrange]]; [[grp.pgroups.elementary-abelian-subgroup-count]]; [[grp.actions.orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.10 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 10.** The following proof counts the automorphisms of $V = C_p^n$, written additively. One step is missing. Supply it.

1. An automorphism $\varphi$ is fixed by the tuple $(\varphi(e_1), \dots, \varphi(e_n))$, and a tuple $(v_1, \dots, v_n)$ arises in this way exactly when $v_k \notin \langle v_1, \dots, v_{k-1} \rangle$ for each $k$.
2. Choose $v_1, \dots, v_n$ in turn. There are $p^n - 1$ choices for $v_1$, the non-zero elements.
3. Suppose $v_1, \dots, v_{k-1}$ have been chosen. *[missing step]*
4. Multiplying, $|\operatorname{Aut}(V)| = (p^n - 1)(p^n - p) \cdots (p^n - p^{n-1})$.

<details>
<summary>Solution</summary>

**Answer.** There are exactly $p^n - p^{k-1}$ choices for $v_k$, because $W = \langle v_1, \dots, v_{k-1} \rangle$ has exactly $p^{k-1}$ elements and $v_k$ may be any element of $V$ outside $W$.

Why $|W| = p^{k-1}$: the earlier choices satisfy the condition of line 1. Adjoining $v_j$ to $W_{j-1} = \langle v_1, \dots, v_{j-1} \rangle$, where $v_j \notin W_{j-1}$, multiplies the size by $p$: the subgroup $\langle v_j \rangle$ has order $p$ and meets $W_{j-1}$ in a subgroup of $\langle v_j \rangle$, so of order dividing $p$ ([[grp.cosets.lagrange]]), that does not contain $v_j$, so only in $0$; hence the elements $w + x v_j$ with $w \in W_{j-1}$ and $x \in \mathbb{Z}/p$ are all different, and they make up $W_j$. Starting from $|W_0| = 1$, after $k - 1$ steps $|W_{k-1}| = p^{k-1}$.

**Techniques.** [[tech.count-by-successive-choices]]: the automorphisms were counted as tuples built one entry at a time.

**Where else.** [[grp.linear.order-of-gl]]; [[grp.permutations.conjugacy-is-cycle-type]]; Exercise 12 of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Show that every endomorphism of $\mathbb{Z} \times \mathbb{Z}$ is $(m, n) \mapsto (am + bn,\ cm + dn)$ for exactly one choice of integers $a, b, c, d$, that composing endomorphisms multiplies their integer matrices, and that the endomorphism is an automorphism exactly when $ad - bc = \pm 1$.

<details>
<summary>Solution</summary>

Apply [[grp.products.endomorphisms-as-matrices]] with $A = B = \mathbb{Z}$. Its entries are homomorphisms $\mathbb{Z} \to \mathbb{Z}$. A homomorphism $f : \mathbb{Z} \to \mathbb{Z}$ is fixed by $k = f(1)$, since $f(m) = m f(1)$ for every integer $m$ (by the laws of exponents in additive notation), and every $k$ occurs, since $m \mapsto km$ is a homomorphism. Under this, composition of homomorphisms is multiplication of the integers $k$ ($m \mapsto k(lm) = (kl)m$) and their sum is addition. So an endomorphism of $\mathbb{Z} \times \mathbb{Z}$ is the same as a $2 \times 2$ integer matrix $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, acting by the formula of the exercise, and by part 2 of the theorem composition is the product of matrices.

By part 3, the endomorphism is an automorphism exactly when $M$ has an inverse integer matrix $N$, with $MN = NM = I$. If so, $\det M \cdot \det N = \det I = 1$, since the determinant of a product of matrices is the product of their determinants; both are integers, so $\det M = \pm 1$. Conversely, if $ad - bc = \epsilon$ with $\epsilon = \pm 1$, then $N = \epsilon \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$ has integer entries, and multiplying out gives $MN = NM = \epsilon^2 I = I$.

**Techniques.** None from the registry; the solution applies the matrix theorem and the multiplicativity of the determinant.

**Where else.** [[grp.abelian.smith-normal-form]], where integer matrices with an integer inverse are used to change bases of $\mathbb{Z}^n$; [[grp.linear.eg-integer-matrices]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.12 form=compute marking=rule level=3 check=attacked -->
**Exercise 12.** (a) For a prime $p$, find $|\operatorname{Aut}(C_p \times C_{p^2})|$. (b) Find $|\operatorname{Aut}(C_4 \times C_4)|$.

<details>
<summary>Solution</summary>

**Answer.** (a) $p^3 (p - 1)^2$; for instance $8$ when $p = 2$ and $108$ when $p = 3$. (b) $96$.

(a) Write $G = \mathbb{Z}/p \oplus \mathbb{Z}/p^2$, with generators $a = (1, 0)$ of order $p$ and $b = (0, 1)$ of order $p^2$. An automorphism is fixed by $(x, y) = (\varphi(a), \varphi(b))$ ([[grp.homs.determined-on-generators]]).

*Which pairs occur.* If $px = 0$ and $p^2 y = 0$, then $(s, t) \mapsto s x + t y$ is a well-defined homomorphism ([[grp.homs.homs-from-cyclic]] for each factor, and [[grp.products.homs-out-of-product]] since $G$ is abelian), and it sends $a, b$ to $x, y$. It is bijective exactly when it is onto, $G$ being finite, that is, when $\langle x, y \rangle = G$. For an automorphism, $y$ must have order $p^2$ and $x$ must lie outside $\langle y \rangle$, else the image lies in $\langle y \rangle$ of order at most $p^2 < p^3$. Conversely, if $y$ has order $p^2$, $px = 0$ and $x \notin \langle y \rangle$, then $\langle x \rangle$ has order $p$ and meets $\langle y \rangle$ in a proper subgroup of $\langle x \rangle$, whose order divides $p$ ([[grp.cosets.lagrange]]) and is less than $p$, so only in $0$; so $\langle x, y \rangle$ has $p \cdot p^2 = p^3$ elements and is $G$.

*The count.* An element $(s, t)$ has order $p^2$ exactly when $t$ is not divisible by $p$ (its order is $\operatorname{lcm}$ of the orders of $s$ and $t$, and $s$ has order at most $p$): $p \cdot (p^2 - p) = p^3 - p^2$ choices for $y$. The elements with $px = 0$ are the $(s, t)$ with $p \mid t$: $p \cdot p = p^2$ of them. Of these, exactly $p$ lie in $\langle y \rangle$, namely the elements of the cyclic group $\langle y \rangle$ of order $p^2$ whose order divides $p$. So $x$ has $p^2 - p$ choices, whatever $y$ is. The number of automorphisms is $(p^3 - p^2)(p^2 - p) = p^3 (p - 1)^2$.

(b) Write $G = \mathbb{Z}/4 \oplus \mathbb{Z}/4$ and $2G = \lbrace 2g : g \in G \rbrace = \lbrace (s, t) : s, t \text{ even} \rbrace$, of order $4$. Any pair $(x, y)$ gives an endomorphism $(s, t) \mapsto sx + ty$, since $4x = 4y = 0$; it is an automorphism exactly when $\langle x, y \rangle = G$. Claim: $\langle x, y \rangle = G$ exactly when the images of $x$ and $y$ in $G/2G \cong \mathbb{F}_2^2$ form a basis. If $\langle x, y \rangle = G$, the images generate $G/2G$, and two generating vectors of $\mathbb{F}_2^2$ form a basis. Conversely, if the images form a basis, then $G = S + 2G$ with $S = \langle x, y \rangle$; doubling, $2G = 2S + 4G = 2S \subseteq S$; so $G = S + 2G \subseteq S$. There are $6$ ordered bases of $\mathbb{F}_2^2$ ([[grp.products.eg-aut-of-klein]]), and each vector of $G/2G$ is the image of $4$ elements of $G$. So there are $6 \cdot 4 \cdot 4 = 96$ automorphisms.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] to reduce automorphisms to pairs of images; [[tech.count-by-successive-choices]] for $y$ and then $x$ in (a).

**Where else.** [[grp.pgroups.burnside-basis]], where generating a $p$-group is tested modulo a subgroup in the same way as in (b); [[grp.linear.order-of-gl]]; Exercise 4 of this lesson, which is the case $p = 2$ of (a).

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $S$ be a non-abelian simple group and $\pi : G \times H \to S$ a surjective homomorphism. Show that $\pi$ is trivial on $G \times 1$ or on $1 \times H$. Show by an example that this fails when $S = C_2$.

<details>
<summary>Solution</summary>

Put $M = \pi(G \times 1)$ and $N = \pi(1 \times H)$. Both are normal in $S$, because $G \times 1$ and $1 \times H$ are normal in $G \times H$ and a surjective homomorphism carries normal subgroups to normal subgroups ([[grp.homs.image-of-normal-subgroup]]). They commute elementwise, because $G \times 1$ and $1 \times H$ do ([[grp.products.factors-in-product]], parts 2 and 3, which also give the normality used above and $(G \times 1)(1 \times H) = G \times H$). And $MN = \pi\big((G \times 1)(1 \times H)\big) = \pi(G \times H) = S$.

$S$ is simple, so each of $M$ and $N$ is $\lbrace e \rbrace$ or $S$. If both were $S$, then $S$ would commute elementwise with itself, that is, $S$ would be abelian, which it is not. So $M$ or $N$ is trivial: $\pi$ is trivial on $G \times 1$ or on $1 \times H$. (Both cannot be trivial, since then $S = MN$ would be trivial, and a simple group is not.) So $\pi$ factors through $p_1$ or through $p_2$.

For $S = C_2$, the map $C_2 \times C_2 \to C_2$, $(x, y) \mapsto x + y$, is a surjective homomorphism that is non-trivial on both factors. The argument above breaks at the last step: $M = N = C_2$, which is possible because $C_2$ commutes with itself.

**Techniques.** None from the registry; the solution uses that a simple group has only two normal subgroups and that a group commuting elementwise with itself is abelian.

**Where else.** [[grp.products.goursat]]; [[grp.homs.homs-from-simple]]; the proof of [[grp.products.aut-of-power]], part 2.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** (a) Show that $Z(G) \times Z(H)$ is a characteristic subgroup of $G \times H$. (b) Show that $G \times 1$ need not be characteristic. (c) Show that $G \times 1$ is characteristic in each of these cases: $G$ and $H$ finite of coprime orders; $G$ equal to its own derived subgroup and $H$ abelian.

<details>
<summary>Solution</summary>

(a) $Z(G \times H) = Z(G) \times Z(H)$ ([[grp.products.centre-of-product]], part 3), and the centre of any group is characteristic ([[grp.homs.centre-characteristic]]): if $z$ is central and $\varphi$ an automorphism, then for every $x$, $\varphi(z) x = \varphi(z \varphi^{-1}(x)) = \varphi(\varphi^{-1}(x) z) = x \varphi(z)$.

(b) In $C_2 \times C_2$ the swap carries $C_2 \times 0$ onto $0 \times C_2$ ([[grp.products.false-automorphisms-preserve-factors]]).

(c) *Coprime orders.* $G \times 1$ is the only subgroup of $G \times H$ of order $|G|$: a subgroup $S$ of that order has $x^{|G|} = e$ for every $x \in S$ ([[grp.cosets.lagrange]]), and the elements with $x^{|G|} = e$ are exactly those of $G \times 1$ (part 3 of [[grp.products.aut-of-product-factorwise]]); so $S \subseteq G \times 1$, with equal orders. An automorphism carries $G \times 1$ to a subgroup of the same order, so to itself.

*$G$ perfect, $H$ abelian.* The derived subgroup of $G \times H$ is $G' \times H'$ ([[grp.products.centre-of-product]], part 4), which is $G \times 1$ when $G' = G$ and $H' = 1$. The derived subgroup of any group is characteristic: an automorphism $\varphi$ sends a commutator $x y x^{-1} y^{-1}$ to the commutator $\varphi(x) \varphi(y) \varphi(x)^{-1} \varphi(y)^{-1}$, so it carries the set of commutators into itself, and therefore the subgroup they generate. For example, $A_5$ is simple and not abelian, so its derived subgroup is a normal subgroup other than $\lbrace e \rbrace$ and equals $A_5$; hence $A_5 \times 1$ is characteristic in $A_5 \times C_2$.

**Techniques.** [[tech.show-normal-by-uniqueness]]: in the coprime case of (c), $G \times 1$ is characteristic because it is the only subgroup of its order. The perfect case of (c) uses a different move: the subgroup is the derived subgroup, defined from the group operation alone.

**Where else.** [[grp.homs.characteristic-subgroup]]; [[grp.sylow.normal-iff-unique]]; [[grp.products.aut-of-coprime-product]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.15 form=explore marking=judged level=3 check=attacked -->
**Exercise 15.** For which finite abelian groups is the automorphism group abelian? Compute $\operatorname{Aut}(C_m \times C_n)$, or at least decide whether it is abelian, for small $m$ and $n$; state a conjecture covering all finite abelian groups; prove it or refute it.

<details>
<summary>Solution</summary>

*Data.* For $C_m \times C_n$: if $\gcd(m, n) = 1$ the group is cyclic of order $mn$ ([[grp.products.crt]]) and its automorphism group is the unit group of $\mathbb{Z}/mn$ ([[grp.homs.aut-of-cyclic]]), which is abelian. If $\gcd(m, n) > 1$ the small cases are non-abelian: $\operatorname{Aut}(C_2 \times C_2) \cong S_3$, $\operatorname{Aut}(C_2 \times C_4) \cong D_4$ (Exercise 4), $\operatorname{Aut}(C_3 \times C_3) \cong GL_2(\mathbb{F}_3)$, $\operatorname{Aut}(C_2 \times C_6) \cong C_2 \times S_3$ (Exercise 6). For $1 \le m \le n \le 8$ with $mn \le 40$ the pattern holds without exception: abelian exactly when $\gcd(m, n) = 1$.

*Conjecture.* A finite abelian group has abelian automorphism group exactly when it is cyclic.

*Proof.* Cyclic groups have abelian automorphism groups, as above. Let $A$ be finite abelian and not cyclic, written additively. $A$ is the direct sum of its $p$-parts $A_p$ ([[grp.abelian.primary-decomposition]]), and if every $A_p$ were cyclic then $A$ would be a product of cyclic groups of pairwise coprime orders, hence cyclic ([[grp.products.product-of-cyclics-cyclic-iff]]). So some $A_p$ is not cyclic, and by the structure theorem ([[grp.abelian.finite-structure]]) it has two cyclic direct summands. So $A = U \oplus V \oplus R$ with $U \cong \mathbb{Z}/p^a$, $V \cong \mathbb{Z}/p^b$, $1 \le a \le b$, and $R$ the rest. Let $i : U \to V$ send $1$ to $p^{b - a}$, and $r : V \to U$ send $1$ to $1$; both are well-defined homomorphisms, since $p^a \cdot p^{b-a} = p^b$ is $0$ in $V$ and $p^b$ is a multiple of $p^a$. Define

$$X(u, v, w) = (u + r(v),\ v,\ w), \qquad Y(u, v, w) = (u,\ v + i(u),\ w) .$$

These are homomorphisms, and $X$ and $Y$ are automorphisms, with inverses given by $-r$ and $-i$ in place of $r$ and $i$. Now $XY(0, 1, 0) = X(0, 1, 0) = (1, 1, 0)$, while $YX(0, 1, 0) = Y(1, 1, 0) = (1, 1 + p^{b-a}, 0)$. Since $b - a < b$, $p^{b-a}$ is not $0$ in $\mathbb{Z}/p^b$, so $XY \ne YX$ and $\operatorname{Aut}(A)$ is not abelian. In the language of [[grp.products.endomorphisms-as-matrices]], $X$ and $Y$ are the two "elementary" matrices with $r$ and $i$ off the diagonal, and $r \circ i \ne 0$ or $i \circ r \ne 0$ is what stops them commuting.

*What else a reader might find.* Finiteness is needed: $\mathbb{Q}$ under addition is abelian and not cyclic, yet its automorphisms are the maps $x \mapsto qx$ with $q \ne 0$ rational, which form an abelian group. The proof above breaks because $\mathbb{Q}$ has no non-trivial direct summands at all. Another line of development: describe $\operatorname{Aut}(C_m \times C_n)$ completely as a group of $2 \times 2$ arrays and find its order.

**Techniques.** [[tech.argue-one-prime-at-a-time]]: the question was reduced to one $p$-part; [[tech.test-against-infinite-groups]]: the closing remark tests the conjecture against $\mathbb{Q}$.

**Where else.** Exercise 6 of this lesson; [[grp.abelian.finite-structure]]; [[grp.zoo.q-and-q-mod-z]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.16 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 16.** $GL_2(\mathbb{F}_3)$, the automorphism group of $C_3 \times C_3$, permutes the subgroups of order $3$ of $C_3 \times C_3$. How many such subgroups are there? Find the kernel and the image of the resulting homomorphism into a symmetric group.

<details>
<summary>Solution</summary>

**Answer.** Four subgroups; kernel $\lbrace I, -I \rbrace$; image all of $S_4$. So $GL_2(\mathbb{F}_3) / \lbrace \pm I \rbrace \cong S_4$.

The number of subgroups of order $3$ is $(9 - 1)/(3 - 1) = 4$ (Exercise 9); they are the lines through $0$ in $\mathbb{F}_3^2$, spanned by $(1, 0)$, $(0, 1)$, $(1, 1)$, $(1, 2)$. An automorphism carries a subgroup of order $3$ to a subgroup of order $3$, and composing automorphisms composes their effects, so this is a homomorphism $\rho : GL_2(\mathbb{F}_3) \to S_4$.

*Kernel.* $M$ is in the kernel when it carries each line to itself, that is, when every non-zero vector is sent to a multiple of itself. Then $M e_1 = \lambda e_1$, $M e_2 = \mu e_2$ and $M(e_1 + e_2) = \nu (e_1 + e_2)$ for some non-zero $\lambda, \mu, \nu$. The last gives $\lambda e_1 + \mu e_2 = \nu e_1 + \nu e_2$, so $\lambda = \nu = \mu$, and $M = \lambda I$ with $\lambda \in \lbrace 1, 2 \rbrace$. Both scalar matrices do fix every line. So the kernel is $\lbrace I, 2I \rbrace = \lbrace I, -I \rbrace$.

*Image.* By [[grp.homs.first-isomorphism]] the image has order $48 / 2 = 24 = |S_4|$, so it is all of $S_4$.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: the image was shown to be all of $S_4$ by its order alone.

**Where else.** [[grp.linear.projective-groups]]; [[grp.linear.exceptional-isomorphisms]]; Exercise 1 of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** For each of the groups $C_2$, $C_4$ and $V_4$, count the homomorphisms from it into $D_4$ and into $Q_8$, and count the injective ones. Which of the three counts of all homomorphisms already tell $D_4$ and $Q_8$ apart?

<details>
<summary>Solution</summary>

**Answer.**

| From | into $D_4$: all | injective | into $Q_8$: all | injective |
|---|---|---|---|---|
| $C_2$ | $6$ | $5$ | $2$ | $1$ |
| $C_4$ | $8$ | $2$ | $8$ | $6$ |
| $V_4$ | $28$ | $12$ | $4$ | $0$ |

The counts from $C_2$ and from $V_4$ tell the groups apart; the count from $C_4$ does not, though its injective count does.

A homomorphism from $C_n$ is the choice of an element $x$ with $x^n = e$, and it is injective exactly when $x$ has order $n$ ([[grp.homs.homs-from-cyclic]]). In $D_4$ (rotations $e, r, r^2, r^3$ and four reflections) the identity has order $1$, $r^2$ and the four reflections order $2$, and $r, r^3$ order $4$. In $Q_8$, $1$ has order $1$, $-1$ order $2$, and $\pm i, \pm j, \pm k$ order $4$.

*From $C_2$.* $D_4$: $1 + 5 = 6$, of which $5$ injective. $Q_8$: $2$, of which $1$.

*From $C_4$.* Every element of either group satisfies $x^4 = e$, so $8$ each; injective: $2$ into $D_4$, $6$ into $Q_8$.

*From $V_4 = C_2 \times C_2$.* By [[grp.products.homs-out-of-product]], homomorphisms are pairs $(x, y)$ with $x^2 = y^2 = e$ and $xy = yx$. In $Q_8$, $x, y \in \lbrace \pm 1 \rbrace$: $4$ pairs, none injective, since an injective one needs $3$ elements of order $2$. In $D_4$ the elements with $x^2 = e$ are $e$, $r^2$ and the four reflections. The number of such $y$ commuting with a given $x$ is $6$ for $x = e$ and for $x = r^2$ (which is central), and $4$ for each reflection $x$ (namely $e$, $r^2$, $x$ and $r^2 x$; the other two reflections do not commute with $x$). Total $6 + 6 + 4 \cdot 4 = 28$. An injective homomorphism is an isomorphism onto a subgroup isomorphic to $V_4$; $D_4$ has two such subgroups, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, and each is the image of $|\operatorname{Aut}(V_4)| = 6$ of them ([[grp.homs.aut-of-v4]]): $12$.

**Techniques.** [[tech.distinguish-by-an-invariant]]: the number of homomorphisms from a fixed group is preserved by isomorphisms, and it differs here.

**Where else.** [[grp.homs.eg-telling-groups-apart]]; [[grp.products.hom-counts-determine-group]], which says that these counts, over all test groups, always tell finite groups apart; [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.18 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 18.** Put lines into an order that proves: *if $A$ and $B$ are finite groups, $n \ge 1$, and $A^n \cong B^n$, then $A \cong B$.* Here $\hom(L, X)$ is the number of homomorphisms $L \to X$. Two lines do not belong.

- **A.** Let $L$ be any finite group.
- **B.** An isomorphism $\theta : A^n \to B^n$ gives a bijection $f \mapsto \theta \circ f$ from the homomorphisms $L \to A^n$ to the homomorphisms $L \to B^n$, so the two sets have the same size.
- **C.** A homomorphism into a product of $n$ factors is an $n$-tuple of homomorphisms into the factors, so the equality of sizes just found reads $\hom(L, A)^n = \hom(L, B)^n$.
- **D.** Both counts are at least $1$, because the trivial homomorphism exists, and $t \mapsto t^n$ is strictly increasing on positive whole numbers; so $\hom(L, A) = \hom(L, B)$.
- **E.** This holds for every finite group $L$, and $A$ and $B$ are finite, so $A \cong B$ by the theorem that homomorphism counts determine a finite group.
- **X.** Composing the isomorphism $A^n \to B^n$ with the inclusion of $A$ in the first place and the projection of $B^n$ onto its first factor gives an isomorphism $A \to B$.
- **Y.** Each count $\hom(L, A)$ divides $|A|$, by Lagrange's theorem.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E. Lines X and Y do not belong.

Line C is the $n$-factor form of the universal property of the product ([[x.grp.products.direct-product.10]], part (a)).

The order is forced: B uses the $L$ of A; C rewrites the equation that B produces; D starts from the equation of C; E needs D for every $L$. This is part 2 of Proof A of [[grp.products.cancellation]].

X is false. For $A = B = C_2$ and $n = 2$, take $\theta$ to be the swap of the two coordinates: the composite sends $a$ to the first coordinate of $\theta(a, e) = (e, a)$, which is $e$, so it is the trivial map, not an isomorphism. Y is false: $\hom(C_2, D_4) = 6$ (Exercise 17), which does not divide $|D_4| = 8$. Neither is needed.

**Techniques.** [[tech.map-into-a-product-by-components]]: line C counts homomorphisms into $A^n$ as $n$-tuples of homomorphisms into $A$.

**Where else.** [[grp.products.cancellation.proof-divide-the-hom-counts]]; [[grp.products.crt]]; [[grp.cosets.poincare]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.19 form=prove marking=judged level=2 check=attacked -->
**Exercise 19.** Let $W$ be the group of sequences $(x_1, x_2, x_3, \dots)$ with entries in $\mathbb{Z}/2$ and only finitely many entries equal to $1$, added entry by entry: the direct sum of countably many copies of $C_2$ ([[grp.products.direct-sum]]). Let $a_i \in W$ have $1$ in place $i$ and $0$ elsewhere, so each $\langle a_i \rangle$ has order $2$. Define the subgroups

- $A = \langle a_1 \rangle$;
- $G$, the sequences with $x_1 = 0$, which is the subgroup generated by the $a_i$ with $i \ge 2$;
- $B$, the sequences with $x_i = 0$ for every odd $i$, generated by the $a_i$ with $i$ even;
- $H$, the sequences with $x_i = 0$ for every even $i$, generated by the $a_i$ with $i$ odd.

(a) Show that $W$ is the internal direct product of $A$ and $G$, and also of $B$ and $H$. (b) Show that $G \cong H$, and deduce that $A \times G \cong B \times H$. (c) Show that $A \not\cong B$. (d) Show that (a) to (c) still hold when $W$ is replaced by the group of all sequences with entries in $\mathbb{Z}/2$ ([[grp.products.infinite-direct-product]]) and $A$, $G$, $B$, $H$ are defined by the same conditions on entries.

<details>
<summary>Solution</summary>

(a) $W$ is abelian, so all four subgroups are normal. $A \cap G = \lbrace 0 \rbrace$, since the only non-zero element of $A$ is $a_1$, whose first entry is $1$. Every $x \in W$ is $x_1 a_1 + (x - x_1 a_1)$, with $x_1 a_1 \in A$ and $x - x_1 a_1 \in G$; so $A + G = W$. Likewise $B \cap H = \lbrace 0 \rbrace$, since a sequence that is $0$ in every odd place and every even place is $0$; and every $x$ is the sum of the sequence $x^{\mathrm{ev}}$ that agrees with $x$ in even places and is $0$ in odd places and the sequence $x^{\mathrm{od}}$ defined the other way round. Both have only finitely many entries $1$, so they lie in $B$ and $H$. So $B + H = W$. By the definition of an internal direct product ([[grp.products.direct-factor]]), $W = A \oplus G = B \oplus H$.

(b) The map $G \to W$, $(0, x_2, x_3, \dots) \mapsto (x_2, x_3, \dots)$, adds entry by entry, is bijective, and keeps the number of entries $1$ unchanged; so it is an isomorphism. The map $H \to W$ that keeps the odd-placed entries in order, $(x_1, 0, x_3, 0, x_5, \dots) \mapsto (x_1, x_3, x_5, \dots)$, is an isomorphism for the same reasons. So $G \cong W \cong H$. By part 1 of [[grp.products.internal-direct-product]], $A \times G \cong W \cong B \times H$ as external products.

(c) $A$ has $2$ elements. $B$ contains the different elements $a_2, a_4, a_6, \dots$, so it is infinite. So $A \not\cong B$.

(d) Every step goes through with "only finitely many entries equal to $1$" removed: the decomposition $x = x_1 a_1 + (x - x_1 a_1)$ and the split into $x^{\mathrm{ev}}$ and $x^{\mathrm{od}}$ need no finiteness, and the two re-indexing maps are bijections between the groups of all sequences. $A$ still has $2$ elements and $B$ is still infinite.

So $G$ is not cancellable, and the witness is of the internal form (c) of [[grp.products.cancellation-forms-equivalent]]: two decompositions of the one group $W$ with isomorphic but different subgroups $G$ and $H$. Since $B \cong W$ by the same re-indexing, the isomorphism of (b) also reads $C_2 \times W \cong W \times W$; and $C_2 \times W \cong W$, so $W$ absorbs a factor $C_2$. Proof A of [[grp.products.cancellation]] fails at once here: every element of $G$ satisfies $2x = 0$, so there are infinitely many homomorphisms $C_2 \to G$, and an equation between infinite counts cannot be divided.

**Techniques.** [[tech.test-against-infinite-groups]]: a statement proved by counting, cancellation, is tested against an infinite group, and the step where the count breaks is located.

**Where else.** [[grp.products.false-cancellation-for-infinite-groups]]; [[grp.series.false-cancellation-in-all-groups]]; [[grp.products.cardinality-of-products]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.20 form=prove marking=judged level=4 check=attacked -->
**Exercise 20.** Let $G$ and $H$ be finite groups such that, for every finite group $L$, the number of homomorphisms $G \to L$ equals the number of homomorphisms $H \to L$. Prove that $G \cong H$.

<details>
<summary>Solution</summary>

For finite groups $X$ and $T$ write $\hom(X, T)$ for the number of homomorphisms $X \to T$ and $\operatorname{sur}(X, T)$ for the number of surjective ones.

*Sort by image.* The image of a homomorphism $X \to T$ is a subgroup $K$ of $T$, and the homomorphisms with image exactly $K$ are the surjective homomorphisms $X \to K$, followed by the inclusion of $K$ in $T$. So

$$\hom(X, T) = \sum_{K \le T} \operatorname{sur}(X, K) .$$

*Induct on $|L|$.* We show $\operatorname{sur}(G, L) = \operatorname{sur}(H, L)$ for every finite group $L$, by strong induction on $|L|$. Taking $T = L$ above and moving the term $K = L$ to one side,

$$\operatorname{sur}(X, L) = \hom(X, L) - \sum_{K < L} \operatorname{sur}(X, K) ,$$

where $K$ runs over the proper subgroups of $L$. Put $X = G$ and then $X = H$. The first terms agree by hypothesis, and each proper subgroup $K$ is a finite group of smaller order, so $\operatorname{sur}(G, K) = \operatorname{sur}(H, K)$ by the induction hypothesis. Hence $\operatorname{sur}(G, L) = \operatorname{sur}(H, L)$.

*Conclude.* With $L = G$: $\operatorname{sur}(H, G) = \operatorname{sur}(G, G) \ge 1$, because of the identity, so there is a surjection $H \to G$ and $|H| \ge |G|$. With $L = H$: $|G| \ge |H|$. So $|G| = |H|$, and a surjective homomorphism $G \to H$ between finite sets of the same size is bijective, an isomorphism.

This is the mirror image of [[grp.products.hom-counts-determine-group]]: there homomorphisms *into* $G$ were sorted by kernel and counted from below by quotients; here homomorphisms *out of* $G$ are sorted by image and counted from below by subgroups.

**Techniques.** [[tech.induct-on-the-order]]: the claim for $L$ was reduced to the claim for the proper subgroups of $L$; [[tech.compare-sizes-to-force-equality]]: a surjection between groups of the same order is bijective.

**Where else.** [[grp.products.hom-counts-determine-group.proof-count-injective-homomorphisms]]; [[grp.actions.cauchy]]; [[grp.sylow.existence]].

</details>

<!-- unit: kind=exercise id=x.grp.products.homs-and-automorphisms-of-products.21 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 21.** True or false: if $G$, $H$, $K$ are finite groups and $G \times G \cong H \times K$, then $G \cong H$ or $G \cong K$.

<details>
<summary>Solution</summary>

**Answer.** False.

Take $G = C_6$, $H = C_2 \times C_2$ and $K = C_3 \times C_3$. Since $C_6 \cong C_2 \times C_3$ ([[grp.products.crt]]), regrouping the factors ([[grp.products.product-commutative-associative]]) gives

$$C_6 \times C_6 \cong (C_2 \times C_3) \times (C_2 \times C_3) \cong (C_2 \times C_2) \times (C_3 \times C_3) .$$

An explicit isomorphism is $(x, y) \mapsto \big( (x \bmod 2,\ y \bmod 2),\ (x \bmod 3,\ y \bmod 3) \big)$. But $C_6$ has $6$ elements, while $H$ has $4$ and $K$ has $9$, so $G$ is isomorphic to neither. The true statement nearby is part 2 of [[grp.products.cancellation]], where the two factors on the right are the same group.

**Techniques.** None from the registry; the witness regroups the factors of $C_2 \times C_3 \times C_2 \times C_3$ and compares orders.

**Where else.** Exercise 6 of this lesson; [[grp.abelian.primary-decomposition]]; [[grp.series.krull-remak-schmidt-for-finite-abelian-groups]].

</details>

## Techniques in this lesson

- [[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by the images of generators, each of which must have order dividing that of the generator. Used in Proof B on $\operatorname{Aut}(C_p^n)$ and in Exercises 2, 3, 4 and 12. Elsewhere: [[grp.homs.aut-of-cyclic]], [[grp.zoo.q8]], [[grp.products.semidirect-isomorphism-criterion]].
- [[tech.count-by-successive-choices]]: build the object one piece at a time and multiply the numbers of options. Used in Proof B on $\operatorname{Aut}(C_p^n)$ (Step 4) and in Exercises 4, 10 and 12. Elsewhere: [[grp.linear.order-of-gl]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.sylow.sylow-of-gl]].
- [[tech.do-linear-algebra-over-fp]]: see an elementary abelian $p$-group as a vector space over $\mathbb{F}_p$. Used in Proof A on $\operatorname{Aut}(C_p^n)$. Elsewhere: [[grp.pgroups.elementary-abelian]], [[grp.pgroups.burnside-basis]], [[grp.solvable.minimal-normal-elementary-abelian]].
- [[tech.map-into-a-product-by-components]]: a homomorphism into a product is a tuple of homomorphisms into the factors. Used in the proof of [[grp.products.endomorphisms-as-matrices]], in Proof A of cancellation and in Exercise 18. Elsewhere: [[grp.products.crt]], [[grp.cosets.poincare]], [[grp.products.goursat]].
- [[tech.induct-on-the-order]]: prove a statement about all finite groups by strong induction on the order. Used in the proof of [[grp.products.hom-counts-determine-group]] (on the order of the test group $L$) and in Exercise 20. Elsewhere: [[grp.actions.cauchy]], [[grp.sylow.existence]], [[grp.abelian.finite-structure]].
- [[tech.compare-sizes-to-force-equality]]: prove only injectivity, or only surjectivity, and let equal finite sizes give the rest. Used in the proof of [[grp.products.hom-counts-determine-group]] (Step 3) and in Exercises 1, 16 and 20. Elsewhere: [[grp.products.internal-direct-product]], [[grp.products.crt]], [[grp.sylow.order-pq]].
- [[tech.show-normal-by-uniqueness]]: show a subgroup is normal, indeed characteristic, by showing it is the only subgroup with a property that automorphisms preserve, such as its order. Used in part 3 of [[grp.products.aut-of-product-factorwise]] ($G \times 1$ is the only subgroup of order $|G|$) and in the coprime case of Exercise 14(c). Elsewhere: [[grp.homs.characteristic-subgroup]], [[grp.sylow.normal-iff-unique]], [[grp.foundations.subgroups-of-cyclic]].
- [[tech.trap-a-commutator-in-two-normal-subgroups]]: a commutator of elements of two normal subgroups lies in their intersection. Used in Exercise 8. Elsewhere: [[grp.products.normal-trivial-intersection-commute]], [[grp.products.internal-direct-product]].
- [[tech.distinguish-by-an-invariant]]: tell groups apart by something every isomorphism preserves, here the number of homomorphisms from a test group. Used in Exercise 17. Elsewhere: [[grp.classification.order-8]], [[grp.abelian.finite-structure]], [[grp.products.crt]].
- [[tech.argue-one-prime-at-a-time]]: split a finite abelian group into its $p$-parts. Used in Exercises 6 and 15. Elsewhere: [[grp.abelian.primary-decomposition]], [[grp.nilpotent.finite-characterisation]].
- [[tech.partition-and-compare-sizes]]: split a finite set into pieces of equal size. Used in Exercise 9(b). Elsewhere: [[grp.cosets.lagrange]], [[grp.actions.orbit-stabiliser]].
- [[tech.test-against-infinite-groups]]: test a statement proved by counting against infinite groups. Used in [[grp.products.false-cancellation-for-infinite-groups]] and Exercises 15 and 19. Elsewhere: [[grp.series.false-cancellation-in-all-groups]], [[grp.zoo.q-and-q-mod-z]].

Two moves of this lesson have no entry in the registry. Counting homomorphisms from test groups, to compare two groups or to cancel a factor, is the heart of [[grp.products.hom-counts-determine-group]], Proof A of [[grp.products.cancellation]] and Exercises 17, 18 and 20. Writing a map between products of abelian groups as a matrix of maps between factors is used in [[grp.products.endomorphisms-as-matrices]], the example of $C_4 \times C_2$ and Exercises 11, 12 and 15.

## Connections

- **What the lesson uses.** The universal property of the product for maps in ([[grp.products.product-universal-property]]), and the commuting of the two factors for maps out ([[grp.products.factors-in-product]]); the recognition theorem for internal products ([[grp.products.internal-direct-product]]), which lets cancellation move freely between external and internal form; and from other clusters the first isomorphism theorem, automorphisms of cyclic groups, and for Proof B of cancellation the Krull–Remak–Schmidt theorem ([[grp.series.krull-remak-schmidt]]).
- **Maps out of and into a product.** Maps into $G \times H$ are all pairs of maps; maps out of $G \times H$ are the pairs with commuting images ([[grp.products.homs-out-of-product]]). For abelian groups the condition disappears and the product is also the coproduct, which is why every map between sums of abelian groups is a matrix ([[grp.products.endomorphisms-as-matrices]]). The version for infinitely many factors is [[grp.products.homs-from-sum-commuting-images]], and the coproduct of arbitrary groups, where the images need not commute, is the free product ([[grp.free.free-product]]).
- **Automorphisms.** The automorphisms keeping both factors are the pairs ([[grp.products.aut-of-product-factorwise]]); this explains the witness to [[grp.homs.false-aut-of-product]], and for coprime orders it is the automorphism part of [[grp.products.aut-of-coprime-product]]. The ways to move a factor are central automorphisms ([[grp.products.central-automorphisms-of-product]], a special case of [[grp.series.central-automorphism]]) and, when factors are isomorphic, permutations of them ([[grp.products.aut-of-power]], which produces a copy of the wreath product [[grp.products.wreath-product]]). For elementary abelian groups the whole of $GL_n(\mathbb{F}_p)$ appears ([[grp.products.aut-of-elementary-abelian]], which uses [[grp.pgroups.elementary-abelian]] and illuminates [[grp.linear.order-of-gl]]; the same statement is planned as [[grp.pgroups.elementary-abelian-automorphisms]]).
- **Cancellation.** The three forms of [[grp.products.cancellation-forms-equivalent]] are one property seen three ways. Cancellation for finite groups ([[grp.products.cancellation]]) rests on [[grp.products.hom-counts-determine-group]] in Proof A and on the Krull–Remak–Schmidt theorem in Proof B; the second view extends to groups with chain conditions in [[grp.series.cancellation-and-roots]], which generalises it. The failure for infinite groups ([[grp.products.false-cancellation-for-infinite-groups]], Exercise 19) uses the same absorption as [[grp.series.false-cancellation-in-all-groups]].
- **Easily confused.** "Normal" with "characteristic" for the factors $G \times 1$ ([[grp.products.false-automorphisms-preserve-factors]]); trivial centre with "no extra automorphisms" ([[grp.products.false-centreless-product-aut]]); cancellation with a factor fixed as a subgroup, which is true for all groups, with cancellation of an isomorphic copy, which is not.
- **Not looked for.** No connection outside group theory was looked for.

## Check record

**Attack.** Two rounds. In round 1 an attacker read the whole lesson, recomputed with its own brute-force scripts the automorphism groups and homomorphism counts of the small groups in the lesson (every order, count, order profile, table entry and exercise answer was confirmed), checked the composition rule for $\Phi(\alpha; \sigma)$ on random data in $S_3^3$, and re-derived every proof and solution. It raised 17 objections: 3 errors, 2 gaps, 3 unclear and 9 nits. All 17 were accepted and fixed. In round 2 a fresh attacker examined only the 21 units changed in round 1 (which include every unit with an error or gap in round 1) and the front matter `assumes`; it recomputed the concrete claims of those units with its own scripts, confirmed that all 17 round-1 fixes are present and correct, and raised 5 objections, all nits. All 5 were accepted and fixed. In total 22 objections were raised; none is open and no unit is disputed. Every unit is marked `attacked`, since round 1 read them all. After round 2, Exercises 4 and 13 and the proof of the theorem on automorphisms of a power received only a citation (objection 4 of round 2); these citations have not been attacked.

*Round 1.*

1. grp.products.cancellation and the comparison paragraph after Proof B (inside grp.products.cancellation.proof-unique-indecomposable-factors), **error**. "Proof A says nothing about any infinite group" is false: Proof A runs word for word with $A$, $B$ finite and $G = H = \mathbb{Z}$, since every count $\hom(L, \mathbb{Z})$ is $1$. Fixed: the paragraph now says Proof A needs $A$ and $B$ finite and the counts $\hom(L, G)$ finite, covers some infinite $G$ such as $\mathbb{Z}$, and covers no case with $A$ or $B$ infinite. The paragraph also now says what Proof B reaches instead (all four groups possibly infinite under both chain conditions on normal subgroups), and that $\mathbb{Z}$ is outside that.
2. grp.products.cancellation (closing remark) and grp.products.cancellation.proof-divide-the-hom-counts ("Where finiteness is used"), **unclear**. (a) "Finiteness of all the groups is used by both proofs" overstated what Proof A uses; (b) "fails when $G$ is infinite" read as universal, and its witness has $A$ infinite too; (c) the false statement was said to show both uses failing, but shows only the second. Fixed: (a) the remark now separates what Proof B uses (all four groups finite) from what Proof A uses ($A$, $B$ finite and finite counts into $G$, $H$); (b) "can fail", with the witness $C_2 \times W \cong W \cong 1 \times W$ from Exercise 19, in which only the cancelled group is infinite, and the false statement as a second witness; (c) "Exercise 19 shows the first use failing and the false statement the second". Proof A's paragraph now also says that finiteness of $G$ and $H$ is not used.
3. Comparison paragraph after Proof B (grp.products.cancellation.proof-unique-indecomposable-factors), **error**. Proof A does not carry over to finite rings with identity, where there may be no homomorphism at all ($\mathbb{Z}/2 \to \mathbb{Z}/3$), so nothing can be divided out. Fixed: the paragraph now requires at least one homomorphism into the structure being cancelled, gives finite rings without identity as the example, and states the failure for rings with identity.
4. grp.products.cancellation (closing remark), **nit**. "This lesson does not settle it" could be read as saying the question is open. Fixed: the remark now says the question is not open and that the answer, yes for every finite $G$, is attributed to R. Hirshon (American Mathematical Monthly 76, 1969), by an argument not given or checked here. The citation is given for orientation only: it has not been checked against the paper, which could not be opened from this session.
5. grp.products.eg-hom-counts-of-cyclic-products, **error**. "Into a non-abelian group the count is smaller than the product" is false in general: $|\operatorname{Hom}(C_3 \times C_3, S_3)| = 9 = 3 \cdot 3$. Fixed: "can be smaller", with $10 < 16$ for $C_2 \times C_2 \to S_3$, and the case $C_3 \times C_3$ added as an instance of equality, with its reason (every image lies in $A_3$). The script now asserts both counts.
6. grp.products.eg-aut-of-c4-times-c2, **gap**. "Non-abelian, with five elements of order $2$" had no argument. Fixed: non-abelian is referred to the pair $\psi$, $\mu$ of Exercise 4; the five elements of order $2$ are listed in the notation $(u, \beta(1), \gamma(1))$; and the example says that two of them, $\psi$ and $\chi$ of Exercise 4, are all the identification with $D_4$ needs. The script now asserts the list of five.
7. grp.products.eg-aut-of-s3-times-c2, **gap**. (a) "$\operatorname{sgn}(\alpha(g)) = \operatorname{sgn}(g)$" had no reason; (b) the step that $\psi^\epsilon \circ \varphi$ keeps $1 \times C_2$ did not invoke the centre; (c) "a copy of $S_3$" needs $\operatorname{Aut}(S_3) \cong S_3$, not only its order. Fixed: (a) automorphisms keep orders and the odd permutations of $S_3$ are exactly its elements of order $2$, and the commuting is now computed; (b) the example now says $\varphi$ keeps $Z(W) = 1 \times C_2$ and $\psi$ fixes it pointwise; (c) the example and the `assumes` reason for grp.homs.aut-of-s3 now use $\operatorname{Aut}(S_3) \cong S_3$. The script now asserts that every automorphism of $S_3$ keeps the sign.
8. grp.products.aut-of-power, **unclear**. The witness $C_2$ shows only that "non-abelian" and "$Z(G) = 1$" cannot be dropped, not indecomposability. Fixed: the remark now says which hypotheses $C_2$ shows necessary, and adds $G = S_3 \times S_3$, $n = 2$: the subgroup of part 1 has order $72^2 \cdot 2 = 10368$, while $G^2 \cong S_3^4$ has $6^4 \cdot 4! = 31104$ automorphisms by part 3 applied to $S_3$. The script asserts the arithmetic and that $S_3 \times S_3$ has trivial centre.
9. grp.products.aut-of-power.proof-permute-minimal-normal-factors (part 3), **nit**. "Each isomorphic to $G$ and so indecomposable" needs $G \ne 1$, since indecomposable groups are non-trivial. Fixed: the trivial case is now dealt with first, and the proof cites grp.series.indecomposable-group.
10. grp.products.false-cancellation-for-infinite-groups, **unclear**. "Isomorphic to its own direct factor" does not tell the two witnesses apart, since $K$ also has this property. Fixed: the sentence now names the real differences: every element of order at most $2$, the internal form (c), finite $A$ and $B$ in the form $C_2 \times W \cong W \cong 1 \times W$, and the first use of finiteness in Proof A broken rather than the second.
11. grp.products.cancellation.proof-unique-indecomposable-factors, **nit**. The last step needs commutativity (part 1) and the recognition theorem for several factors, not only parts 2 and 4. Fixed: the step now treats the lists as multisets of isomorphism types with multiplicities, passes to external products by grp.products.internal-product-of-many, and cites parts 1, 2 and 4.
12. grp.products.endomorphisms-as-matrices, **nit**. Part 2 did not say $E$ and $F$ are abelian; the appeal to uniqueness needs part 1 for $A \oplus B \to E \oplus F$; and that $f + g$ is a homomorphism was not shown. Fixed: the statement says $E$, $F$ are abelian and shows $f + g$ is a homomorphism; the proof (grp.products.endomorphisms-as-matrices.proof-both-universal-properties) says part 1 is applied with $E$, $F$ in place of $C$, $D$.
13. grp.products.central-automorphisms-of-product, **nit**. The letter $k$ named both a second element of $\operatorname{Hom}(H, Z(G))$ and a homomorphism $G \to Z(H)$. Fixed: the second element of $\operatorname{Hom}(H, Z(G))$ is now $f'$, in the statement and in grp.products.central-automorphisms-of-product.proof-check-directly.
14. x.grp.products.homs-and-automorphisms-of-products.09, **nit**. $v$, $w$ and $\varphi_v$, $\varphi_w$ were used first for elements and then for tuples. Fixed: the tuples are now $(x_1, \dots, x_n)$ and $(y_1, \dots, y_n)$ and the automorphisms $\theta$, $\theta'$, $\theta_x$, $\theta_y$.
15. x.grp.products.homs-and-automorphisms-of-products.06, **nit**. "$\varphi(60) = 16$" used $\varphi$ for Euler's function. Fixed: "that unit group has $16$ elements".
16. x.grp.products.homs-and-automorphisms-of-products.03, **nit**. The exercise asks for a complete list, which is `compute` in section 5 of FORMAT.md, not `example-hunt`. Fixed: now `form=compute`. The lesson still has seven forms.
17. Front matter `assumes`, **nit**. Several ids were cited in arguments but not assumed, and several reasons were inaccurate. Fixed: added grp.abelian.primary-decomposition, grp.abelian.finite-structure and grp.products.product-of-cyclics-cyclic-iff (Exercise 15), grp.series.indecomposable-group (Proof B and part 3 on powers) and x.grp.products.direct-product.10 (the $n$-factor form). Exercise 2(b) now finds the two homomorphisms $S_3 \to C_2$ in place, so it no longer rests on grp.homs.false-hom-count-symmetric. The references to grp.products.wreath-product (theorem on powers) and grp.products.subgroups-of-cp-squared (Exercise 9(b)) are now worded as pointers that no argument uses. The wreath-product pointer now says no argument uses it. Citations were added where an assumed id was used silently: grp.homs.characteristic-subgroup in the false statement on factors (kept: it and Exercise 14 use the notion), grp.cosets.lagrange in Exercises 9(b), 10 and 12(a), grp.homs.aut-of-s3 in the remark on the hypotheses of the theorem on powers, and x.grp.products.direct-product.10 in the solution of Exercise 18. Reasons corrected for grp.homs.characteristic-subgroup, grp.homs.determined-on-generators, grp.products.internal-direct-product, grp.products.internal-product-of-many, grp.products.product-commutative-associative, grp.products.crt, grp.products.centre-of-product, grp.homs.aut-of-s3 and grp.cosets.lagrange.

*Round 2.*

1. grp.products.endomorphisms-as-matrices, **nit**. The statement said that part 1 of grp.products.homs-out-of-product "imposes no condition", but the condition that the images commute is the hypothesis of part 2, the converse, which is what the proof uses. Fixed: the sentence now says that the hypothesis of part 2, that the images commute elementwise, always holds.
2. grp.products.eg-aut-of-s3-times-c2, **nit**. "Trivial or the sign" for the homomorphism $S_3 \to C_2$ had no reason. Fixed: it now points to the solution of Exercise 2(b), which finds these two homomorphisms.
3. grp.products.false-cancellation-for-infinite-groups, **nit**. "It breaks the first use of finiteness in Proof A rather than the second" holds only for the absorbed form $C_2 \times W \cong W \cong 1 \times W$; in Exercise 19 as posed, $B$ is infinite and the second use fails too. Fixed: the clause is now tied to the absorbed form, with $A$ and $B$ finite, and a sentence says that as posed the witness breaks both uses.
4. Front matter `assumes`, **nit**. Five reasons were inaccurate or incomplete. Fixed: grp.cosets.lagrange now files Step 2 of Proof B on $\operatorname{Aut}(C_p^n)$ under the order of a subgroup, not of an element, and adds Exercise 4, whose solution now cites it; grp.products.product-commutative-associative now names parts 1 and 3 for the definition of a cancellable group; grp.products.factors-in-product now names the proof of the factorwise theorem and Exercise 13, whose solution now cites parts 2 and 3; grp.products.internal-direct-product now says Exercise 19 uses part 1 only; grp.products.internal-product-of-many now names part 2 of the proof on powers, and its part 3 now cites the id where it uses the decomposition of $G^n$.
5. grp.products.cancellation.proof-unique-indecomposable-factors (comparison paragraph), **nit**. Cancellation under the chain conditions was stated as fact with a citation of grp.series.cancellation-and-roots, which is neither assumed nor defined here. Fixed: the citation is now worded as a pointer to a later cluster that no argument here uses.

**Script.** `checks/homs_and_automorphisms.py` finds homomorphisms between small groups by choosing images of generators and extending along the Cayley graph, and asserts the concrete claims of the units marked `script`: the pair (the six automorphisms of $C_2 \times C_2$ and their arrays, which are the six invertible matrices over $\mathbb{F}_2$; the two automorphisms of $C_2 \times C_3$); the examples on $C_2 \times C_2$, on $C_4 \times C_2$ (order $8$, the images of generators, non-abelian with five elements of order $2$, and the list of those five), on $S_3 \times C_2$ (order $12$, the automorphism $\psi$, that every automorphism of $S_3$ keeps the sign, the two subgroups isomorphic to $S_3$, the order profile of $S_3 \times C_2$), on $GL_2(\mathbb{F}_3)$ and $GL_3(\mathbb{F}_2)$ (by counting automorphisms of $C_3 \times C_3$ and $C_2^3$), and on permutations of $C_3 \times C_3$; the witnesses to three of the false statements, including $|\operatorname{Aut}(S_3 \times S_3)| = 72$; and the answers to Exercises 1, 2, 3, 4, 5, 6, 7, 8, 16, 17 and 21. It also asserts instances only, which do not earn the mark `script`: the bijection of [[grp.products.homs-out-of-product]] for five triples of small groups; the formula $\gcd(m, k)\gcd(n, k)$ for all $m, n \le 6$ with $mn \le 24$ and $k \le 8$, and the counts $10$ and $9$ into $S_3$ quoted in that example; the sorting of homomorphisms by kernel for five pairs of groups; the product rule for counts used in Proof A of cancellation for twenty triples; the order of the subgroup in [[grp.products.aut-of-power]] for $G = S_3$ and $G = C_2$ with $n = 2$, and the arithmetic $72^2 \cdot 2 = 10368$ and $6^4 \cdot 4! = 31104$ of the remark on its hypotheses; the formula of Exercise 12 for $p = 2, 3$ and the count $96$ for $C_4 \times C_4$; and the pattern of Exercise 15 for $1 \le m \le n \le 8$ with $mn \le 40$, with the two non-commuting automorphisms of its proof for $C_4 \times C_2$. The theorems, the proofs, the infinite witness and Exercises 9 to 15 and 18 to 20 are not checked by the script.
