---
id: lesson.grp.homs.first-isomorphism
title: The universal property of the quotient and the first isomorphism theorem
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: Every statement is about a homomorphism, its kernel and its image. The proofs use that a homomorphism sends the identity to the identity and inverses to inverses, and that its image is a subgroup.
  - id: grp.homs.kernel-normal
    reason: The quotient by the kernel is a group only because a kernel is a normal subgroup; and the projection onto G/N is used as a surjective homomorphism with kernel N in the universal property and in Proof B of the first isomorphism theorem.
  - id: grp.cosets.quotient-group
    reason: The product (aN)(bN) = abN in G/N is the homomorphism step of the proof of the universal property and of Proof A. Proof C does not use it.
  - id: grp.cosets.coset-equality
    reason: Proof A turns aK = bK into the membership of a^{-1}b in K, the proof of the universal property does the same in its injectivity step (a^{-1}b in N gives aN = bN, and kN = eN gives k in N), and the second proof of the theorem on quotients of products does the same in each coordinate.
  - id: grp.cosets.normal-subgroup
    reason: The universal property is stated for a normal subgroup N, and the second proof of the theorem on quotients of products checks normality by conjugating.
  - id: grp.cosets.lagrange
    reason: The first proof of the theorem on the order of the image divides the order of G by the order of the kernel, and applies Lagrange's theorem to the image inside H.
  - id: grp.cosets.index
    reason: The theorem on the order of the image is stated with the index of the kernel.
  - id: grp.order.well-defined-map
    reason: The proof of the universal property defines a map on cosets from a map that is constant on each coset.
  - id: grp.foundations.isomorphic-groups
    reason: The conclusion of the first isomorphism theorem is that a bijective homomorphism exists.
  - id: grp.foundations.transport-of-structure
    reason: Proof C carries the group structure of the image across a bijection to the set of fibres.
  - id: grp.foundations.subgroups-of-z
    reason: The example that obtains every cyclic group as a quotient of Z needs that every subgroup of Z is nZ for one n at least 0.
  - id: grp.foundations.laws-of-exponents
    reason: The same example, and the proof here of the theorem on homomorphisms out of a cyclic group, use that k -> a^k is a homomorphism from Z.
  - id: grp.foundations.cyclic-classification
    reason: The false statement that a quotient embeds uses that two cyclic groups of the same order are isomorphic. The example on cyclic groups as quotients of Z is a worked application of the first isomorphism theorem that reaches this statement and cites it; the statement itself belongs to the cluster on foundations. The fourth proof of the theorem on homomorphisms out of a cyclic group does not use it; it takes the isomorphism Z/nZ -> A, k + nZ -> a^k, from that example.
  - id: grp.homs.homs-from-cyclic
    reason: Proved in the lesson on maps from cyclic groups; this lesson gives a fourth proof of it and restates it there. The example counting homomorphisms out of C_n and Exercise 7 use the bijection it gives.
  - id: grp.homs.hom-preserves-structure
    reason: The fourth proof of the theorem on homomorphisms out of a cyclic group uses that a homomorphism sends k-th powers to k-th powers, for its uniqueness step.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The false statement that a quotient embeds uses it to show that the statement holds for finite cyclic groups, and the solution of Exercise 7 uses it too; both need that a cyclic group of order m has exactly one subgroup of each order dividing m, and that it is cyclic.
  - id: grp.cosets.order-of-element-divides
    reason: The example on the circle uses it to show that a subgroup of order n of R/Z consists of the classes of multiples of 1/n; the solution of Exercise 16(a) uses that the n-th power of every element of a group of order n is the identity.
  - id: grp.order.finite-injective-iff-surjective
    reason: Exercise only. The missing step of Exercise 10 is that a surjection between finite sets of the same size is injective.
  - id: grp.products.direct-product
    reason: A forward reference. The theorem on quotients of products is about the group of pairs with componentwise product, which is defined in one line where it is used.
  - id: grp.permutations.sign
    reason: A forward reference, used as a concrete homomorphism in the table of examples, in the second witness of the false statement that G is the product of the kernel and the image (the sign on S_3, with kernel A_3), and in Exercise 15(c); and, in Exercise 14(b), for the theorem that the parity of the number of transpositions in a product equal to a given permutation is the same for every such product.
  - id: grp.permutations.alternating-group
    reason: A forward reference. The table of examples takes A_n to be, by definition, the kernel of the sign.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Exercise only. The solution of Exercise 14(a) uses that any two transpositions are conjugate in S_n.
  - id: grp.permutations.generators-of-sn
    reason: Exercise only. The solution of Exercise 14(a) uses that every permutation is a product of transpositions.
  - id: grp.foundations.general-linear-group
    reason: The opening case, the table of examples and Exercise 1 use invertible matrices and the rule det(AB) = det(A)det(B).
  - id: grp.zoo.circle
    reason: The opening case and the example on R/Z use the group of complex numbers of modulus 1.
  - id: grp.zoo.q8
    reason: The quaternion group is the witness for the false statement that a quotient embeds in the group; Exercise 6(c) takes its normal subgroups from this data sheet.
  - id: grp.zoo.s3
    reason: Exercise only. Exercises 6(a) and 7(a) take the normal subgroups of S_3 from this data sheet.
  - id: grp.zoo.d4
    reason: Exercise only. Exercise 5(c) takes the centre of D_4 from this data sheet, and Exercises 6(b) and 7(b) its normal subgroups.
  - id: grp.zoo.a4
    reason: Exercise only. Exercise 7(c) takes the normal subgroups of A_4 from this data sheet.
  - id: grp.classification.order-up-to-7
    reason: The remarks that no group of order less than 8 is a witness to four of the false statements rest on this list of the groups of order at most 7, which the check script runs through.
  - id: grp.classification.order-8
    reason: The remark that Q_8 is the only witness of order 8 to the false statement that a quotient embeds rests on this list of the five groups of order 8.
  - id: grp.abelian.divisible-group
    reason: A forward reference, quoted without proof in the solution of Exercise 17 for the isomorphism of T with C^x, from which that solution concludes that Case 2 of the opening pair is no witness for the false statement that the quotient is the codomain.
techniques: [tech.factor-through-the-quotient, tech.identify-a-quotient-by-a-surjection, tech.check-well-definedness, tech.fibres-are-cosets, tech.turn-coset-equality-into-membership, tech.transport-structure-along-an-isomorphism, tech.map-into-a-product-by-components, tech.show-normal-as-a-kernel, tech.squeeze-by-coprime-divisibility, tech.compare-sizes-to-force-equality, tech.list-the-possible-kernels, tech.pin-down-a-map-by-generator-images, tech.recognise-a-product-from-inside, tech.work-in-a-quotient, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.homs.first-isomorphism
    rel: uses
    to: grp.homs.quotient-universal-property
    reason: Proof B obtains the isomorphism as the map induced on G/N in the case N = ker f, where the kernel of the induced map is (ker f)/N and so is trivial.
  - from: grp.homs.first-isomorphism
    rel: specialises
    to: grp.order.canonical-factorisation
    reason: Every map of sets factors as a surjection onto its set of non-empty fibres, a bijection onto its image, and an inclusion. For a homomorphism the fibres are the cosets of the kernel, and the theorem adds that the bijection is a homomorphism (Proof C).
  - from: grp.homs.first-isomorphism
    rel: same-idea-as
    to: grp.actions.orbit-stabiliser
    reason: Let G act on the set H by a.h = f(a)h. The orbit of e is im f and its stabiliser is ker f, and the bijection a(ker f) -> f(a) from cosets to the orbit is the map of the theorem.
  - from: grp.homs.second-isomorphism
    rel: uses
    to: grp.homs.first-isomorphism
    reason: The second isomorphism theorem is the first applied to the projection G -> G/N restricted to H, whose kernel is the intersection of H and N and whose image is HN/N.
  - from: grp.homs.third-isomorphism
    rel: uses
    to: grp.homs.quotient-universal-property
    reason: For N inside M the map aN -> aM from G/N to G/M exists because N lies in the kernel M of the projection G -> G/M; its kernel is M/N by part 2 of the universal property.
  - from: grp.homs.inner-automorphisms
    rel: uses
    to: grp.homs.first-isomorphism
    reason: Sending g to conjugation by g is a homomorphism from G to Aut(G) with kernel Z(G) and image Inn(G).
  - from: grp.homs.first-isomorphism
    rel: illuminates
    to: grp.foundations.cyclic-classification
    reason: For a generator a of a cyclic group, k -> a^k is a surjective homomorphism from Z whose kernel is nZ, so the group is isomorphic to Z/nZ; this is worked out in this lesson as the example grp.homs.eg-cyclic-groups-as-quotients-of-z.
  - from: grp.homs.first-isomorphism
    rel: illuminates
    to: grp.products.crt
    reason: For coprime m and n the homomorphism x -> (x + mZ, x + nZ) from Z has kernel mnZ, and it is surjective because um + vn = 1 for some integers u, v, so that mZ + nZ = Z; hence Z/mnZ is isomorphic to Z/m x Z/n (Exercise 13). Counting gives surjectivity too, since the image then has mn elements.
  - from: grp.homs.first-isomorphism
    rel: contrasts-with
    to: grp.products.complement
    reason: The theorem realises G/K as the image of f, which lies in H. A subgroup of G that the projection maps isomorphically onto G/K is a complement of K, and need not exist; the quaternion group and its centre are a witness.
checks:
  scripts: [checks/first_isomorphism.py]
  attack: {date: 2026-12-05, objections: 27, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 15 units changed in round 1, the units with an error or gap, and the front matter"}
---

# The universal property of the quotient and the first isomorphism theorem

Throughout, $G$ and $H$ are groups, each with identity written $e$, and $f : G \to H$ is a homomorphism: $f(ab) = f(a) f(b)$ for all $a, b \in G$. Its kernel is $\ker f = \lbrace a \in G : f(a) = e \rbrace$ and its image is $\operatorname{im} f = \lbrace f(a) : a \in G \rbrace$.

Four facts from the earlier lessons of this cluster are used without further comment ([[grp.homs.homomorphism]], [[grp.homs.kernel-normal]]):

- $f(e) = e$ and $f(a^{-1}) = f(a)^{-1}$ for every $a \in G$;
- $\operatorname{im} f$ is a subgroup of $H$;
- $\ker f$ is a normal subgroup of $G$;
- if $N$ is a normal subgroup of $G$, the *projection* $\pi : G \to G/N$, $\pi(a) = aN$, is a surjective homomorphism with kernel $N$.

The product in the quotient group $G/N$ is $(aN)(bN) = abN$ ([[grp.cosets.quotient-group]]). The non-zero real numbers under multiplication are written $\mathbb{R}^{\times}$, the positive real numbers under multiplication $\mathbb{R}_{>0}$, the non-zero complex numbers under multiplication $\mathbb{C}^{\times}$, and the complex numbers of modulus $1$ under multiplication $\mathbb{T}$, the *circle group* ([[grp.zoo.circle]]).

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-determinant-and-winding check=attacked -->
**Two homomorphisms, each looked at through the cosets of its kernel.**

*Case 1: the determinant.* Let $GL_2(\mathbb{R})$ be the group of invertible $2 \times 2$ real matrices. The determinant is a homomorphism $\det : GL_2(\mathbb{R}) \to \mathbb{R}^{\times}$, because $\det(AB) = \det(A)\det(B)$. Its kernel is $SL_2(\mathbb{R})$, the matrices of determinant $1$. Take

$$X = \begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}, \qquad X' = \begin{pmatrix} 1 & 1 \\ 1 & 4 \end{pmatrix}, \qquad Y = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix},$$

with determinants $3$, $3$ and $-2$. The matrix $X^{-1}X'$ has determinant $3^{-1} \cdot 3 = 1$, so $X' = X \cdot (X^{-1}X')$ lies in the coset $X\,SL_2(\mathbb{R})$. In general $A^{-1}B$ has determinant $1$ exactly when $\det A = \det B$, so

> two matrices lie in the same coset of $SL_2(\mathbb{R})$ exactly when they have the same determinant.

The coset $X\,SL_2(\mathbb{R})$ is therefore the set of all matrices of determinant $3$, and there is one coset for each non-zero real number $t$: the set of matrices of determinant $t$. Now multiply. Both $XY$ and $X'Y$ have determinant $-6$: whichever matrix of determinant $3$ is multiplied by whichever matrix of determinant $-2$, the product lands in the coset of determinant $-6$.

*Case 2: winding the line round the circle.* Let $w : \mathbb{R} \to \mathbb{C}^{\times}$ be $w(t) = e^{2\pi i t} = \cos 2\pi t + i \sin 2\pi t$, where $\mathbb{R}$ is a group under addition. It is a homomorphism, because $e^{2\pi i (s + t)} = e^{2\pi i s}\, e^{2\pi i t}$. Its kernel is $\mathbb{Z}$, because $e^{2\pi i t} = 1$ exactly when $t$ is an integer. For instance $w(\tfrac14) = i$ and $w(\tfrac14 + 3) = i$ as well. In general $w(s) = w(t)$ exactly when $w(t - s) = 1$, that is when $t - s$ is an integer, so

> two real numbers lie in the same coset of $\mathbb{Z}$ exactly when $w$ sends them to the same point.

The coset $\tfrac14 + \mathbb{Z}$ is the set of all real numbers sent to $i$. There is one coset for each point that $w$ reaches, and the points reached are the complex numbers of modulus $1$, not all of $\mathbb{C}^{\times}$. Now add: $\tfrac14 + \mathbb{Z}$ is sent to $i$ and $\tfrac12 + \mathbb{Z}$ to $-1$; their sum $\tfrac34 + \mathbb{Z}$ is sent to $-i = i \cdot (-1)$.

**Prompt.** In each case there is a group, a homomorphism out of it, the kernel, and the cosets of the kernel. What does a coset correspond to on the other side of the homomorphism? What does multiplying two cosets (adding, in Case 2) correspond to? In which of the two cases is every element of the target group reached, and what replaces the target group in the other case?

<details>
<summary>What the two cases share</summary>

In both cases a coset of the kernel is the set of all elements with one given value, so the cosets of the kernel correspond one to one with the values taken: non-zero real numbers in Case 1, points of the unit circle in Case 2. Under this correspondence the product of two cosets goes to the product of the two values. So the quotient group is a copy of the group of values:

$$GL_2(\mathbb{R})/SL_2(\mathbb{R}) \cong \mathbb{R}^{\times}, \qquad \mathbb{R}/\mathbb{Z} \cong \mathbb{T} .$$

In Case 1 every element of the target is a value, since the diagonal matrix with entries $t, 1$ has determinant $t$. In Case 2 the values form the circle group $\mathbb{T}$, a proper subgroup of the target $\mathbb{C}^{\times}$. The quotient by the kernel is a copy of the image, whether or not the image is the whole target.

Nothing in either argument used matrices or exponentials beyond the rule $f(ab) = f(a)f(b)$. The first isomorphism theorem says that the same holds for every homomorphism.

</details>

## Statements

<!-- unit: kind=definition id=grp.homs.induced-homomorphism check=attacked -->
**Definition (factoring through a quotient; the induced map).** Let $N$ be a normal subgroup of $G$ with projection $\pi : G \to G/N$, and let $f : G \to H$ be a homomorphism. We say that $f$ *factors through* $G/N$ if there is a map $g : G/N \to H$ with $g \circ \pi = f$, that is,

$$g(aN) = f(a) \quad \text{for all } a \in G .$$

Such a $g$ is called the map *induced by $f$ on $G/N$*, and is often written $\bar f$. The definition asks only for a map; the theorem below shows that there is at most one, and that it is a homomorphism.

<!-- unit: kind=theorem id=grp.homs.quotient-universal-property check=attacked -->
**Theorem (the universal property of the quotient).** Let $N$ be a normal subgroup of $G$ with projection $\pi : G \to G/N$, and let $f : G \to H$ be a homomorphism.

1. *When $f$ factors.* The following are equivalent: (i) $N \subseteq \ker f$; (ii) $f$ is constant on each coset of $N$; (iii) $f$ factors through $G/N$.
2. *What the induced map is like.* Suppose these hold, and let $g : G/N \to H$ satisfy $g(aN) = f(a)$ for all $a$. Then $g$ is the only map with this property, and it is a homomorphism. Its image is $\operatorname{im} g = \operatorname{im} f$. Its kernel is the set of cosets of $N$ that lie in $\ker f$,
$$\ker g = (\ker f)/N = \lbrace kN : k \in \ker f \rbrace .$$
Consequently $g$ is injective if and only if $N = \ker f$.
3. *Homomorphisms out of the quotient.* The rule $g \mapsto g \circ \pi$ is a bijection from the set of homomorphisms $G/N \to H$ to the set of homomorphisms $G \to H$ whose kernel contains $N$.

Normality of $N$ is used to have a group $G/N$ at all. The hypothesis $N \subseteq \ker f$ is exactly what part 1 needs, and equality $N = \ker f$ is exactly what injectivity needs.

<!-- unit: kind=theorem id=grp.homs.first-isomorphism check=attacked -->
**Theorem (the first isomorphism theorem).** Let $f : G \to H$ be a homomorphism with kernel $K$. Then the rule

$$\bar f : G/K \to \operatorname{im} f, \qquad \bar f(aK) = f(a)$$

is well defined, and it is an isomorphism of groups. So

$$G/\ker f \cong \operatorname{im} f .$$

In particular:

1. if $f$ is surjective then $G/\ker f \cong H$;
2. $f$ is the composite of three maps, $f = \iota \circ \bar f \circ \pi$: the projection $\pi : G \to G/K$, which is surjective; the isomorphism $\bar f$; and the inclusion $\iota$ of $\operatorname{im} f$ in $H$, which is injective. In particular $\iota \circ \bar f : G/K \to H$, $aK \mapsto f(a)$, is an injective homomorphism, so $G/\ker f$ is isomorphic to a subgroup of $H$ whether or not $f$ is surjective;
3. a group $Q$ is isomorphic to the image of some homomorphism out of $G$ if and only if $Q$ is isomorphic to $G/N$ for some normal subgroup $N$ of $G$.

Nothing is assumed about $G$ and $H$: they may be infinite, and $f$ need not be injective or surjective.

<!-- unit: kind=theorem id=grp.homs.order-of-image check=attacked -->
**Theorem (the order of the image).** Let $f : G \to H$ be a homomorphism.

1. $[G : \ker f] = \lvert \operatorname{im} f \rvert$. This holds for all groups, as an equality of cardinals.
2. If $G$ is finite then $\lvert G \rvert = \lvert \ker f \rvert \cdot \lvert \operatorname{im} f \rvert$. In particular $\lvert \operatorname{im} f \rvert$ divides $\lvert G \rvert$.
3. If $H$ is finite then $\lvert \operatorname{im} f \rvert$ divides $\lvert H \rvert$.
4. If $G$ and $H$ are finite and their orders are coprime, then $f$ is the trivial homomorphism: $f(a) = e$ for every $a \in G$.

<!-- unit: kind=theorem id=grp.homs.quotient-of-product check=attacked -->
**Theorem (a quotient of a direct product by a product of normal subgroups).** For groups $H_1$ and $H_2$, the direct product $H_1 \times H_2$ is the set of pairs $(h_1, h_2)$ with the product $(h_1, h_2)(h_1', h_2') = (h_1 h_1', h_2 h_2')$ ([[grp.products.direct-product]]). Let $N_1 \trianglelefteq H_1$ and $N_2 \trianglelefteq H_2$. Then $N_1 \times N_2$ is a normal subgroup of $H_1 \times H_2$, and

$$(H_1 \times H_2)/(N_1 \times N_2) \cong (H_1/N_1) \times (H_2/N_2),$$

by the isomorphism that sends the coset of $(h_1, h_2)$ to $(h_1 N_1, h_2 N_2)$.

## Proofs

<!-- unit: kind=proof id=grp.homs.quotient-universal-property.proof-constant-on-cosets of=grp.homs.quotient-universal-property check=attacked -->
**Proof of the universal property.**

*Idea.* A map on $G$ comes from a map on the set of cosets exactly when it takes one value on each coset; for a homomorphism this happens exactly when it sends $N$ to $e$. Everything else is forced, because every element of $G/N$ is $\pi(a)$ for some $a$.

*Part 1.* (i) $\Rightarrow$ (ii). Let $a$ and $b$ lie in the same coset of $N$, so $b = an$ with $n \in N$. Then $f(b) = f(a) f(n) = f(a)$, because $f$ is a homomorphism and $n \in N \subseteq \ker f$.

(ii) $\Rightarrow$ (iii). For a coset $C$ of $N$ let $g(C)$ be the one value that $f$ takes on $C$. This defines a map $g : G/N \to H$ ([[grp.order.well-defined-map]]), and $g(aN) = f(a)$ because $a \in aN$.

(iii) $\Rightarrow$ (i). Let $g$ be a map with $g(aN) = f(a)$ for all $a$, and let $n \in N$. Then $nN = N = eN$, so $f(n) = g(nN) = g(eN) = f(e) = e$. Hence $n \in \ker f$.

*Part 2.* *Uniqueness.* Every element of $G/N$ has the form $aN$, and the value of $g$ there is prescribed: $g(aN) = f(a)$. So two maps with the property agree everywhere.

*$g$ is a homomorphism.* For $a, b \in G$,

$$g(aN \cdot bN) = g(abN) = f(ab) = f(a) f(b) = g(aN)\, g(bN),$$

by the product in $G/N$ ([[grp.cosets.quotient-group]]), the property of $g$, the fact that $f$ is a homomorphism, and the property of $g$ again.

*Image.* $\operatorname{im} g = \lbrace g(aN) : a \in G \rbrace = \lbrace f(a) : a \in G \rbrace = \operatorname{im} f$.

*Kernel.* $g(aN) = e$ exactly when $f(a) = e$, that is when $a \in \ker f$. So $\ker g = \lbrace aN : a \in \ker f \rbrace$. Each such coset lies inside $\ker f$, because $N \subseteq \ker f$ and $\ker f$ is closed under products; and a coset $aN$ that lies inside $\ker f$ has $a \in \ker f$. So $\ker g$ is the set of cosets of $N$ contained in $\ker f$.

*Injectivity.* If $N = \ker f$ and $g(aN) = g(bN)$, then $f(a) = f(b)$, so $f(a^{-1}b) = f(a)^{-1} f(b) = e$, so $a^{-1} b \in \ker f = N$ and $aN = bN$: $g$ is injective. Conversely, if $g$ is injective and $k \in \ker f$, then $g(kN) = f(k) = e = g(eN)$, so $kN = eN$ and $k \in N$; hence $\ker f \subseteq N$, and with (i) this gives $N = \ker f$.

*Part 3.* If $g : G/N \to H$ is a homomorphism then $g \circ \pi$ is a homomorphism, as a composite of two, and for $n \in N$ it sends $n$ to $g(N) = e$, the identity coset going to the identity. So $g \mapsto g \circ \pi$ does map into the set of homomorphisms whose kernel contains $N$. It is surjective onto that set by part 1 together with the fact, from part 2, that the induced map is a homomorphism. It is injective by the uniqueness in part 2: $g$ is the map induced by $g \circ \pi$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.kernel-normal]] (the projection $\pi$ is a homomorphism, in part 3), [[grp.cosets.quotient-group]], [[grp.cosets.coset-equality]] (in the injectivity step), [[grp.order.well-defined-map]].
*Packaging.* Direct; part 1 is a cycle of three implications.

Only one idea is on offer here. The implication (i) $\Rightarrow$ (iii) can also be written by choosing a representative of each coset and checking that the choice does not matter ([[tech.check-well-definedness]]); that is the same argument in other packaging, since "the choice does not matter" is statement (ii).

<!-- unit: kind=proof id=grp.homs.first-isomorphism.proof-check-the-induced-map of=grp.homs.first-isomorphism check=attacked -->
**Proof A of the first isomorphism theorem: define the map on cosets and check it by hand.**

*Idea.* Two elements of $G$ have the same image under $f$ exactly when they lie in the same coset of $K$. Read in one direction this says that $\bar f$ is well defined; read in the other it says that $\bar f$ is injective.

For $a, b \in G$,

$$f(a) = f(b) \iff f(a)^{-1} f(b) = e \iff f(a^{-1} b) = e \iff a^{-1} b \in K \iff aK = bK . \qquad (\ast)$$

The second step holds because $f$ is a homomorphism, so $f(a^{-1}b) = f(a)^{-1} f(b)$; the third is the definition of $K$; the last is the criterion for two left cosets to be equal ([[grp.cosets.coset-equality]], [[tech.turn-coset-equality-into-membership]]).

*$\bar f$ is well defined.* A coset can be written as $aK$ for many elements $a$. If $aK = bK$ then $f(a) = f(b)$, by $(\ast)$ read from right to left. So the value $f(a)$ depends only on the coset $aK$ ([[tech.check-well-definedness]]).

*$\bar f$ is a homomorphism.* $K$ is normal, so $G/K$ is a group with $(aK)(bK) = abK$, and $\bar f(aK \cdot bK) = \bar f(abK) = f(ab) = f(a) f(b) = \bar f(aK)\, \bar f(bK)$.

*$\bar f$ is injective.* If $\bar f(aK) = \bar f(bK)$, that is $f(a) = f(b)$, then $aK = bK$, by $(\ast)$ read from left to right.

*$\bar f$ is onto $\operatorname{im} f$.* Every element of $\operatorname{im} f$ is $f(a)$ for some $a \in G$, and $f(a) = \bar f(aK)$.

So $\bar f$ is a bijective homomorphism from $G/K$ to the group $\operatorname{im} f$, which is an isomorphism ([[grp.foundations.isomorphic-groups]]).

*The three consequences.* (1) If $f$ is surjective, $\operatorname{im} f = H$. (2) For $a \in G$, $\iota(\bar f(\pi(a))) = \bar f(aK) = f(a)$; and $\iota \circ \bar f$ is injective and a homomorphism, as a composite of two injective homomorphisms. (3) If $Q \cong \operatorname{im} f$ for a homomorphism $f$ out of $G$, then $Q \cong G/\ker f$ and $\ker f$ is normal. Conversely, $G/N$ is the image of the projection $\pi : G \to G/N$, so a group isomorphic to $G/N$ is isomorphic to the image of a homomorphism out of $G$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.kernel-normal]], [[grp.cosets.quotient-group]], [[grp.cosets.coset-equality]], [[grp.foundations.isomorphic-groups]].
*Packaging.* Direct: an explicit map, with four checks that all come from one chain of equivalences.

<!-- unit: kind=proof id=grp.homs.first-isomorphism.proof-universal-property of=grp.homs.first-isomorphism check=attacked -->
**Proof B: from the universal property.**

*Idea.* The universal property hands over a homomorphism on $G/N$ for every normal $N$ inside the kernel, together with its image and its kernel. Take $N$ as large as allowed, $N = K$: the kernel of the induced map collapses.

$K = \ker f$ is a normal subgroup of $G$, and $K \subseteq \ker f$. By part 1 of [[grp.homs.quotient-universal-property]] with $N = K$ there is a map $g : G/K \to H$ with $g(aK) = f(a)$ for all $a$; this is the rule $\bar f$, so $\bar f$ is well defined. By part 2, $g$ is a homomorphism, $\operatorname{im} g = \operatorname{im} f$, and $g$ is injective because $N = \ker f$. So $g$ is a bijective homomorphism from $G/K$ onto $\operatorname{im} f$. The three consequences follow from this isomorphism exactly as at the end of Proof A. $\blacksquare$

*Uses.* [[grp.homs.quotient-universal-property]], [[grp.homs.kernel-normal]].
*Packaging.* Direct: a special case of a more general statement ([[tech.factor-through-the-quotient]]).

<!-- unit: kind=proof id=grp.homs.first-isomorphism.proof-transport-from-the-image of=grp.homs.first-isomorphism check=attacked -->
**Proof C: build the quotient out of the image.**

*Idea.* Proofs A and B start from the group $G/K$ and construct a map out of it. Start instead from the group $\operatorname{im} f$. Sort $G$ into the sets on which $f$ is constant. There is one such set for each element of the image, and multiplying two of them as sets gives the one that belongs to the product. So these sets form a group that is a copy of $\operatorname{im} f$ by construction, and only at the end are they recognised as the cosets of $K$.

For $x \in \operatorname{im} f$ let $F_x = \lbrace a \in G : f(a) = x \rbrace$, the *fibre* of $f$ over $x$. Each $F_x$ is non-empty, and $F_x \cap F_y$ is empty when $x \ne y$. Let $\mathcal{F}$ be the set of these fibres. The map $x \mapsto F_x$ from $\operatorname{im} f$ to $\mathcal{F}$ is a bijection: it is surjective by the definition of $\mathcal{F}$, and injective because different fibres are disjoint and non-empty.

*Step 1: the product of two fibres is a fibre.* For subsets $A, B$ of $G$ write $AB = \lbrace ab : a \in A,\ b \in B \rbrace$. We claim that $F_x F_y = F_{xy}$ for all $x, y \in \operatorname{im} f$. If $a \in F_x$ and $b \in F_y$ then $f(ab) = f(a)f(b) = xy$, so $F_x F_y \subseteq F_{xy}$. Conversely let $c \in F_{xy}$. Choose any $a \in F_x$, which is possible because $F_x$ is not empty, and put $b = a^{-1} c$. Then $f(b) = f(a)^{-1} f(c) = x^{-1} x y = y$, so $b \in F_y$ and $c = ab \in F_x F_y$.

*Step 2: the fibres form a group isomorphic to the image.* By Step 1 the product of sets is a binary operation on $\mathcal{F}$, and the bijection $x \mapsto F_x$ carries the product of $\operatorname{im} f$ to it. A set with an operation that is in bijection with a group, the bijection carrying one operation to the other, is a group, and the bijection is an isomorphism ([[grp.foundations.transport-of-structure]], [[tech.transport-structure-along-an-isomorphism]]). So $\mathcal{F}$ is a group under the product of sets, and $F_x \mapsto x$ is an isomorphism from $\mathcal{F}$ to $\operatorname{im} f$.

*Step 3: the fibres are the cosets of $K$.* Let $a \in G$. For $b \in G$ we have $f(b) = f(a)$ exactly when $f(a^{-1}b) = e$, that is when $a^{-1} b \in K$, that is when $b \in aK$. So the fibre containing $a$ is $F_{f(a)} = aK$ ([[tech.fibres-are-cosets]]). Hence $\mathcal{F}$ is the set of left cosets of $K$, and Step 1 reads $(aK)(bK) = F_{f(a)} F_{f(b)} = F_{f(a)f(b)} = F_{f(ab)} = abK$, which is the product of $G/K$. So $\mathcal{F}$ with the product of sets is the quotient group $G/K$, and the isomorphism of Step 2 sends $aK = F_{f(a)}$ to $f(a)$: it is $\bar f$. The three consequences follow from this isomorphism exactly as at the end of Proof A. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.foundations.transport-of-structure]]. It does not use the theorem of [[grp.cosets.quotient-group]] that the cosets of a normal subgroup form a group, nor [[grp.homs.kernel-normal]]: Step 1 proves again, for kernels, that the product of two cosets is a coset, and Step 2 makes the cosets a group. From [[grp.cosets.quotient-group]] it takes only the name $G/K$ and the product of sets that defines it, in the last sentence of Step 3. Normality of the kernel is not needed for the proof, and a remark shows that it follows: the same computation with $b a^{-1}$ in place of $a^{-1} b$ in Step 3 shows that the fibre containing $a$ is also $Ka$, so $aK = Ka$ for every $a$: the kernel is normal.
*Packaging.* Direct: transport of a group structure along a bijection.

**Comparing the three proofs.** All three pass through the equivalence $f(a) = f(b) \iff aK = bK$, so none of them is independent of the others at that point. They differ in what they take as given and in what they leave for the reader to see.

- Proof A takes the group $G/K$ as given and checks one explicit map. Its merit is that it shows where each property comes from: well defined and injective are the two directions of $(\ast)$, and the homomorphism property is the homomorphism property of $f$. Every statement of the form "this rule on cosets is an isomorphism" can be proved in this way, and the well-definedness check is the step most often forgotten ([[grp.homs.false-any-rule-on-cosets]]).
- Proof B separates the two directions. The half of $(\ast)$ that gives a well-defined homomorphism needs only $N \subseteq K$ and is stated once and for all in the universal property; the other half, injectivity, is where $N = K$ enters. The gain is reuse: the induced map on $G/N$ for $N$ smaller than the kernel is what proves the third isomorphism theorem ([[grp.homs.third-isomorphism]]) and gives maps between quotients (Exercise 8). This proof carries over word for word to rings, vector spaces and modules, where the quotient has the same universal property.
- Proof C takes the group $\operatorname{im} f$ as given and does not need to know in advance that cosets of $K$ can be multiplied. It explains why kernels are the subgroups one can divide by: the cosets of a kernel inherit their multiplication from the image. It is the argument that generalises to maps that are not homomorphisms between groups, where the "cosets" are just the fibres ([[grp.order.canonical-factorisation]]), and it is the same argument as the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), where the fibres of $a \mapsto a \cdot x$ are the cosets of a stabiliser.

In practice the theorem is used in the direction of Proof B: to prove that a quotient $G/N$ is isomorphic to a known group, one does not define anything on cosets; one writes down a homomorphism on $G$, and the theorem does the rest ([[grp.homs.eg-define-on-the-group-not-the-cosets]]).

<!-- unit: kind=proof id=grp.homs.order-of-image.proof-lagrange-in-the-quotient of=grp.homs.order-of-image check=attacked -->
**First proof of the theorem on the order of the image: count the quotient.**

*Idea.* An isomorphism is a bijection, so the first isomorphism theorem says that the number of cosets of the kernel is the number of elements of the image.

Let $K = \ker f$. By [[grp.homs.first-isomorphism]] there is a bijection from $G/K$ to $\operatorname{im} f$. The number of elements of $G/K$ is the number of left cosets of $K$, which is $[G : K]$ by definition ([[grp.cosets.index]]). This is statement 1. If $G$ is finite, Lagrange's theorem gives $\lvert G \rvert = [G : K] \cdot \lvert K \rvert$ ([[grp.cosets.lagrange]]), which with statement 1 is statement 2. If $H$ is finite, $\operatorname{im} f$ is a subgroup of the finite group $H$, so its order divides $\lvert H \rvert$ by Lagrange's theorem: statement 3. If both are finite with coprime orders, $\lvert \operatorname{im} f \rvert$ divides both $\lvert G \rvert$ and $\lvert H \rvert$, so it is $1$, and $\operatorname{im} f = \lbrace e \rbrace$: statement 4 ([[tech.squeeze-by-coprime-divisibility]]). $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.cosets.index]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.order-of-image.proof-count-the-fibres of=grp.homs.order-of-image check=attacked -->
**Second proof of statement 2: sort $G$ by the value of $f$.**

*Idea.* Put each element of a finite group $G$ in a pile according to its image. There is one pile for each element of the image, and every pile is a coset of the kernel, so all piles have the same size.

Let $G$ be finite and $K = \ker f$. For $x \in \operatorname{im} f$ let $F_x = \lbrace a \in G : f(a) = x \rbrace$. Every element $a$ of $G$ lies in exactly one of these sets, namely $F_{f(a)}$, so

$$\lvert G \rvert = \sum_{x \in \operatorname{im} f} \lvert F_x \rvert .$$

Fix $x \in \operatorname{im} f$ and choose $a$ with $f(a) = x$. For $b \in G$, $f(b) = f(a)$ exactly when $a^{-1}b \in K$, so $F_x = aK$ ([[tech.fibres-are-cosets]]). The map $k \mapsto ak$ from $K$ to $aK$ is surjective by the definition of $aK$, and injective because $ak = ak'$ gives $k = k'$ on multiplying by $a^{-1}$. So $\lvert F_x \rvert = \lvert K \rvert$ for every $x$, the sum has $\lvert \operatorname{im} f \rvert$ equal terms, and $\lvert G \rvert = \lvert \operatorname{im} f \rvert \cdot \lvert K \rvert$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]] only. It uses neither the quotient group nor Lagrange's theorem.
*Packaging.* Direct: a count of one set, sorted into equal piles.

**Comparing the two proofs.** They share the fact that fibres are cosets, so they are one idea in two forms. The first needs the quotient group and Lagrange's theorem and gives statement 1 for infinite groups as well. The second needs neither and proves a special case of Lagrange's theorem on the way: applied to the projection $G \to G/N$ it gives $\lvert G \rvert = [G : N] \cdot \lvert N \rvert$ for a normal subgroup $N$. It is the fibre-counting proof of the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser.proof-count-fibres]]) for the action $a \cdot h = f(a)h$ of $G$ on the set $H$.

<!-- unit: kind=proof id=grp.homs.quotient-of-product.proof-surjection-onto-the-product of=grp.homs.quotient-of-product check=attacked -->
**First proof of the theorem on quotients of products: a homomorphism on the product itself.**

*Idea.* Do not define anything on cosets. Send a pair to the pair of its cosets; this is a surjective homomorphism defined on $H_1 \times H_2$, and its kernel is $N_1 \times N_2$.

Define $p : H_1 \times H_2 \to (H_1/N_1) \times (H_2/N_2)$ by $p(h_1, h_2) = (h_1 N_1, h_2 N_2)$. No choice is involved in this definition.

*$p$ is a homomorphism.* $p\big((h_1, h_2)(h_1', h_2')\big) = (h_1 h_1' N_1,\ h_2 h_2' N_2) = (h_1 N_1, h_2 N_2)(h_1' N_1, h_2' N_2)$, by the product in each quotient and the componentwise product of pairs ([[tech.map-into-a-product-by-components]]).

*$p$ is surjective.* The pair $(h_1 N_1, h_2 N_2)$ is $p(h_1, h_2)$.

*The kernel of $p$.* The identity of the target is $(N_1, N_2)$. So $p(h_1, h_2)$ is the identity exactly when $h_1 N_1 = N_1$ and $h_2 N_2 = N_2$, that is when $h_1 \in N_1$ and $h_2 \in N_2$. So $\ker p = N_1 \times N_2$.

A kernel is a normal subgroup ([[grp.homs.kernel-normal]], [[tech.show-normal-as-a-kernel]]), so $N_1 \times N_2 \trianglelefteq H_1 \times H_2$. By [[grp.homs.first-isomorphism]], the rule sending the coset of $(h_1, h_2)$ to $p(h_1, h_2) = (h_1 N_1, h_2 N_2)$ is an isomorphism from $(H_1 \times H_2)/(N_1 \times N_2)$ onto $\operatorname{im} p = (H_1/N_1) \times (H_2/N_2)$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.homs.kernel-normal]], [[grp.products.direct-product]], [[grp.cosets.quotient-group]].
*Packaging.* Direct ([[tech.identify-a-quotient-by-a-surjection]]).

<!-- unit: kind=proof id=grp.homs.quotient-of-product.proof-map-on-cosets of=grp.homs.quotient-of-product check=attacked -->
**Second proof: the map on cosets, checked by hand.**

*Idea.* The same isomorphism, with each thing the first isomorphism theorem supplied now verified directly.

Write $P = H_1 \times H_2$ and $N = N_1 \times N_2$.

*$N$ is a normal subgroup.* It contains $(e, e)$ and is closed under products and inverses, because each of these is computed coordinate by coordinate and $N_1$, $N_2$ are subgroups. For $(h_1, h_2) \in P$ and $(n_1, n_2) \in N$, the conjugate $(h_1, h_2)(n_1, n_2)(h_1, h_2)^{-1} = (h_1 n_1 h_1^{-1},\ h_2 n_2 h_2^{-1})$ lies in $N$, because $N_1$ and $N_2$ are normal ([[grp.cosets.normal-subgroup]]).

*The rule is well defined and injective.* For pairs $(h_1, h_2)$ and $(h_1', h_2')$,

$$(h_1, h_2)N = (h_1', h_2')N \iff (h_1^{-1} h_1',\ h_2^{-1} h_2') \in N_1 \times N_2 \iff h_1 N_1 = h_1' N_1 \ \text{and}\ h_2 N_2 = h_2' N_2 ,$$

by [[grp.cosets.coset-equality]] in $P$ and then in $H_1$ and $H_2$. Read from left to right, this says that $\Phi\big((h_1, h_2)N\big) = (h_1 N_1, h_2 N_2)$ does not depend on the pair chosen to name the coset ([[tech.check-well-definedness]]). Read from right to left, it says that $\Phi$ is injective.

*$\Phi$ is a homomorphism and is surjective.* $\Phi\big((h_1, h_2)N \cdot (h_1', h_2')N\big) = \Phi\big((h_1 h_1', h_2 h_2')N\big) = (h_1 h_1' N_1, h_2 h_2' N_2) = \Phi\big((h_1, h_2)N\big)\, \Phi\big((h_1', h_2')N\big)$, and $(h_1 N_1, h_2 N_2) = \Phi\big((h_1, h_2)N\big)$. $\blacksquare$

*Uses.* [[grp.cosets.coset-equality]], [[grp.cosets.normal-subgroup]], [[grp.cosets.quotient-group]], [[grp.products.direct-product]].
*Packaging.* Direct.

**Comparing the two proofs.** They are one idea: the second repeats Proof A of the first isomorphism theorem inside a particular case. The comparison is of labour. The first proof has three short checks (homomorphism, surjective, kernel), none of which involves a choice of representative, and normality of $N_1 \times N_2$ comes free. The second has six (subgroup, normal, well defined, injective, homomorphism, surjective), and the well-definedness check is one a writer can forget without the proof looking wrong. The same statement and both proofs hold for a product of any family of groups ([[grp.products.infinite-direct-product]]).

<!-- unit: kind=proof id=grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n of=grp.homs.homs-from-cyclic check=attacked -->
**A fourth proof of the theorem on homomorphisms out of a cyclic group ([[grp.homs.homs-from-cyclic]]): factor $k \mapsto h^k$ through $\mathbb{Z}/n\mathbb{Z}$.**

*The statement.* The theorem is proved in the lesson on maps from cyclic groups; it says the following. Let $a$ be an element of a group, let $A = \langle a \rangle$, and let $h$ be an element of a group $H$.

1. If $a$ has infinite order, there is exactly one homomorphism $\varphi : A \to H$ with $\varphi(a) = h$, and $\varphi(a^k) = h^k$ for every integer $k$.
2. If $a$ has finite order $n$, there is a homomorphism $\varphi : A \to H$ with $\varphi(a) = h$ if and only if $h^n = e$. When it exists it is unique, and $\varphi(a^k) = h^k$ for every integer $k$.
3. Every homomorphism $\varphi : A \to H$ arises in this way from exactly one $h$, namely $h = \varphi(a)$.

*Idea.* The rule $k \mapsto h^k$ is a homomorphism on $\mathbb{Z}$ with no condition on $h$ at all. A cyclic group is a copy of a quotient $\mathbb{Z}/n\mathbb{Z}$, and the rule passes to that quotient exactly when $n\mathbb{Z}$ lies in its kernel, that is, when $h^n = e$.

Fix $a$, $A = \langle a \rangle$, $H$ and $h \in H$ as in the statement. Write $n$ for the order of $a$ if it is finite, and $n = 0$ if $a$ has infinite order, so that $n\mathbb{Z} = \lbrace 0 \rbrace$ in that case. By [[grp.homs.eg-cyclic-groups-as-quotients-of-z]], a worked case of the first isomorphism theorem that reaches [[grp.foundations.cyclic-classification]], the map $\theta : \mathbb{Z} \to A$, $\theta(k) = a^k$, is a surjective homomorphism with kernel $n\mathbb{Z}$, and $\bar\theta : \mathbb{Z}/n\mathbb{Z} \to A$, $\bar\theta(k + n\mathbb{Z}) = a^k$, is an isomorphism. That example uses only the first isomorphism theorem, the laws of exponents and the subgroups of $\mathbb{Z}$, not the theorem proved here. Let $p : \mathbb{Z} \to H$, $p(k) = h^k$; it is a homomorphism because $h^{k + l} = h^k h^l$ ([[grp.foundations.laws-of-exponents]]).

*Existence, in parts 1 and 2.* Suppose that $a$ has infinite order, or that it has finite order $n$ and $h^n = e$. In either case $n\mathbb{Z} \subseteq \ker p$: for $n = 0$ because $p(0) = e$, and otherwise because $p(nq) = (h^n)^q = e$. By parts 1 and 2 of [[grp.homs.quotient-universal-property]] there is a homomorphism $\bar p : \mathbb{Z}/n\mathbb{Z} \to H$ with $\bar p(k + n\mathbb{Z}) = h^k$ ([[tech.factor-through-the-quotient]]). The composite $\varphi = \bar p \circ \bar\theta^{-1} : A \to H$ is a homomorphism, as a composite of two, and $\varphi(a^k) = \bar p(k + n\mathbb{Z}) = h^k$ for every integer $k$; in particular $\varphi(a) = h$.

*The condition $h^n = e$ is necessary, in part 2.* If $a$ has finite order $n$ and $\varphi : A \to H$ is a homomorphism with $\varphi(a) = h$, then $h^n = \varphi(a^n) = \varphi(e) = e$.

*Uniqueness and the formula, in parts 1 and 2.* A homomorphism $\psi$ with $\psi(a) = h$ sends $k$-th powers to $k$-th powers ([[grp.homs.hom-preserves-structure]]), so $\psi(a^k) = h^k$ for every integer $k$; every element of $A$ is a power of $a$, so $\psi$ is determined by $h$ ([[tech.pin-down-a-map-by-generator-images]]).

*Part 3.* Let $\varphi : A \to H$ be a homomorphism and put $h = \varphi(a)$. By the uniqueness just proved, $\varphi$ is the homomorphism attached to $h$ in part 1 or part 2 (when $a$ has finite order $n$, $h^n = e$ by the necessity just shown, so part 2 applies). It is attached to no other element $h'$, because the homomorphism attached to $h'$ takes the value $h' \ne h$ at $a$. $\blacksquare$

*Uses.* [[grp.homs.quotient-universal-property]], [[grp.homs.eg-cyclic-groups-as-quotients-of-z]] (for the isomorphism $\bar\theta$), [[grp.foundations.laws-of-exponents]], [[grp.homs.hom-preserves-structure]].
*Packaging.* Direct.

Compared with the proof that checks exponents ([[grp.homs.homs-from-cyclic.proof-exponents-agree]]), the check that $a^k \mapsto h^k$ does not depend on the exponent $k$ chosen for an element has become the single check $n \in \ker p$, and the universal property has done the rest. The arithmetic fact spent is the same, that $h^n = e$ absorbs every multiple of $n$ in an exponent, so by the standard of this library this is the same idea in the language of quotients. What it adds is the pattern: to map out of a group given as a quotient, map out of the bigger group and check the kernel.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-quotients-by-surjections check=attacked -->
**Example (a table of quotients, each identified by a homomorphism).** In every row the first isomorphism theorem is applied to the homomorphism in the second column. The modulus of a complex number $z$ is written $\lvert z \rvert$.

| Group | Homomorphism | Kernel | Image | Conclusion |
|---|---|---|---|---|
| $GL_n(\mathbb{R})$, $n \ge 1$ | $A \mapsto \det A$, to $\mathbb{R}^{\times}$ | $SL_n(\mathbb{R})$ | $\mathbb{R}^{\times}$ | $GL_n(\mathbb{R})/SL_n(\mathbb{R}) \cong \mathbb{R}^{\times}$ |
| $(\mathbb{R}, +)$ | $t \mapsto e^{2\pi i t}$, to $\mathbb{C}^{\times}$ | $\mathbb{Z}$ | $\mathbb{T}$ | $\mathbb{R}/\mathbb{Z} \cong \mathbb{T}$ |
| $\mathbb{C}^{\times}$ | $z \mapsto \lvert z \rvert$, to $\mathbb{R}^{\times}$ | $\mathbb{T}$ | $\mathbb{R}_{>0}$ | $\mathbb{C}^{\times}/\mathbb{T} \cong \mathbb{R}_{>0}$ |
| $\mathbb{C}^{\times}$ | $z \mapsto z / \lvert z \rvert$, to $\mathbb{C}^{\times}$ | $\mathbb{R}_{>0}$ | $\mathbb{T}$ | $\mathbb{C}^{\times}/\mathbb{R}_{>0} \cong \mathbb{T}$ |
| $\mathbb{R}^{\times}$ | $x \mapsto x^2$, to $\mathbb{R}^{\times}$ | $\lbrace 1, -1 \rbrace$ | $\mathbb{R}_{>0}$ | $\mathbb{R}^{\times}/\lbrace 1, -1 \rbrace \cong \mathbb{R}_{>0}$ |
| $(\mathbb{Z}, +)$ | $k \mapsto a^k$, to $C_n = \langle a \rangle$ | $n\mathbb{Z}$ | $C_n$ | $\mathbb{Z}/n\mathbb{Z} \cong C_n$ |
| $S_n$, $n \ge 2$ | the sign, to $\lbrace 1, -1 \rbrace$ | $A_n$ | $\lbrace 1, -1 \rbrace$ | $S_n/A_n \cong C_2$ |

The reasons, row by row. *Determinant:* $\det(AB) = \det A \det B$; the diagonal matrix with entries $t, 1, \dots, 1$ has determinant $t$, so every non-zero real is a value. *Winding:* this is Case 2 of the opening pair, and it is treated in the example on the circle, [[grp.homs.eg-circle-as-quotient]], below. *Modulus:* $\lvert zw \rvert = \lvert z \rvert \lvert w \rvert$; the modulus is $1$ exactly on $\mathbb{T}$; a positive real $t$ is its own modulus, and no modulus is negative. *Direction:* $zw / \lvert zw \rvert = (z/\lvert z \rvert)(w/\lvert w \rvert)$; $z = \lvert z \rvert$ exactly when $z$ is a positive real; and each $u \in \mathbb{T}$ is $u / \lvert u \rvert$. *Squaring:* $(xy)^2 = x^2 y^2$ because real numbers commute; $x^2 = 1$ exactly for $x = \pm 1$; the squares of non-zero reals are the positive reals. *Powers:* this row is worked out in the next example, [[grp.homs.eg-cyclic-groups-as-quotients-of-z]]. *Sign:* the sign is a homomorphism ([[grp.permutations.sign]]) whose kernel is by definition $A_n$ ([[grp.permutations.alternating-group]]), and a transposition has sign $-1$, so both values are taken when $n \ge 2$.

In the third and fourth rows the same group $\mathbb{C}^{\times}$ is divided by two different subgroups, and the two quotients are each isomorphic to the other subgroup. This reflects the fact that every non-zero complex number is a positive real times a number of modulus $1$, in exactly one way: $z = \lvert z \rvert \cdot (z / \lvert z \rvert)$, and if $z = ru$ with $r > 0$ and $\lvert u \rvert = 1$ then $\lvert z \rvert = r$, so $u = z / \lvert z \rvert$. (For the general pattern, a group that is the internal direct product of two subgroups, see [[grp.products.internal-direct-product]].)

<!-- unit: kind=example id=grp.homs.eg-cyclic-groups-as-quotients-of-z check=attacked -->
**Example (every cyclic group is a quotient of $\mathbb{Z}$).** This is a worked application of the first isomorphism theorem. It reaches the classification of cyclic groups, [[grp.foundations.cyclic-classification]]: every cyclic group is isomorphic to $\mathbb{Z}$ or to $\mathbb{Z}/n\mathbb{Z}$ for one $n \ge 1$, and two cyclic groups of the same order are isomorphic. That statement belongs to the cluster on foundations, where it is proved without quotients; here it falls out of a single homomorphism.

Let $C = \langle a \rangle$ be a cyclic group. Define $\varphi : \mathbb{Z} \to C$ by $\varphi(k) = a^k$. It is a homomorphism from the additive group $\mathbb{Z}$, because $a^{k + l} = a^k a^l$ ([[grp.foundations.laws-of-exponents]]), and it is surjective, because every element of $\langle a \rangle$ is a power of $a$. Its kernel is a subgroup of $\mathbb{Z}$, so $\ker \varphi = n\mathbb{Z}$ for exactly one integer $n \ge 0$ ([[grp.foundations.subgroups-of-z]]). By [[grp.homs.first-isomorphism]], applied to this surjection ([[tech.identify-a-quotient-by-a-surjection]]),

$$\mathbb{Z}/n\mathbb{Z} \cong C, \qquad k + n\mathbb{Z} \mapsto a^k .$$

If $n = 0$ the kernel is $\lbrace 0 \rbrace$, so $\mathbb{Z}/n\mathbb{Z}$ is a copy of $\mathbb{Z}$ and $C \cong \mathbb{Z}$; then $a$ has infinite order. If $n \ge 1$ then $C \cong \mathbb{Z}/n\mathbb{Z}$, which has $n$ elements; so $n = \lvert C \rvert$, and $n$ is also the order of $a$, the least positive integer with $a^n = e$, because $\ker\varphi = n\mathbb{Z}$ is the set of all $k$ with $a^k = e$. So two cyclic groups of the same order, finite or infinite, are both isomorphic to the same $\mathbb{Z}/n\mathbb{Z}$, and hence to each other.

The pattern is the method of [[grp.homs.eg-define-on-the-group-not-the-cosets]] with $G = \mathbb{Z}$: nothing was defined on cosets of $n\mathbb{Z}$, and the integer $n$ was not chosen in advance but read off as the generator of the kernel. The fourth proof of [[grp.homs.homs-from-cyclic]] uses the isomorphism found here.

<!-- unit: kind=example id=grp.homs.eg-circle-as-quotient check=attacked -->
**Example (three models of the circle group, obtained as one quotient).** Three facts about the exponential function are taken from analysis: $e^{i(x+y)} = e^{ix} e^{iy}$ for real $x, y$; $e^{ix} = 1$ exactly when $x$ is an integer multiple of $2\pi$; and every complex number of modulus $1$ is $e^{ix} = \cos x + i \sin x$ for some real $x$.

*$\mathbb{R}/\mathbb{Z} \cong \mathbb{T}$.* Let $w : \mathbb{R} \to \mathbb{C}^{\times}$, $w(t) = e^{2\pi i t}$. The first fact says that $w$ is a homomorphism from $(\mathbb{R}, +)$. The second says that $\ker w = \mathbb{Z}$. The third, with $\lvert e^{ix} \rvert = 1$, says that $\operatorname{im} w = \mathbb{T}$. By [[grp.homs.first-isomorphism]], $t + \mathbb{Z} \mapsto e^{2\pi i t}$ is an isomorphism $\mathbb{R}/\mathbb{Z} \to \mathbb{T}$.

*$\mathbb{R}/\mathbb{Z} \cong SO_2(\mathbb{R})$.* Let $\rho : \mathbb{R} \to GL_2(\mathbb{R})$ send $t$ to the rotation of the plane through the angle $2\pi t$,

$$\rho(t) = \begin{pmatrix} \cos 2\pi t & -\sin 2\pi t \\ \sin 2\pi t & \cos 2\pi t \end{pmatrix} .$$

The addition formulas for sine and cosine say that $\rho(s + t) = \rho(s)\rho(t)$. The matrix $\rho(t)$ is the identity exactly when $\cos 2\pi t = 1$ and $\sin 2\pi t = 0$, that is when $t \in \mathbb{Z}$. The image of $\rho$ is $SO_2(\mathbb{R})$, the group of real $2 \times 2$ matrices $A$ with $A A^{\mathsf T} = I$ and $\det A = 1$: each $\rho(t)$ is such a matrix, and conversely, for such a matrix $A$ the equation $A A^{\mathsf T} = I$ says that $A^{\mathsf T}$ is the inverse of $A$, so $A^{\mathsf T} A = I$ as well, which says that the columns of $A$ have length $1$ and are perpendicular. So the first column of $A$ is a vector $(c, s)$ of length $1$, its second column is a vector of length $1$ perpendicular to the first, so it is $(-s, c)$ or $(s, -c)$, and the determinant is $1$ only for $(-s, c)$; writing $c = \cos 2\pi t$, $s = \sin 2\pi t$ gives $A = \rho(t)$. So $\mathbb{R}/\mathbb{Z} \cong SO_2(\mathbb{R})$ by $t + \mathbb{Z} \mapsto \rho(t)$.

*Consequently $\mathbb{T} \cong SO_2(\mathbb{R})$*, since both are isomorphic to $\mathbb{R}/\mathbb{Z}$; the composite isomorphism sends $\cos x + i \sin x$ to the rotation through $x$. The lesson on isomorphisms proves the same three isomorphisms by writing the maps down directly; here none of the maps had to be defined on a coset.

*Other periods.* The homomorphism $t \mapsto e^{it}$ has kernel $2\pi\mathbb{Z}$ and the same image, so $\mathbb{R}/2\pi\mathbb{Z} \cong \mathbb{T}$ too: angles are real numbers up to multiples of $2\pi$. For any real $c \ne 0$, $t \mapsto e^{2\pi i t / c}$ gives $\mathbb{R}/c\mathbb{Z} \cong \mathbb{T}$.

*Elements of finite order.* The coset $t + \mathbb{Z}$ has finite order exactly when $nt \in \mathbb{Z}$ for some $n \ge 1$, that is when $t$ is rational. Under the isomorphism these cosets go to the roots of unity. The cosets of $0, \tfrac1n, \dots, \tfrac{n-1}{n}$ form the only subgroup of order $n$: in a subgroup of order $n$ the order of every element divides $n$ ([[grp.cosets.order-of-element-divides]]), so each of its elements $t + \mathbb{Z}$ has $nt \in \mathbb{Z}$, that is $t \in \tfrac1n \mathbb{Z}$; there are exactly $n$ such cosets, so the subgroup consists of all of them. It is cyclic, generated by $\tfrac1n + \mathbb{Z}$; the isomorphism $t + \mathbb{Z} \mapsto e^{2\pi i t}$ sends the coset of $\tfrac kn$ to $e^{2\pi i k/n}$, so it sends this subgroup onto the $n$-th roots of unity. (For these groups see also [[grp.zoo.circle]] and [[grp.zoo.q-and-q-mod-z]].)

<!-- unit: kind=example id=grp.homs.eg-define-on-the-group-not-the-cosets check=attacked -->
**Example (the method: define the map on the group, not on the cosets).** To prove that a quotient $G/N$ is isomorphic to a group $Q$ that has been guessed:

1. write down a map $f : G \to Q$ on elements of $G$, and check that it is a homomorphism;
2. check that $f$ is surjective onto $Q$; if $f$ was first written with a larger target, find its image and take $Q$ to be the image;
3. compute $\ker f$ and check that it is $N$;
4. quote [[grp.homs.first-isomorphism]]: $G/N \cong Q$, by $aN \mapsto f(a)$.

Nothing is ever defined on a coset, so there is no well-definedness to check, and the normality of $N$ is a by-product of step 3. This is [[tech.identify-a-quotient-by-a-surjection]].

*An instance.* Let $G = \mathbb{Z} \times \mathbb{Z}$ under addition and $N = \langle (1, 1) \rangle = \lbrace (k, k) : k \in \mathbb{Z} \rbrace$. Two pairs differ by an element of $N$ exactly when they have the same difference of coordinates, which suggests $Q = \mathbb{Z}$ and $f(x, y) = x - y$. Step 1: $f\big((x, y) + (x', y')\big) = (x + x') - (y + y') = f(x, y) + f(x', y')$. Step 2: $f(x, 0) = x$. Step 3: $f(x, y) = 0$ exactly when $x = y$, that is when $(x, y) \in N$. Step 4: $(\mathbb{Z} \times \mathbb{Z})/\langle (1, 1) \rangle \cong \mathbb{Z}$.

The first proof of [[grp.homs.quotient-of-product]] and every row of the table above follow the same four steps; in rows two to five the stated target is larger than the image, and step 2 takes $Q$ to be the image. Exercise 18 finds $(\mathbb{Z} \times \mathbb{Z})/\langle (a, b) \rangle$ for every pair $(a, b)$.

<!-- unit: kind=example id=grp.homs.eg-reduction-z12-to-z4 check=attacked,script -->
**Example (an induced map that is not injective).** Let $f : \mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}$ be reduction modulo $4$, $f(x) = x + 4\mathbb{Z}$, with kernel $4\mathbb{Z}$, and let $N = 12\mathbb{Z}$. Since $12\mathbb{Z} \subseteq 4\mathbb{Z}$, the universal property gives a homomorphism

$$g : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}, \qquad g(x + 12\mathbb{Z}) = x + 4\mathbb{Z} .$$

By part 2 of [[grp.homs.quotient-universal-property]], its image is $\operatorname{im} f = \mathbb{Z}/4\mathbb{Z}$ and its kernel is $4\mathbb{Z}/12\mathbb{Z}$, the three cosets $12\mathbb{Z}$, $4 + 12\mathbb{Z}$, $8 + 12\mathbb{Z}$. It is not injective, because $12\mathbb{Z} \ne 4\mathbb{Z}$. Applying the first isomorphism theorem to $g$ gives

$$(\mathbb{Z}/12\mathbb{Z})\,/\,(4\mathbb{Z}/12\mathbb{Z}) \cong \mathbb{Z}/4\mathbb{Z},$$

an instance of the third isomorphism theorem ([[grp.homs.third-isomorphism]]).

<!-- unit: kind=example id=grp.homs.eg-homs-out-of-cn check=attacked,script -->
**Example (counting homomorphisms out of a finite cyclic group).** Let $C_n = \langle a \rangle$ be cyclic of order $n$ and let $H$ be a group. By [[grp.homs.homs-from-cyclic]], proved above by factoring $k \mapsto h^k$ through $\mathbb{Z}/n\mathbb{Z}$, sending a homomorphism $\varphi : C_n \to H$ to $\varphi(a)$ is a bijection from the set of homomorphisms $C_n \to H$ to the set of elements $h \in H$ with $h^n = e$. So counting homomorphisms out of $C_n$ is counting solutions of $h^n = e$ in the target.

*Two counts.* There are $4$ homomorphisms from $C_4$ to $S_3$, because the elements $h \in S_3$ with $h^4 = e$ are $e$ and the three transpositions: the two $3$-cycles have order $3$, which does not divide $4$. There are $2$ homomorphisms from $C_6$ to $C_4$, because in $C_4 = \langle c \rangle$ the condition $h^6 = e$ is the condition $h^2 = e$ (as $h^4 = e$ always), which $e$ and $c^2$ satisfy.

<!-- unit: kind=false-statement id=grp.homs.false-any-rule-on-cosets check=attacked,script -->
**False: "a homomorphism $f$ on $G$ gives a map $aN \mapsto f(a)$ on $G/N$, for any normal subgroup $N$" (the hypothesis $N \subseteq \ker f$, dropped).**

*Why it is tempting.* The formula $aN \mapsto f(a)$ can always be written down, and for $N = \ker f$ it is the first isomorphism theorem.

*Witness.* Let $f : \mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}$ be reduction modulo $4$ and $N = 6\mathbb{Z}$. The "rule" $x + 6\mathbb{Z} \mapsto x + 4\mathbb{Z}$ from $\mathbb{Z}/6\mathbb{Z}$ to $\mathbb{Z}/4\mathbb{Z}$ is not a map: $0 + 6\mathbb{Z}$ and $6 + 6\mathbb{Z}$ are the same coset, but $0 + 4\mathbb{Z} \ne 6 + 4\mathbb{Z}$. Here $N = 6\mathbb{Z}$ is not contained in $\ker f = 4\mathbb{Z}$, since $6 \notin 4\mathbb{Z}$. The same happens with smaller moduli: $x + 2\mathbb{Z} \mapsto x + 3\mathbb{Z}$ would send the one coset $0 + 2\mathbb{Z} = 2 + 2\mathbb{Z}$ to both $0 + 3\mathbb{Z}$ and $2 + 3\mathbb{Z}$. In general $x + m\mathbb{Z} \mapsto x + n\mathbb{Z}$ is a map exactly when $m\mathbb{Z} \subseteq n\mathbb{Z}$, that is when $n$ divides $m$.

*Where the argument fails.* At the step (i) $\Rightarrow$ (ii) of the proof of the universal property: $f(an) = f(a)f(n)$ equals $f(a)$ only if $f(n) = e$. With $a = 0$ and $n = 6$ the two values differ by $f(6) = 2 + 4\mathbb{Z}$.

<!-- unit: kind=false-statement id=grp.homs.false-quotient-is-codomain check=attacked,script -->
**False: "if $f : G \to H$ is a homomorphism then $G/\ker f \cong H$" (the hypothesis that $f$ is surjective, dropped from consequence 1).**

*Why it is tempting.* In the first examples one meets (the determinant, the sign, reduction modulo $n$) the homomorphism is onto its target, and the theorem is often remembered as "$G$ modulo the kernel is the other group".

*Witness.* The smallest is the homomorphism from the trivial group to $C_2$: the quotient has one element and the target has two. A less degenerate one: $f : \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}$, $f(x + 2\mathbb{Z}) = 2x + 4\mathbb{Z}$. It is a homomorphism with trivial kernel and image $\lbrace 0, 2 \rbrace$, so $G/\ker f$ has two elements and $H$ has four.

Case 2 of the opening pair is not a safe witness. There the image $\mathbb{T}$ is a proper subgroup of the target $\mathbb{C}^{\times}$, but for infinite groups a proper subgroup can be isomorphic to the whole group: $x \mapsto 2x$ is an isomorphism from $\mathbb{Z}$ onto its proper subgroup $2\mathbb{Z}$. So the theorem's conclusion $\mathbb{R}/\mathbb{Z} \cong \mathbb{T}$ does not by itself show that $\mathbb{R}/\mathbb{Z} \not\cong \mathbb{C}^{\times}$; a witness has to show that the quotient and the target differ as groups, as the finite witnesses do by counting. For $\mathbb{T}$ and $\mathbb{C}^{\times}$ the answer is a surprise, given in the solution of Exercise 17.

*Where the argument fails.* In Proof A, at "$\bar f$ is onto $\operatorname{im} f$": the elements reached are the values of $f$, and nothing reaches an element of $H$ outside $\operatorname{im} f$.

<!-- unit: kind=false-statement id=grp.homs.false-quotient-embeds check=attacked,script -->
**False: "a quotient $G/N$ is isomorphic to a subgroup of $G$."**

*Why it is tempting.* Pick one element from each coset; the chosen elements are in bijection with $G/N$, and they multiply "like the cosets do". For $S_3$, for $D_4$ and for every finite cyclic group the statement is true. For $C_n = \langle a \rangle$ and $N$ its subgroup of order $d$ (a divisor of $n$), the quotient $C_n/N$ is generated by the coset $aN$, so it is cyclic, and it has $n/d$ elements by Lagrange's theorem; and $C_n$ has a cyclic subgroup of order $n/d$, namely $\langle a^d \rangle$ ([[grp.foundations.subgroups-of-cyclic]]). Two cyclic groups of the same order are isomorphic ([[grp.foundations.cyclic-classification]]), so $C_n/N$ is isomorphic to a subgroup of $C_n$.

*Witness.* Let $G = Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ ([[grp.zoo.q8]]) and $N = Z(Q_8) = \lbrace 1, -1 \rbrace$. The quotient has four elements, and the square of each is the identity coset, because $i^2 = j^2 = k^2 = -1 \in N$. So $Q_8/N \cong V_4$. But $Q_8$ has exactly one element of order $2$, namely $-1$, while $V_4$ has three; so no subgroup of $Q_8$ is isomorphic to $V_4$ ([[tech.distinguish-by-an-invariant]]). No group of order less than $8$ is a witness, and among the five groups of order $8$ only $Q_8$ is: the check script compares the quotients and the subgroups of every group in the lists of [[grp.classification.order-up-to-7]] and [[grp.classification.order-8]] ([[tech.search-the-small-groups-first]]). An infinite witness: $\mathbb{Z}/2\mathbb{Z}$ has an element of order $2$ and $\mathbb{Z}$ has none, since $2x = 0$ forces $x = 0$.

*Where the argument fails.* At "they multiply like the cosets do". If $a$ and $b$ are the chosen elements of two cosets, $ab$ lies in the coset $abN$, but it need not be the element chosen from that coset: it is the chosen element times some element of $N$. In $Q_8$, whichever elements are chosen from the cosets of $i$ and of $1$, the square of the first is $-1$, which is not the element chosen from $N$ unless that is $-1$, and then the square of the element chosen from $N$ is $1$, which is not $-1$. A set of coset representatives that is closed under multiplication is a subgroup meeting every coset once, a *complement* of $N$; the theorem says nothing about its existence ([[grp.products.complement]]).

<!-- unit: kind=false-statement id=grp.homs.false-kernel-times-image check=attacked,script -->
**False: "$G$ is isomorphic to $\ker f \times \operatorname{im} f$."**

*Why it is tempting.* For finite $G$ the orders agree: $\lvert G \rvert = \lvert \ker f \rvert \cdot \lvert \operatorname{im} f \rvert$. In linear algebra the corresponding statement is true: a vector space is isomorphic to the direct sum of the kernel and the image of any linear map out of it.

*Witness.* Let $G = C_4 = \langle a \rangle$ and $f : C_4 \to C_4$, $f(x) = x^2$, a homomorphism because $C_4$ is abelian. Then $\ker f = \lbrace e, a^2 \rbrace$ and $\operatorname{im} f = \lbrace e, a^2 \rbrace$, both of order $2$, and $C_2 \times C_2$ has no element of order $4$, so it is not isomorphic to $C_4$. This is the smallest witness: a group of order $1$, $2$ or $3$ has only itself and the trivial subgroup as possible kernels, and then the statement holds; and for $V_4$, the other group of order $4$, it holds for every homomorphism (checked by the script). A witness of another kind is the sign on $S_3$: kernel $A_3 \cong C_3$, image of order $2$, and $C_3 \times C_2$ is abelian while $S_3$ is not.

*Where the argument fails.* The equality of orders is an equality of numbers and gives no map. The natural way to obtain such an isomorphism would be to make $G$ the internal direct product of $\ker f$ and a subgroup, and for that one needs a subgroup of $G$ that the homomorphism maps isomorphically onto the image and whose elements commute with the kernel. This describes where the natural argument breaks, not a test for the isomorphism: it does not exclude an isomorphism found some other way. For the two witnesses the invariants above settle the matter. In $C_4$ there is no such subgroup at all, since the only subgroup of order $2$ is the kernel itself; in $S_3$ there is one that maps isomorphically onto the image, $\langle (1\,2) \rangle$, but it does not commute with the kernel. Exercise 15 says what can be salvaged. For vector spaces a subspace complementary to the kernel always exists, which is why the linear statement is true.

<!-- unit: kind=false-statement id=grp.homs.false-iso-subgroups-iso-quotients check=attacked,script -->
**False: "if $N$ and $M$ are normal subgroups of $G$ and $N \cong M$, then $G/N \cong G/M$."**

*Why it is tempting.* The notation $G/N$ looks like a function of two groups, and isomorphic groups are interchangeable for every question that can be asked about a group by itself.

*Witness, infinite.* Let $G = \langle a \rangle$ be an infinite cyclic group. The subgroups $\langle a^2 \rangle$ and $\langle a^3 \rangle$ are both infinite cyclic, so they are isomorphic to each other (and to $G$). But $G/\langle a^2 \rangle$ has $2$ elements and $G/\langle a^3 \rangle$ has $3$. In additive notation: $2\mathbb{Z} \cong 3\mathbb{Z}$, while $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$ have different orders. Isomorphic subgroups can even have different indices.

*Witness, finite.* Let $G = C_4 \times C_2$ with $C_4 = \langle a \rangle$ and $C_2 = \langle b \rangle$, and put $N = \langle (a^2, e) \rangle$ and $M = \langle (e, b) \rangle$. Both have order $2$, so $N \cong M$, and both are normal because $G$ is abelian. By [[grp.homs.quotient-of-product]], $G/N \cong (C_4/\langle a^2 \rangle) \times C_2 \cong C_2 \times C_2$ and $G/M \cong C_4 \times (C_2/C_2) \cong C_4$. These are not isomorphic: in $G/N$ every square is the identity, and in $G/M$ the coset of $(a, e)$ has order $4$. No group of order less than $8$ is a witness (checked by the script against the list of [[grp.classification.order-up-to-7]]).

*Where the argument fails.* An isomorphism $\theta : N \to M$ knows only the elements of $N$. The quotient $G/N$ is made of the cosets $aN$ with $a$ anywhere in $G$, so it depends on how $N$ sits inside $G$, not only on $N$ as a group. The conclusion does hold when some automorphism of $G$ carries $N$ onto $M$ (Exercise 11); in $\mathbb{Z}$ the only automorphisms are $x \mapsto x$ and $x \mapsto -x$, and neither carries $2\mathbb{Z}$ onto $3\mathbb{Z}$.

<!-- unit: kind=false-statement id=grp.homs.false-iso-quotients-iso-kernels check=attacked,script -->
**False: "if $G/M \cong G/N$ then $M \cong N$."**

*Why it is tempting.* It is the previous statement turned round, and it looks like cancelling $G$ from both sides.

*Witness.* Again $G = C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$. Let $M = \langle (a, e) \rangle$, cyclic of order $4$, and $N = \langle (a^2, e), (e, b) \rangle$, of order $4$ with every square trivial, so $N \cong V_4$. Both have index $2$, so both quotients are isomorphic to $C_2$; but $M \not\cong N$. The dihedral group $D_4$ is a second witness of the same order: the rotation subgroup $\langle r \rangle \cong C_4$ and the subgroup $\langle r^2, s \rangle \cong V_4$ both have index $2$. No group of order less than $8$ is a witness (checked by the script).

*Where the argument fails.* The quotient $G/M$ forgets everything inside $M$: all of $M$ becomes one element. Two homomorphisms from $G$ onto $C_2$ have isomorphic images and need not have isomorphic kernels. A third statement of the same family, "a group is determined by a normal subgroup and the quotient by it", fails already for $C_4$ and $V_4$, each of which has a normal subgroup of order $2$ with quotient of order $2$.

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.01 form=prove marking=judged level=1 check=attacked -->
**Exercise 1.** Let $n \ge 1$, let $GL_n(\mathbb{R})$ be the group of invertible $n \times n$ real matrices, and let $SL_n(\mathbb{R})$ be the set of those with determinant $1$.

(a) Show that $SL_n(\mathbb{R})$ is a normal subgroup of $GL_n(\mathbb{R})$, and that $GL_n(\mathbb{R})/SL_n(\mathbb{R})$ is isomorphic to the group of non-zero real numbers under multiplication.
(b) Let $p$ be a prime and $\mathbb{F}_p$ the field with $p$ elements. Given that $GL_2(\mathbb{F}_p)$ has $(p^2 - 1)(p^2 - p)$ elements, how many of them have determinant $1$? Evaluate the answer for $p = 3$.

<details>
<summary>Solution</summary>

(a) The determinant is a map $\det : GL_n(\mathbb{R}) \to \mathbb{R}^{\times}$, since a matrix is invertible exactly when its determinant is not zero, and it is a homomorphism because $\det(AB) = \det(A)\det(B)$. Its kernel is the set of matrices of determinant $1$, which is $SL_n(\mathbb{R})$. A kernel is a normal subgroup ([[grp.homs.kernel-normal]]), so $SL_n(\mathbb{R}) \trianglelefteq GL_n(\mathbb{R})$. The determinant is surjective: for $t \ne 0$ the diagonal matrix with entries $t, 1, \dots, 1$ is invertible and has determinant $t$. By [[grp.homs.first-isomorphism]], $A\, SL_n(\mathbb{R}) \mapsto \det A$ is an isomorphism from $GL_n(\mathbb{R})/SL_n(\mathbb{R})$ to $\mathbb{R}^{\times}$.

(b) **Answer.** $p(p^2 - 1)$; for $p = 3$ this is $24$.

The same argument works over $\mathbb{F}_p$: $\det : GL_2(\mathbb{F}_p) \to \mathbb{F}_p^{\times}$ is a homomorphism onto the group of the $p - 1$ non-zero elements of $\mathbb{F}_p$, with kernel $SL_2(\mathbb{F}_p)$. By [[grp.homs.order-of-image]], $\lvert GL_2(\mathbb{F}_p) \rvert = \lvert SL_2(\mathbb{F}_p) \rvert \cdot (p - 1)$, so

$$\lvert SL_2(\mathbb{F}_p) \rvert = \frac{(p^2 - 1)(p^2 - p)}{p - 1} = p(p^2 - 1) .$$

For $p = 3$: $3 \cdot 8 = 24$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]], [[tech.show-normal-as-a-kernel]].

**Where else.** The order of $SL_n(\mathbb{F}_q)$ is found in the same way in [[grp.linear.order-of-sl]]. Normality could also be checked by computing $\det(BAB^{-1}) = \det A$; seeing the subgroup as a kernel makes that computation unnecessary, as it does for $A_n$ in $S_n$ ([[grp.permutations.alternating-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** For each homomorphism find the kernel and the image, and write down the isomorphism that results.

(a) $f : \mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/12\mathbb{Z}$, $f(x) = 3x$.
(b) $h : \mathbb{Z} \to \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$, $h(x) = (x + 4\mathbb{Z},\ x + 6\mathbb{Z})$.
(c) $d : \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}$, $d(x, y) = x - y$.

<details>
<summary>Solution</summary>

Write $\bar x$ for the class of the integer $x$.

(a) **Answer.** $\ker f = \lbrace \bar 0, \bar 4, \bar 8 \rbrace$; $\operatorname{im} f = \lbrace \bar 0, \bar 3, \bar 6, \bar 9 \rbrace$; the isomorphism sends the coset $\lbrace \bar 0, \bar 4, \bar 8 \rbrace$ to $\bar 0$, $\lbrace \bar 1, \bar 5, \bar 9 \rbrace$ to $\bar 3$, $\lbrace \bar 2, \bar 6, \overline{10} \rbrace$ to $\bar 6$ and $\lbrace \bar 3, \bar 7, \overline{11} \rbrace$ to $\bar 9$.

$3x \equiv 0 \pmod{12}$ exactly when $x \equiv 0 \pmod 4$, which gives the kernel. The values $3x$ are the multiples of $3$. So $f$, read as a map onto its image $\lbrace \bar 0, \bar 3, \bar 6, \bar 9 \rbrace$, is a surjective homomorphism with kernel $\lbrace \bar 0, \bar 4, \bar 8 \rbrace$, and [[grp.homs.first-isomorphism]] identifies the quotient with the image. Both are cyclic of order $4$, the first generated by the coset of $\bar 1$ and the second by $\bar 3$.

(b) **Answer.** $\ker h = 12\mathbb{Z}$; $\operatorname{im} h$ is the set of the $12$ pairs $(\bar u, \bar v)$ in which $u$ and $v$ are both even or both odd; the isomorphism is $x + 12\mathbb{Z} \mapsto (x + 4\mathbb{Z}, x + 6\mathbb{Z})$.

$h(x)$ is the identity exactly when $4$ and $6$ both divide $x$, that is when $12$ divides $x$. So $\mathbb{Z}/12\mathbb{Z} \cong \operatorname{im} h$, and the image has $12$ elements. Every value $(x + 4\mathbb{Z}, x + 6\mathbb{Z})$ has both entries of the parity of $x$, and there are $2 \cdot 3 + 2 \cdot 3 = 12$ pairs with entries of equal parity, so the image is the set of all of them. The image is a proper subgroup of the target, which has $24$ elements.

(c) **Answer.** $\ker d = \lbrace (\bar x, \bar x) : x = 0, 1, 2, 3 \rbrace$, the diagonal; $\operatorname{im} d = \mathbb{Z}/4\mathbb{Z}$; the isomorphism sends the coset of $(\bar x, \bar y)$ to $\bar x - \bar y$.

$d$ is a homomorphism because subtraction in an abelian group respects addition in each coordinate; $d(\bar x, \bar 0) = \bar x$, so it is surjective; and $\bar x - \bar y = \bar 0$ exactly when $\bar x = \bar y$. So $(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z})/\text{diagonal} \cong \mathbb{Z}/4\mathbb{Z}$.

**Techniques.** [[tech.map-into-a-product-by-components]] in (b), where the kernel of a map into a product is the intersection of the kernels of its two components, $4\mathbb{Z} \cap 6\mathbb{Z}$; [[tech.identify-a-quotient-by-a-surjection]] in (a) and (c): in (c) a homomorphism shown to be surjective, with kernel the diagonal, identifies the quotient by the diagonal; in (a) the same is done with the target replaced by the image, as in rows two to five of the table of examples.

**Where else.** Part (b) is the map of the Chinese remainder theorem for moduli that are not coprime ([[grp.products.crt-general-gcd]]); Exercise 13 treats the coprime case. The diagonal in (c) is studied for its own sake in [[grp.products.diagonal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Each line proposes a rule from one group of residues to another. Decide which of the rules are maps. For each that is, find its kernel and its image.

(a) $\mathbb{Z}/10\mathbb{Z} \to \mathbb{Z}/5\mathbb{Z}$, $x + 10\mathbb{Z} \mapsto x + 5\mathbb{Z}$.
(b) $\mathbb{Z}/5\mathbb{Z} \to \mathbb{Z}/10\mathbb{Z}$, $x + 5\mathbb{Z} \mapsto x + 10\mathbb{Z}$.
(c) $\mathbb{Z}/5\mathbb{Z} \to \mathbb{Z}/10\mathbb{Z}$, $x + 5\mathbb{Z} \mapsto 2x + 10\mathbb{Z}$.
(d) $\mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/9\mathbb{Z}$, $x + 6\mathbb{Z} \mapsto 3x + 9\mathbb{Z}$.
(e) $\mathbb{Z}/6\mathbb{Z} \to \mathbb{Z}/9\mathbb{Z}$, $x + 6\mathbb{Z} \mapsto 2x + 9\mathbb{Z}$.

Then state, for positive integers $m$, $n$ and an integer $c$, exactly when $x + m\mathbb{Z} \mapsto cx + n\mathbb{Z}$ is a map.

<details>
<summary>Solution</summary>

**Answer.** (a), (c) and (d) are maps; (b) and (e) are not. The general rule is a map exactly when $n$ divides $cm$.

*The general statement first.* The map $F : \mathbb{Z} \to \mathbb{Z}/n\mathbb{Z}$, $F(x) = cx + n\mathbb{Z}$, is a homomorphism. By part 1 of [[grp.homs.quotient-universal-property]], there is a map $g$ on $\mathbb{Z}/m\mathbb{Z}$ with $g(x + m\mathbb{Z}) = F(x)$ exactly when $m\mathbb{Z} \subseteq \ker F$. Since $\ker F$ is a subgroup, this holds exactly when $m \in \ker F$, that is when $n$ divides $cm$. When it holds, $g$ is a homomorphism with the same image as $F$ and with kernel $(\ker F)/m\mathbb{Z}$.

(a) $c = 1$: $5$ divides $10$. A map. Its image is all of $\mathbb{Z}/5\mathbb{Z}$; its kernel is $5\mathbb{Z}/10\mathbb{Z}$, the two classes of $0$ and $5$.

(b) $c = 1$: $10$ does not divide $5$. Not a map: $0$ and $5$ name the same class modulo $5$ and are sent to different classes modulo $10$.

(c) $c = 2$: $10$ divides $2 \cdot 5$. A map. $2x \equiv 0 \pmod{10}$ exactly when $5$ divides $x$, so $\ker F = 5\mathbb{Z}$ and the kernel of the induced map is trivial: it is injective. Its image is the set of classes of $0, 2, 4, 6, 8$.

(d) $c = 3$: $9$ divides $3 \cdot 6$. A map. $3x \equiv 0 \pmod 9$ exactly when $3$ divides $x$, so the kernel is $3\mathbb{Z}/6\mathbb{Z}$, the classes of $0$ and $3$. The image is the set of classes of $0, 3, 6$.

(e) $c = 2$: $9$ does not divide $2 \cdot 6 = 12$. Not a map: $0$ and $6$ name the same class modulo $6$, and $2 \cdot 0 = 0$, $2 \cdot 6 = 12 \equiv 3 \pmod 9$.

**Techniques.** [[tech.factor-through-the-quotient]], which here decides the question that [[tech.check-well-definedness]] asks: instead of comparing two representatives, one checks that the generator $m$ of $m\mathbb{Z}$ lies in a kernel.

**Where else.** The false statement [[grp.homs.false-any-rule-on-cosets]] is case (b) with other moduli. The same test, applied to the relations of a presentation in place of the single relation "$m$ times the generator is zero", is [[grp.free.von-dyck]]. Counting the values of $c$ that work gives the number of homomorphisms between two cyclic groups, which feeds [[grp.homs.aut-of-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) If $f : G \to H$ is a surjective homomorphism of finite groups, then $\lvert H \rvert$ divides $\lvert G \rvert$.
(b) If $f : G \to H$ and $f' : G \to H'$ are homomorphisms with $\ker f = \ker f'$, then $\operatorname{im} f \cong \operatorname{im} f'$.
(c) If $f, f' : G \to H$ are homomorphisms with the same kernel and the same image, then $f = f'$.
(d) $S_3$ has a subgroup isomorphic to $C_3$, so it has a quotient isomorphic to $C_3$.
(e) If $G$ is a finite group, $N \trianglelefteq G$ and $G/N \cong G$, then $N = \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) False. (e) True.

(a) $\lvert H \rvert = \lvert \operatorname{im} f \rvert$, which divides $\lvert G \rvert$ by statement 2 of [[grp.homs.order-of-image]].

(b) Let $K$ be the common kernel. By [[grp.homs.first-isomorphism]], $\operatorname{im} f \cong G/K \cong \operatorname{im} f'$.

(c) *Witness.* On $C_3 = \langle a \rangle$ the identity map and the map $x \mapsto x^{-1}$ are both homomorphisms (the second because $C_3$ is abelian), both have trivial kernel and image $C_3$, and they differ at $a$, since $a^{-1} = a^2 \ne a$. What is true: with $\bar f, \bar f' : G/K \to I$ the two isomorphisms onto the common image $I$, the map $\alpha = \bar f' \circ \bar f^{-1}$ is an automorphism of $I$ and $f' = \alpha \circ f$. So two homomorphisms with the same kernel and image differ by an automorphism of the image.

(d) The first half is true: $A_3 = \langle (1\,2\,3) \rangle$. The conclusion is false. A quotient of $S_3$ of order $3$ would be $S_3/N$ with $N$ normal of order $2$. The subgroups of order $2$ are generated by the three transpositions, and none is normal: for example $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3) \notin \langle (1\,2) \rangle$. So the normal subgroups of $S_3$ have orders $1$, $3$ and $6$ only, and the quotients have orders $6$, $2$ and $1$.

(e) $\lvert G/N \rvert = \lvert G \rvert / \lvert N \rvert$ by Lagrange's theorem, and isomorphic groups have the same order, so $\lvert N \rvert = 1$.

**Techniques.** [[tech.list-the-possible-kernels]] in (d). The other parts apply [[grp.homs.first-isomorphism]] and [[grp.homs.order-of-image]] directly.

**Where else.** Part (d) is the mirror image of [[grp.homs.false-quotient-embeds]]: a quotient need not be a subgroup, and a subgroup need not be a quotient. For finite abelian groups both statements become true ([[grp.abelian.dual-group]]). Part (e) fails for infinite groups, which is Exercise 17. The automorphism in (c) is the reason that counting surjections onto a group $Q$ counts each kernel $\lvert \operatorname{Aut}(Q) \rvert$ times ([[grp.homs.automorphism-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** Label the corners of a square $1, 2, 3, 4$ anticlockwise, and let $D_4$ be its group of eight symmetries, written as permutations of the corners: $r = (1\,2\,3\,4)$ is a quarter turn and $s = (2\,4)$ is the reflection in the diagonal through corners $1$ and $3$. The square has two diagonals, and its four sides fall into two pairs of opposite sides. For $g \in D_4$ put $\delta(g) = -1$ if $g$ exchanges the two diagonals and $\delta(g) = 1$ if it sends each diagonal to itself; put $\mu(g) = -1$ if $g$ exchanges the two pairs of opposite sides and $\mu(g) = 1$ if it sends each pair to itself. Let

$$F : D_4 \to \lbrace 1, -1 \rbrace \times \lbrace 1, -1 \rbrace, \qquad F(g) = (\delta(g), \mu(g)) .$$

(a) Compute $F(r)$, $F(s)$, $F(r^2)$ and $F(rs)$.
(b) Explain why $F$ is a homomorphism, and find its kernel and its image.
(c) Which familiar group is $D_4/Z(D_4)$ isomorphic to?

<details>
<summary>Solution</summary>

**Answer.** (a) $F(r) = (-1, -1)$, $F(s) = (1, -1)$, $F(r^2) = (1, 1)$, $F(rs) = (-1, 1)$. (b) $\ker F = \lbrace e, r^2 \rbrace$ and $F$ is surjective. (c) $V_4$.

(a) The diagonals join corners $1, 3$ and corners $2, 4$. One pair of opposite sides consists of the sides $12$ and $34$, the other of the sides $23$ and $41$.

- $r$ sends the diagonal $13$ to $24$, and the side $12$ to the side $23$: it exchanges the diagonals and exchanges the pairs. $F(r) = (-1, -1)$.
- $s = (2\,4)$ fixes corners $1$ and $3$ and swaps $2$ and $4$, so it sends each diagonal to itself; it sends the side $12$ to the side $14$, so it exchanges the pairs. $F(s) = (1, -1)$.
- $r^2 = (1\,3)(2\,4)$ sends each diagonal to itself and sends the side $12$ to the side $34$, which is in the same pair. $F(r^2) = (1, 1)$.
- $rs = (1\,2)(3\,4)$ (apply $s$ first) sends the diagonal $13$ to $24$ and sends the side $12$ to itself. $F(rs) = (-1, 1)$.

(b) A symmetry of the square permutes the two diagonals, and the symmetry $gh$ exchanges them exactly when one of $g$, $h$ does and the other does not. That is the statement $\delta(gh) = \delta(g)\delta(h)$. The same holds for $\mu$ and the two pairs of sides. A map into a direct product whose two components are homomorphisms is a homomorphism, so $F$ is one. By (a) the four values $(1,1)$, $(-1,-1)$, $(1,-1)$, $(-1,1)$ are all taken, so $F$ is surjective. By [[grp.homs.order-of-image]] the kernel has $8/4 = 2$ elements; it contains $e$ and, by (a), $r^2$. So $\ker F = \lbrace e, r^2 \rbrace$.

(c) The centre of $D_4$ is $\lbrace e, r^2 \rbrace$ ([[grp.zoo.d4]]), which is the kernel of $F$. By [[grp.homs.first-isomorphism]], $D_4/Z(D_4) \cong \lbrace 1, -1 \rbrace \times \lbrace 1, -1 \rbrace$, a group of order $4$ in which every square is the identity: the Klein four-group $V_4$.

**Techniques.** [[tech.map-into-a-product-by-components]], [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** The same quotient appears as the group of inner automorphisms of $D_4$ ([[grp.homs.inner-automorphisms]]). It could not have been cyclic, by [[grp.cosets.quotient-by-centre-cyclic]]. Mapping a group to a product of small groups, one factor for each thing it permutes, and reading the kernel as an intersection, is the method of [[grp.products.subdirect-product]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** A *homomorphic image* of a group $G$ is a group isomorphic to $\operatorname{im} f$ for some homomorphism $f$ out of $G$. List, up to isomorphism, all homomorphic images of

(a) $S_3$; (b) $D_4$; (c) $Q_8$.

The normal subgroups of these groups may be taken from their data sheets ([[grp.zoo.s3]], [[grp.zoo.d4]], [[grp.zoo.q8]]).

<details>
<summary>Solution</summary>

**Answer.** (a) $S_3$, $C_2$, the trivial group. (b) $D_4$, $V_4$, $C_2$, the trivial group. (c) $Q_8$, $V_4$, $C_2$, the trivial group.

By consequence 3 of [[grp.homs.first-isomorphism]], the homomorphic images of $G$ are, up to isomorphism, the quotients $G/N$ for $N$ normal in $G$. So the task is to list the normal subgroups and name each quotient.

(a) The normal subgroups of $S_3$ are $\lbrace e \rbrace$, $A_3$ and $S_3$. The quotients are $S_3$, a group of order $2$, and the trivial group.

(b) With $r$ a rotation of order $4$ and $s$ a reflection, the normal subgroups of $D_4$ are $\lbrace e \rbrace$; the centre $\langle r^2 \rangle$; the three subgroups of order $4$, namely $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$; and $D_4$. The quotient by the centre has order $4$, and every element of $D_4$ has its square in $\lbrace e, r^2 \rbrace$ (rotations square to $e$ or $r^2$, reflections to $e$), so every square in the quotient is the identity and the quotient is $V_4$. The quotients by the subgroups of order $4$ have order $2$.

(c) The normal subgroups of $Q_8$ are $\lbrace 1 \rbrace$; the centre $\lbrace 1, -1 \rbrace$; $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ of order $4$; and $Q_8$. The quotient by the centre is $V_4$, since $i^2 = j^2 = k^2 = -1$ lies in the centre. The quotient by the trivial subgroup is $Q_8$, those by the three subgroups of order $4$ have order $2$, and the quotient by $Q_8$ is trivial.

The groups $D_4$ and $Q_8$ are not isomorphic ($D_4$ has five elements of order $2$ and $Q_8$ has one), yet apart from the groups themselves they have the same homomorphic images.

**Techniques.** [[tech.list-the-possible-kernels]].

**Where else.** For $S_n$ with $n \ge 5$ the list has only three entries, by [[grp.permutations.homomorphic-images-of-sn]]. A nontrivial finite group whose only homomorphic images up to isomorphism are itself and the trivial group is simple ([[grp.homs.simple-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** How many homomorphisms are there

(a) from $S_3$ to $C_6$; (b) from $D_4$ to $C_4$; (c) from $A_4$ to $C_6$?

The normal subgroups of $A_4$ are $\lbrace e \rbrace$, the subgroup $V$ of order $4$ consisting of $e$ and the three products of two disjoint transpositions, and $A_4$ ([[grp.zoo.a4]]).

<details>
<summary>Solution</summary>

**Answer.** (a) $2$. (b) $4$. (c) $3$.

*The method.* Let $N$ be a normal subgroup of $G$. By part 3 of [[grp.homs.quotient-universal-property]], the homomorphisms $f : G \to H$ whose kernel contains $N$ correspond one to one to the homomorphisms $g : G/N \to H$, and by part 2 the kernel of $f$ is exactly $N$ when $g$ is injective. So

$$\text{the number of homomorphisms } G \to H \;=\; \sum_{N \trianglelefteq G} \big(\text{the number of injective homomorphisms } G/N \to H\big),$$

and only those $N$ count for which $G/N$ is isomorphic to a subgroup of $H$. In all three parts $H$ is cyclic, so $G/N$ must be cyclic. A cyclic group $C_m$ has exactly one subgroup of each order $d$ dividing $m$, and it is cyclic ([[grp.foundations.subgroups-of-cyclic]]). An injective homomorphism from $C_d$ to $C_m$ sends a generator to one of the generators of that subgroup, and each choice gives one ([[grp.homs.homs-from-cyclic]]).

(a) Normal subgroups of $S_3$: $\lbrace e \rbrace$, $A_3$, $S_3$, with quotients $S_3$ (not cyclic: none), $C_2$ (one injective homomorphism into $C_6$, onto the subgroup of order $2$), and the trivial group (one). Total $2$.

(b) Normal subgroups of $D_4$ (Exercise 6): the quotient by $\lbrace e \rbrace$ is $D_4$ and by the centre is $V_4$, neither cyclic; each of the three subgroups of order $4$ has quotient $C_2$, which has one injective homomorphism into $C_4$; and $D_4$ itself gives the trivial homomorphism. Total $3 + 1 = 4$.

(c) Normal subgroups of $A_4$: $\lbrace e \rbrace$ (quotient $A_4$, not cyclic), $V$ (quotient of order $3$, so $C_3$; the subgroup of order $3$ of $C_6$ has two generators, so two injective homomorphisms), and $A_4$ (one). Total $3$.

**Techniques.** [[tech.list-the-possible-kernels]], [[tech.factor-through-the-quotient]].

**Where else.** Every homomorphism to an abelian group factors through the quotient by the derived subgroup, which organises the same count ([[grp.solvable.derived-subgroup]]): in (b) all four homomorphisms factor through $D_4/\langle r^2 \rangle \cong V_4$. That such counts carry a great deal of information about a finite group is [[grp.products.hom-counts-determine-group]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $f : G \to H$ be a homomorphism, let $N \trianglelefteq G$ and $M \trianglelefteq H$, and suppose that $f(N) \subseteq M$. The lines below, put in the right order, prove that there is exactly one map $g : G/N \to H/M$ with $g(aN) = f(a)M$ for all $a \in G$, and that it is a homomorphism. Two of the lines do not belong to the proof. Give the order of the lines that do.

- **A.** So $N \subseteq \ker F$.
- **B.** Since $F(a) = f(a)M$, this $g$ satisfies $g(aN) = f(a)M$ for all $a \in G$; and any map with that property satisfies $g(aN) = F(a)$, so it is this one.
- **C.** Let $q : H \to H/M$ be the projection and put $F = q \circ f$. It is a homomorphism from $G$ to $H/M$, being a composite of two homomorphisms.
- **D.** If $aN = bN$ then $f(a) = f(b)$.
- **E.** For $n \in N$ we have $F(n) = f(n)M = M$, the identity of $H/M$, because $f(n) \in f(N) \subseteq M$.
- **F.** Since $f$ is surjective, $f(N)$ is a normal subgroup of $H$.
- **G.** Hence there is exactly one map $g : G/N \to H/M$ with $g(aN) = F(a)$ for all $a \in G$, and it is a homomorphism.

<details>
<summary>Solution</summary>

**Answer.** C, E, A, G, B. Lines D and F do not belong.

C defines the homomorphism $F$ on $G$ to which the universal property will be applied. E computes $F$ on $N$, which needs $F$; A states what E has shown; G applies parts 1 and 2 of [[grp.homs.quotient-universal-property]] to $F$, which needs A; and B translates the conclusion back from $F$ to $f$.

Line D is false in general: if $aN = bN$ then $f(a)$ and $f(b)$ differ by an element of $f(N)$, so they lie in one coset of $M$, but they need not be equal. For instance, with $G = H = \mathbb{Z}$, $f$ the identity and $N = M = 2\mathbb{Z}$, the integers $0$ and $2$ lie in one coset and $f(0) \ne f(2)$. Line F assumes that $f$ is surjective, which is not given, and its conclusion is not used.

**Techniques.** [[tech.factor-through-the-quotient]].

**Where else.** The statement is the group case of [[grp.order.map-between-quotients]]. With $H = G$, $f$ the identity and $N \subseteq M$ it gives the map $aN \mapsto aM$ behind [[grp.homs.third-isomorphism]]. With $H = G$, $M = N$ and $f$ an automorphism carrying $N$ into itself it gives the automorphism induced on a quotient by a characteristic subgroup ([[grp.homs.characteristic-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims to prove a statement. Exactly one of its numbered steps is wrong. Which one, and why?

> **Claim.** Let $N$ and $M$ be normal subgroups of a group $G$. If $N \cong M$ then $G/N \cong G/M$.
>
> 1. Let $\theta : N \to M$ be an isomorphism.
> 2. Let $F : G \to G/M$ be the projection, $F(a) = aM$. It is a surjective homomorphism.
> 3. For $a \in G$, the coset $F(a) = aM$ is the identity of $G/M$ exactly when $a \in M$.
> 4. The isomorphism $\theta$ matches the elements of $N$ with the elements of $M$, so the condition $a \in M$ in step 3 may be replaced by $a \in N$. Hence $\ker F = N$.
> 5. By the first isomorphism theorem applied to $F$, $G/\ker F \cong \operatorname{im} F$, that is, $G/N \cong G/M$.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

Steps 1, 2 and 3 are correct, and step 5 is a correct deduction from the lines before it. Step 4 is wrong: $\theta$ is a bijection between two sets, and it says nothing about which elements of $G$ lie in $M$. An element $a$ lies in $M$ or does not, whatever $\theta$ is; by step 3, $\ker F = M$, and the first isomorphism theorem applied to $F$ gives only $G/M \cong G/M$.

The claim is false, so no repair is possible: in $G = C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$ the subgroups $N = \langle (a^2, e) \rangle$ and $M = \langle (e, b) \rangle$ are isomorphic, and $G/N \cong V_4$ while $G/M \cong C_4$ ([[grp.homs.false-iso-subgroups-iso-quotients]]). To reach the conclusion one needs a homomorphism defined on all of $G$ with kernel $N$ and image $G/M$, and $\theta$ is defined only on $N$.

**Techniques.** None from the registry. The flaw is found by asking of each step what it uses, and noticing that step 4 uses a map on $N$ to draw a conclusion about elements of $G$.

**Where else.** Exercise 11 gives the hypothesis under which the conclusion is true. The same confusion between "isomorphic subgroups" and "subgroups in the same position" is behind [[grp.cosets.false-same-order-subgroups-conjugate]] and [[grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.10 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 10.** Supply the missing step, with its reason, in this proof.

> **Claim.** Let $f : G \to H$ be a surjective homomorphism onto a finite group $H$, and let $N$ be a normal subgroup of $G$ with $N \subseteq \ker f$ and $[G : N] = \lvert H \rvert$. Then $N = \ker f$.
>
> *Proof.* Since $N \subseteq \ker f$, there is a homomorphism $g : G/N \to H$ with $g(aN) = f(a)$ for all $a$, and $\operatorname{im} g = \operatorname{im} f = H$.
>
> $\underline{\qquad\qquad\qquad\qquad}$
>
> An injective induced map means $N = \ker f$. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** The missing step: *the set $G/N$ has $[G : N] = \lvert H \rvert$ elements, so $g$ is a surjective map between two finite sets of the same size, and such a map is injective.*

The reason: if a surjection between finite sets of equal size sent two elements to the same place, its image would have fewer elements than its target. The last line of the proof is the final sentence of part 2 of [[grp.homs.quotient-universal-property]].

**Techniques.** [[tech.compare-sizes-to-force-equality]], after [[tech.factor-through-the-quotient]].

**Where else.** This is how a group given by generators and relations is identified: the relations give a normal subgroup inside the kernel of a surjection onto a known group, a normal form bounds the index, and the count closes the gap ([[grp.free.von-dyck]], [[grp.free.presentation]]). The fact about finite sets is [[grp.order.finite-injective-iff-surjective]]. For infinite groups the claim fails: with $G = H = \mathbb{T}$, $f(z) = z^2$ and $N = \lbrace 1 \rbrace$, the index of $N$ and the order of $H$ are the same infinite cardinal and $N \ne \ker f = \lbrace 1, -1 \rbrace$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.11 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 11.** Let $N$ and $M$ be normal subgroups of a group $G$.

(a) Suppose there is an automorphism $\alpha$ of $G$ (an isomorphism from $G$ to itself) with $\alpha(N) = M$. Prove that $G/N \cong G/M$.
(b) Let $G = C_4 \times C_2$ with $C_4 = \langle a \rangle$ and $C_2 = \langle b \rangle$. Show that no automorphism of $G$ sends $(a^2, e)$ to $(e, b)$, in two ways: from (a), and directly.

<details>
<summary>Solution</summary>

(a) Let $\pi_M : G \to G/M$ be the projection and put $F = \pi_M \circ \alpha : G \to G/M$, so $F(x) = \alpha(x)M$. It is a homomorphism, as a composite of two. It is surjective, because $\alpha$ and $\pi_M$ both are. Its kernel is

$$\ker F = \lbrace x \in G : \alpha(x) \in M \rbrace = \alpha^{-1}(M) = N,$$

where the last equality holds because $\alpha$ is a bijection with $\alpha(N) = M$: if $\alpha(x) \in M = \alpha(N)$ then $\alpha(x) = \alpha(n)$ for some $n \in N$, and $x = n$ by injectivity; conversely $\alpha(n) \in M$ for $n \in N$. By [[grp.homs.first-isomorphism]], $xN \mapsto \alpha(x)M$ is an isomorphism $G/N \to G/M$. $\blacksquare$

(b) *From (a).* Suppose an automorphism $\alpha$ had $\alpha(a^2, e) = (e, b)$. Then $\alpha$ would carry $N = \langle (a^2, e) \rangle = \lbrace (e,e), (a^2, e) \rbrace$ onto $M = \langle (e, b) \rangle = \lbrace (e, e), (e, b) \rbrace$, and (a) would give $G/N \cong G/M$. But $G/N \cong V_4$ and $G/M \cong C_4$ ([[grp.homs.false-iso-subgroups-iso-quotients]]), which are not isomorphic.

*Directly.* $(a^2, e) = (a, e)^2$ is a square in $G$. An automorphism sends squares to squares: $\alpha(x^2) = \alpha(x)^2$. But $(e, b)$ is not a square: $(a^i, b^j)^2 = (a^{2i}, e)$ has second coordinate $e$. So no automorphism sends $(a^2, e)$ to $(e, b)$.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]] in (a); [[tech.distinguish-by-an-invariant]] in (b), where the invariant is the isomorphism type of the quotient in the first argument and being a square in the second.

**Where else.** A subgroup that every automorphism carries to itself is a characteristic subgroup ([[grp.homs.characteristic-subgroup]]); the direct argument in (b), that an automorphism sends squares to squares, shows that the subgroup of squares of $C_4 \times C_2$, which is $\lbrace (e, e), (a^2, e) \rbrace$, is one. Part (a) is used with inner automorphisms of a larger group in [[grp.products.semidirect-isomorphism-criterion]]. In $V_4$ the automorphisms permute the three subgroups of order $2$ in all possible ways, in agreement with all three quotients being isomorphic.

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group and $N$ a normal subgroup of $G$.

(a) Let $K$ be a subgroup of $G$ whose order is coprime to the index $[G : N]$. Prove that $K \subseteq N$.
(b) Suppose that $\lvert N \rvert$ and $[G : N]$ are coprime. Prove that $N$ is the only subgroup of $G$ of order $\lvert N \rvert$.

<details>
<summary>Solution</summary>

(a) Let $\pi : G \to G/N$ be the projection and let $\pi_K : K \to G/N$ be its restriction to $K$, which is a homomorphism. By [[grp.homs.order-of-image]] applied to $\pi_K$, the order of its image divides $\lvert K \rvert$ and divides $\lvert G/N \rvert = [G : N]$. These are coprime, so the image has one element: $\pi(k) = N$ for every $k \in K$. That says $k \in \ker \pi = N$ for every $k \in K$. $\blacksquare$

(b) Let $K$ be a subgroup of order $\lvert N \rvert$. Its order is coprime to $[G : N]$, so $K \subseteq N$ by (a). Two finite sets of the same size, one inside the other, are equal. So $K = N$. $\blacksquare$

**Techniques.** [[tech.squeeze-by-coprime-divisibility]] in (a), [[tech.compare-sizes-to-force-equality]] in (b).

**Where else.** A normal subgroup whose order is coprime to its index is a normal Hall subgroup; that it has a complement is [[grp.solvable.schur-zassenhaus]]. Part (a) can also be proved through the second isomorphism theorem ([[grp.homs.second-isomorphism]]): $K/(K \cap N) \cong KN/N$ has order dividing both numbers. A subgroup that is the only one of its order is normal, indeed characteristic ([[grp.cosets.unique-subgroup-of-its-order-normal]]); (b) is a converse of sorts.

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $M$ and $N$ be normal subgroups of a group $G$.

(a) Prove that $G/(M \cap N)$ is isomorphic to a subgroup of $(G/M) \times (G/N)$.
(b) Prove that if $MN = G$ then $G/(M \cap N) \cong (G/M) \times (G/N)$.
(c) Deduce that $\mathbb{Z}/mn\mathbb{Z} \cong \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ whenever $m$ and $n$ are coprime positive integers.

<details>
<summary>Solution</summary>

(a) Define $\Delta : G \to (G/M) \times (G/N)$ by $\Delta(a) = (aM, aN)$. It is a homomorphism, because each component is a projection and the product of pairs is componentwise. $\Delta(a)$ is the identity $(M, N)$ exactly when $a \in M$ and $a \in N$, so $\ker \Delta = M \cap N$. In particular $M \cap N$ is normal. By [[grp.homs.first-isomorphism]], $G/(M \cap N) \cong \operatorname{im} \Delta$, a subgroup of $(G/M) \times (G/N)$.

(b) It remains to show that $\Delta$ is surjective when $MN = G$. Let $(aM, bN)$ be any element of the target. Since $a^{-1}b \in G = MN$, write $a^{-1} b = mn$ with $m \in M$ and $n \in N$, and put $x = am$. Then $xM = amM = aM$. Also $x = am = b n^{-1}$, so $xN = b n^{-1} N = bN$. Hence $\Delta(x) = (aM, bN)$. So $\operatorname{im} \Delta$ is the whole product, and (a) gives the isomorphism.

(c) Take $G = \mathbb{Z}$, $M = m\mathbb{Z}$, $N = n\mathbb{Z}$. An integer lies in $M \cap N$ exactly when both $m$ and $n$ divide it, which for coprime $m, n$ means that $mn$ divides it; so $M \cap N = mn\mathbb{Z}$. Since $m$ and $n$ are coprime there are integers $u, v$ with $um + vn = 1$, so every integer $x = xum + xvn$ lies in $M + N$: that is the hypothesis $MN = G$ in additive notation. By (b), $\mathbb{Z}/mn\mathbb{Z} \cong \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$, by $x + mn\mathbb{Z} \mapsto (x + m\mathbb{Z}, x + n\mathbb{Z})$. $\blacksquare$

**Techniques.** [[tech.map-into-a-product-by-components]], [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** Part (c) is [[grp.products.crt]]; Exercise 2(b) shows the image when the moduli are not coprime. Part (a) for subgroups of finite index, with cosets in place of quotient groups, gives the bound $[G : M \cap N] \le [G:M][G:N]$ of [[grp.cosets.index-of-intersection]]. A subgroup of a product that projects onto both factors, as $\operatorname{im}\Delta$ does, is a subdirect product ([[grp.products.subdirect-product]]). For finite $G$ the converse of (b) holds too, by counting.

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $n \ge 2$.

(a) Let $f : S_n \to A$ be a homomorphism to an abelian group $A$. Prove that the image of $f$ has at most two elements.
(b) Let $N$ be a normal subgroup of $S_n$ such that $S_n/N$ is abelian. Prove that $N = A_n$ or $N = S_n$.

<details>
<summary>Solution</summary>

(a) Any two transpositions $\tau, \tau'$ are conjugate in $S_n$: $\tau' = \sigma \tau \sigma^{-1}$ for some $\sigma$ ([[grp.permutations.conjugacy-is-cycle-type]]). Then

$$f(\tau') = f(\sigma) f(\tau) f(\sigma)^{-1} = f(\tau),$$

because $A$ is abelian. So all transpositions have one common image $c \in A$, and $c^2 = f(\tau^2) = f(e) = e$. Every permutation is a product of transpositions ([[grp.permutations.generators-of-sn]]), say $\rho = \tau_1 \tau_2 \cdots \tau_k$, and then $f(\rho) = c^k$, which is $e$ or $c$. So $\operatorname{im} f \subseteq \lbrace e, c \rbrace$.

(b) Apply (a) to the projection $\pi : S_n \to S_n/N$, with $c$ the common image of the transpositions. If $c$ is the identity of $S_n/N$ then $\pi$ sends every permutation to the identity, and $N = \ker \pi = S_n$. Otherwise $c \ne e$ and $c^2 = e$, so for $\rho = \tau_1 \cdots \tau_k$ we have $\pi(\rho) = c^k = e$ exactly when $k$ is even. A permutation is a product of an even number of transpositions exactly when it is even, the parity of $k$ being the same for every way of writing $\rho$ ([[grp.permutations.sign]]). So $N = \ker \pi$ is the set of even permutations, $A_n$. $\blacksquare$

**Techniques.** [[tech.pin-down-a-map-by-generator-images]].

**Where else.** Part (b) says that $A_n$ is the smallest normal subgroup of $S_n$ with abelian quotient, that is, the derived subgroup of $S_n$ ([[grp.permutations.commutators-in-sn]], [[grp.solvable.derived-subgroup]]). Part (a) with $A = \lbrace 1, -1 \rbrace$ shows that the sign is the only non-trivial homomorphism from $S_n$ to a group of order $2$ ([[grp.permutations.sign-is-unique]]), and so that $A_n$ is the only subgroup of index $2$ ([[grp.permutations.unique-subgroup-of-index-two]]). An argument of the same kind, with transvections in place of transpositions, shows that every homomorphism from $GL_n(F)$ to an abelian group factors through the determinant, with one small exception, $GL_2(\mathbb{F}_2) \cong S_3$: the derived subgroup of $GL_n(F)$ is $SL_n(F)$ except in that case ([[grp.linear.sl-perfect]], [[grp.linear.false-derived-subgroup-of-gl2-f2]]). This is not the statement that $SL_n(F)$ is its own derived subgroup, which has two exceptions, $SL_2(\mathbb{F}_2)$ and $SL_2(\mathbb{F}_3)$; in $GL_2(\mathbb{F}_3)$ every homomorphism to an abelian group still factors through the determinant.

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $f : G \to G$ be a homomorphism with $f(f(x)) = f(x)$ for every $x \in G$. Write $K = \ker f$ and $I = \operatorname{im} f$.

(a) Prove that every element of $G$ can be written as $ki$ with $k \in K$ and $i \in I$, in exactly one way.
(b) Prove that $i \mapsto iK$ is an isomorphism from $I$ to $G/K$.
(c) Give an example in which $G$ is not isomorphic to $K \times I$.

<details>
<summary>Solution</summary>

First, $f$ fixes every element of $I$: if $i = f(y)$ then $f(i) = f(f(y)) = f(y) = i$.

(a) *Existence.* Let $x \in G$ and put $i = f(x) \in I$ and $k = x\, f(x)^{-1}$. Then $f(k) = f(x)\, f(f(x))^{-1} = f(x) f(x)^{-1} = e$, so $k \in K$, and $ki = x$.

*Uniqueness.* Suppose $ki = k'i'$ with $k, k' \in K$ and $i, i' \in I$. Apply $f$: since $f(k) = f(k') = e$ and $f$ fixes $i$ and $i'$, we get $i = i'$. Cancelling, $k = k'$.

(b) By [[grp.homs.first-isomorphism]], $\bar f : G/K \to I$, $\bar f(xK) = f(x)$, is an isomorphism. For $i \in I$ we have $\bar f(iK) = f(i) = i$. So the map $i \mapsto iK$ is the inverse of $\bar f$, and the inverse of an isomorphism is an isomorphism.

(c) Let $G = S_3$, and let $f(\sigma) = (1\,2)$ if $\sigma$ is odd and $f(\sigma) = e$ if $\sigma$ is even. This is the sign homomorphism followed by the isomorphism from $\lbrace 1, -1 \rbrace$ to $\lbrace e, (1\,2) \rbrace$, so it is a homomorphism; and $f(f(\sigma)) = f(\sigma)$ because $(1\,2)$ is odd and $e$ is even. Here $K = A_3$ and $I = \lbrace e, (1\,2) \rbrace$. The group $K \times I \cong C_3 \times C_2$ is abelian and $S_3$ is not.

**Techniques.** [[tech.recognise-a-product-from-inside]]: (a) says that $KI = G$ and, taking $x = e$ in the uniqueness, that $K \cap I = \lbrace e \rbrace$, with $K$ normal.

**Where else.** A homomorphism with $f \circ f = f$ is a retraction of $G$ onto $I$, and (a), (b) say that $G$ is the semidirect product of $K$ by $I$ ([[grp.products.semidirect-by-retraction]], [[grp.products.internal-semidirect-product]]). The product is direct exactly when $I$ is normal as well ([[grp.products.retraction-gives-direct-factor]]), which fails in (c). In this situation the quotient $G/K$ is realised by a subgroup of $G$, which [[grp.homs.false-quotient-embeds]] shows is not always possible. For a linear map $P$ with $P^2 = P$ the same computation splits a vector space as the direct sum of the kernel and the image of $P$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $\mathbb{Q}$ be the group of rational numbers under addition.

(a) Prove that every homomorphism from $\mathbb{Q}$ to a finite group is trivial.
(b) Prove that $\mathbb{Q}$ has no proper subgroup of finite index.
(c) Prove that every homomorphism from a finite group to $\mathbb{Z}$ is trivial.

<details>
<summary>Solution</summary>

(a) Let $f : \mathbb{Q} \to H$ be a homomorphism, with $H$ finite of order $n$ and written multiplicatively. Let $x \in \mathbb{Q}$. Then $x/n \in \mathbb{Q}$ and $x$ is the sum of $n$ copies of $x/n$, so $f(x) = f(x/n)^n$. The $n$-th power of every element of a group of order $n$ is the identity, because the order of an element divides the order of the group ([[grp.cosets.order-of-element-divides]]). So $f(x) = e$.

(b) Let $N$ be a subgroup of $\mathbb{Q}$ of finite index. Since $\mathbb{Q}$ is abelian, $N$ is normal, and $\mathbb{Q}/N$ is a finite group. The projection $\pi : \mathbb{Q} \to \mathbb{Q}/N$ is a homomorphism to a finite group, so it is trivial by (a): $\pi(x) = N$ for all $x$. Hence $N = \ker \pi = \mathbb{Q}$.

(c) Let $f : G \to \mathbb{Z}$ be a homomorphism with $G$ finite, and let $a \in G$ have order $m \ge 1$. Then $m \cdot f(a) = f(a^m) = f(e) = 0$ in $\mathbb{Z}$, and $m \ne 0$, so $f(a) = 0$. $\blacksquare$

**Techniques.** [[tech.work-in-a-quotient]] in (b): the question whether $x$ lies in $N$ becomes the question whether the coset of $x$ is the identity of a finite group, where (a) applies.

**Where else.** The property of $\mathbb{Q}$ used in (a), that every element can be divided by every positive integer, defines a divisible group ([[grp.abelian.divisible-group]]); the same proofs work for $\mathbb{Q}/\mathbb{Z}$, $\mathbb{R}$ and $\mathbb{T}$ ([[grp.zoo.q-and-q-mod-z]]). Part (b) is a step in showing that $\mathbb{Q}$ has no maximal subgroup ([[grp.foundations.q-no-maximal-subgroup]]). The general fact behind (a) is [[grp.cosets.power-lands-in-finite-index]]. Part (c) holds with any group that has no element of finite order other than the identity in place of $\mathbb{Z}$ ([[grp.foundations.torsion]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.17 form=example-hunt marking=judged level=2 check=attacked -->
**Exercise 17.** Find a group $G$ and a normal subgroup $N \ne \lbrace e \rbrace$ of $G$ such that $G/N \cong G$, or show that there is none.

<details>
<summary>Solution</summary>

**Answer.** Such groups exist, and many answers are correct. The groups are infinite, so marking needs a reader. An answer is correct if and only if it gives a group $G$, a normal subgroup $N \ne \lbrace e \rbrace$, and a correct proof that $G/N \cong G$. The usual proof gives a surjective homomorphism $G \to G$ with kernel $N$, or an explicit isomorphism $G/N \to G$, with its properties checked. A proof may instead rest on a named theorem quoted without proof, as in the answer $G = \mathbb{C}^{\times}$, $N = \mathbb{R}_{>0}$, where $\mathbb{C}^{\times}/\mathbb{R}_{>0} \cong \mathbb{T}$ by the table of examples and $\mathbb{T} \cong \mathbb{C}^{\times}$ by the fact quoted at the end of this solution; it is correct when the theorem is named and its hypotheses are checked. No finite group can be correct, and neither can $\mathbb{Z}$ (see below). The model answer: $G = \mathbb{T}$, the complex numbers of modulus $1$, and $N = \lbrace 1, -1 \rbrace$.

Let $q : \mathbb{T} \to \mathbb{T}$ be $q(z) = z^2$. It maps into $\mathbb{T}$ because $\lvert z^2 \rvert = \lvert z \rvert^2 = 1$, and it is a homomorphism because $\mathbb{T}$ is abelian: $(zw)^2 = z^2 w^2$. It is surjective: an element of $\mathbb{T}$ is $\cos x + i \sin x$ for some real $x$, and it is the square of $\cos \tfrac{x}{2} + i \sin \tfrac{x}{2}$, which has modulus $1$. Its kernel is the set of $z$ with $z^2 = 1$, which is $\lbrace 1, -1 \rbrace$. By [[grp.homs.first-isomorphism]], $\mathbb{T}/\lbrace 1, -1 \rbrace \cong \mathbb{T}$.

No finite group will do: for finite $G$, $\lvert G/N \rvert = \lvert G \rvert / \lvert N \rvert < \lvert G \rvert$ when $N \ne \lbrace e \rbrace$ (Exercise 4(e)). Nor will $\mathbb{Z}$: its quotients by non-trivial subgroups are finite.

Other examples: $\mathbb{C}^{\times}$ with the same map and kernel; $\mathbb{Q}/\mathbb{Z}$ with $x + \mathbb{Z} \mapsto 2x + \mathbb{Z}$, whose kernel is the two classes of $0$ and $\tfrac12$; the group of all sequences of integers under addition, with the map that deletes the first term, whose kernel is the set of sequences that are zero after the first term.

A further fact, quoted here and not proved: $\mathbb{T}$ and $\mathbb{C}^{\times}$ are isomorphic as abstract groups, although $\mathbb{T}$ is a proper subgroup of $\mathbb{C}^{\times}$. Both are divisible abelian groups; in each, the elements of finite order are the roots of unity, a copy of $\mathbb{Q}/\mathbb{Z}$; and in each, the quotient by the elements of finite order is a vector space over $\mathbb{Q}$ of dimension equal to the cardinality of $\mathbb{R}$. The structure theorem for divisible abelian groups ([[grp.abelian.divisible-group]]) says that these data determine the group up to isomorphism, and its proof chooses a basis of a vector space over $\mathbb{Q}$, so no formula for the isomorphism is offered. So Case 2 of the opening pair is in fact no witness for [[grp.homs.false-quotient-is-codomain]].

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]], [[tech.test-against-infinite-groups]].

**Where else.** A surjective homomorphism from a group to itself that is not injective is the mirror image of an injective one that is not surjective, such as $x \mapsto 2x$ on $\mathbb{Z}$; for finite groups neither exists ([[grp.order.finite-injective-iff-surjective]]). The companion statement for subgroups is [[grp.foundations.false-not-isomorphic-to-proper-subgroup]]. The groups $\mathbb{T}$ and $\mathbb{Q}/\mathbb{Z}$ are described in [[grp.zoo.circle]] and [[grp.zoo.q-and-q-mod-z]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.first-isomorphism.18 form=explore marking=judged level=4 check=attacked -->
**Exercise 18.** Let $G = \mathbb{Z} \times \mathbb{Z}$ under addition. For a pair of integers $(a, b) \ne (0, 0)$ let $N_{a,b} = \langle (a, b) \rangle = \lbrace (ka, kb) : k \in \mathbb{Z} \rbrace$.

(a) Identify $G/N_{a,b}$ with a familiar group for $(a, b) = (2, 3)$, for $(a, b) = (0, 3)$ and for $(a, b) = (2, 2)$.
(b) State a conjecture describing $G/N_{a,b}$ for every $(a, b) \ne (0, 0)$, test it on a case not in (a), and prove it.
(c) Which elements of $G/N_{a,b}$ have finite order?

<details>
<summary>Solution</summary>

(a) *$(2, 3)$.* Two pairs differ by a multiple of $(2, 3)$ only if they give the same value of $3x - 2y$, which suggests $f(x, y) = 3x - 2y$, a homomorphism $G \to \mathbb{Z}$. It is surjective, since $f(1, 1) = 1$. If $3x = 2y$ then $2$ divides $x$, say $x = 2k$, and then $y = 3k$; so $\ker f = N_{2,3}$. Hence $G/N_{2,3} \cong \mathbb{Z}$.

*$(0, 3)$.* The homomorphism $(x, y) \mapsto (x,\ y + 3\mathbb{Z})$ from $G$ to $\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is surjective with kernel $\lbrace (0, 3k) \rbrace = N_{0,3}$. Hence $G/N_{0,3} \cong \mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. (This is also a case of [[grp.homs.quotient-of-product]].)

*$(2, 2)$.* Let $f(x, y) = (x - y,\ x + 2\mathbb{Z})$, a homomorphism $G \to \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. Its kernel is the set of $(x, x)$ with $x$ even, which is $N_{2,2}$. It is surjective: $(m, \bar c)$ with $c \in \lbrace 0, 1 \rbrace$ is $f(c, c - m)$. Hence $G/N_{2,2} \cong \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

(b) *Conjecture.* The three answers are $\mathbb{Z} \times \mathbb{Z}/d\mathbb{Z}$ with $d = 1, 3, 2$, and in each case $d$ is the greatest common divisor of $a$ and $b$. So: $G/N_{a,b} \cong \mathbb{Z} \times \mathbb{Z}/d\mathbb{Z}$ where $d = \gcd(a, b)$; when $d = 1$ this is $\mathbb{Z}$.

*Test.* $(a, b) = (4, 6)$, $d = 2$. The proof below gives the map $f(x, y) = (3x - 2y,\ (-x + y) + 2\mathbb{Z})$. Indeed $f(4, 6) = (0, \bar 2) = (0, \bar 0)$; and if $3x = 2y$ then $(x, y) = (2k, 3k)$, and $-x + y = k$ is even exactly when $(x, y)$ is a multiple of $(4, 6)$.

*Proof.* Write $a = d a'$ and $b = d b'$. Then $a'$ and $b'$ are coprime, so there are integers $u, v$ with $u a' + v b' = 1$. Define

$$f : G \to \mathbb{Z} \times \mathbb{Z}/d\mathbb{Z}, \qquad f(x, y) = \big(b' x - a' y,\ (ux + vy) + d\mathbb{Z}\big) .$$

Both components are homomorphisms, so $f$ is one.

*Kernel.* Suppose $b'x - a'y = 0$ and put $t = ux + vy$. Then

$$x = (ua' + vb')x = u a' x + v (b' x) = u a' x + v a' y = a' t, \qquad y = (ua' + vb')y = u (a' y) + v b' y = u b' x + v b' y = b' t .$$

So $(x, y) = t(a', b')$. The second component of $f(x, y)$ is $t + d\mathbb{Z}$, which is zero exactly when $t = ds$ for an integer $s$, and then $(x, y) = s(a, b) \in N_{a,b}$. Conversely $f(a, b) = \big(b'a - a'b,\ (ua + vb) + d\mathbb{Z}\big) = \big(d(b'a' - a'b'),\ d(ua' + vb') + d\mathbb{Z}\big) = (0, d\mathbb{Z})$, the identity, so $N_{a,b} \subseteq \ker f$. Hence $\ker f = N_{a,b}$.

*Surjective.* Given $(m, c + d\mathbb{Z})$, put $x = vm + a'c$ and $y = -um + b'c$. Then $b'x - a'y = (b'v + a'u)m + (a'b' - a'b')c = m$ and $ux + vy = (uv - uv)m + (ua' + vb')c = c$.

By [[grp.homs.first-isomorphism]], $G/N_{a,b} \cong \mathbb{Z} \times \mathbb{Z}/d\mathbb{Z}$. $\blacksquare$

(c) Under the isomorphism, the elements of finite order of $\mathbb{Z} \times \mathbb{Z}/d\mathbb{Z}$ are the pairs with first entry $0$, and there are $d$ of them. The first entry of $f(x, y)$ is $0$ exactly when $(x, y) = t(a', b')$, by the computation of the kernel. So the elements of finite order in $G/N_{a,b}$ are the $d$ cosets of $(0,0), (a', b'), 2(a', b'), \dots, (d-1)(a', b')$; they form a cyclic subgroup of order $d$. Geometrically: the cosets of the points of $\mathbb{Z} \times \mathbb{Z}$ on the line through the origin and $(a, b)$.

*What else a reader might find.* The map $(x, y) \mapsto (b'x - a'y,\ ux + vy)$ is an automorphism of $\mathbb{Z} \times \mathbb{Z}$, given by an integer matrix of determinant $b'v + a'u = 1$, and it carries $(a, b)$ to $(0, d)$. So the conjecture is the case $(0, d)$, which is a case of [[grp.homs.quotient-of-product]], moved by an automorphism as in Exercise 11. Dividing by two pairs instead of one, $\langle (a, b), (c, e) \rangle$ with $ae - bc \ne 0$, gives a finite group of order $\lvert ae - bc \rvert$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.identify-a-quotient-by-a-surjection]], [[tech.map-into-a-product-by-components]].

**Where else.** Changing the basis of $\mathbb{Z}^n$ until the subgroup divided out is spanned by multiples of basis vectors is [[grp.abelian.smith-normal-form]], and the description of the quotient that results is [[grp.abelian.finitely-generated-structure]]. The subgroup in (c) is the torsion subgroup of the quotient ([[grp.abelian.torsion-subgroup]]).

</details>

## Techniques in this lesson

**[[tech.identify-a-quotient-by-a-surjection]]: to prove $G/N \cong Q$, build a surjective homomorphism $G \to Q$ with kernel $N$.** Nothing is defined on cosets. Used here in the first proof of [[grp.homs.quotient-of-product]], in the example [[grp.homs.eg-cyclic-groups-as-quotients-of-z]], in every row of the table of examples (with the target replaced by the image in the four rows where the stated target is larger), in the two examples on the circle and on the method, and in Exercises 1, 2(a), 2(c), 5, 11, 13, 17 and 18. Where else: the second isomorphism theorem ([[grp.homs.second-isomorphism]]), where the surjection is the projection restricted to a subgroup; $G/Z(G) \cong \operatorname{Inn}(G)$ ([[grp.homs.inner-automorphisms]]); the embedding of $N_G(H)/C_G(H)$ in $\operatorname{Aut}(H)$ ([[grp.homs.n-over-c]]).

**[[tech.factor-through-the-quotient]]: to define a homomorphism out of $G/N$, define one out of $G$ and check that $N$ lies in its kernel.** Used here in Proof B of the first isomorphism theorem, in the fourth proof of [[grp.homs.homs-from-cyclic]], in the example on $\mathbb{Z}/12\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}$, and in Exercises 3, 7, 8 and 10. Where else: the map $aN \mapsto aM$ of the third isomorphism theorem ([[grp.homs.third-isomorphism]]); every homomorphism to an abelian group factors through the abelianisation ([[grp.solvable.derived-subgroup]]); homomorphisms out of a group given by a presentation ([[grp.free.von-dyck]]).

**[[tech.check-well-definedness]]: take two names for one coset and show that the outputs agree.** Used here in Proof A and in the second proof of [[grp.homs.quotient-of-product]]; its failure is the false statement [[grp.homs.false-any-rule-on-cosets]]; and Exercise 3 replaces it by a test on one generator. Where else: the product of cosets in [[grp.cosets.quotient-group]]; [[grp.order.well-defined-map]] and [[grp.order.well-defined-operation]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $aK = bK$ as $a^{-1}b \in K$.** Used here in the chain $(\ast)$ of Proof A and in the second proof of [[grp.homs.quotient-of-product]]. Where else: [[grp.cosets.coset-equality]]; the proof of [[grp.actions.orbit-stabiliser]].

**[[tech.fibres-are-cosets]]: the elements with a given image form a coset of the kernel.** Used here in Step 3 of Proof C and in the second proof of [[grp.homs.order-of-image]]. Where else: the lemma behind [[grp.actions.orbit-stabiliser]]; the fibres of the multiplication map $H \times K \to HK$ in [[grp.cosets.product-fibres]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a structure across a bijection instead of building it again.** Used here in Step 2 of Proof C, where the fibres receive their group structure from the image. Where else: [[grp.foundations.transport-of-structure]]; [[grp.permutations.sym-depends-only-on-cardinality]].

**[[tech.map-into-a-product-by-components]]: a homomorphism into a product is a pair of homomorphisms, and its kernel is the intersection of their kernels.** Used here in the first proof of [[grp.homs.quotient-of-product]] and in Exercises 2(b), 5, 13 and 18. Where else: [[grp.products.product-universal-property]]; [[grp.products.crt]]; [[grp.cosets.poincare]].

**[[tech.show-normal-as-a-kernel]]: a subgroup is normal if it is the kernel of a homomorphism.** Used here for $N_1 \times N_2$ in the first proof of [[grp.homs.quotient-of-product]] and for $SL_n(\mathbb{R})$ in Exercise 1. Where else: [[grp.homs.kernel-normal]]; [[grp.permutations.alternating-group]]; the core of a subgroup as the kernel of the action on its cosets ([[grp.actions.coset-action]]).

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** Used here in statement 4 of [[grp.homs.order-of-image]] and in Exercise 12. Where else: an element whose order is coprime to $[G:N]$ lies in $N$ ([[grp.permutations.orders-in-a-quotient]]); a normal subgroup of order coprime to its index is the only subgroup of its order ([[grp.cosets.normal-coprime-index-unique]]); [[grp.products.coprime-normal-subgroups]].

**[[tech.compare-sizes-to-force-equality]]: between finite sets of equal size, an inclusion or a surjection is already a bijection.** Used here in Exercises 10 and 12. Where else: [[grp.order.finite-injective-iff-surjective]]; [[grp.foundations.finite-subgroup-test]].

**[[tech.list-the-possible-kernels]]: the kernel of a homomorphism out of $G$ is one of the normal subgroups of $G$.** Used here in Exercises 4(d), 6 and 7. Where else: a homomorphism out of a simple group is injective or trivial ([[grp.homs.simple-group]]); [[grp.permutations.homomorphic-images-of-sn]].

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is determined by the images of generators, and those images are constrained.** Used here in the fourth proof of [[grp.homs.homs-from-cyclic]] and in Exercise 14. Where else: [[grp.homs.aut-of-cyclic]]; [[grp.permutations.automorphisms-preserving-transpositions]].

**[[tech.recognise-a-product-from-inside]]: a normal subgroup and a subgroup that meet only in the identity and together give everything.** Used here in Exercise 15. Where else: [[grp.products.internal-semidirect-product]]; [[grp.products.internal-direct-product]].

**[[tech.work-in-a-quotient]]: pass to $G/N$, where membership of $N$ becomes equality with the identity.** Used here in Exercise 16(b). Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.cosets.power-lands-in-finite-index]].

**[[tech.distinguish-by-an-invariant]]: prove two groups are not isomorphic by computing something isomorphisms preserve.** Used here in the witnesses of the false statements (the number of elements of order $2$, the existence of an element of order $4$, being abelian) and in Exercise 11(b). Where else: [[grp.foundations.order-invariants]]; [[grp.classification.order-8]].

**[[tech.search-the-small-groups-first]], [[tech.drop-a-hypothesis]], [[tech.test-against-infinite-groups]], [[tech.tabulate-and-guess]].** The first two organise the false statements of this lesson: each drops a hypothesis or strengthens a conclusion of one of the theorems. Where a false statement remarks that its finite witness is the smallest (in [[grp.homs.false-quotient-is-codomain]], [[grp.homs.false-quotient-embeds]], [[grp.homs.false-kernel-times-image]], [[grp.homs.false-iso-subgroups-iso-quotients]] and [[grp.homs.false-iso-quotients-iso-kernels]]), that witness was found by going through the groups of order at most $8$. The witnesses of [[grp.homs.false-any-rule-on-cosets]] are maps out of $\mathbb{Z}$, and the first witness of [[grp.homs.false-iso-subgroups-iso-quotients]] is the infinite cyclic group; no claim of smallness is made for those. The third is Exercise 17, where a statement proved by counting fails for the circle group. The fourth is Exercise 18. Where else: [[grp.zoo.counterexamples]].

Exercise 9 uses none of the registered techniques; its solution says so, with what it uses in its place.

## Connections

- **What the results use.** The definition of a homomorphism and of its kernel and image ([[grp.homs.homomorphism]]); that kernels are normal and that the projection onto $G/N$ is a homomorphism with kernel $N$ ([[grp.homs.kernel-normal]]); the quotient group ([[grp.cosets.quotient-group]]). Proof C of the first isomorphism theorem uses neither of the last two theorems: it proves again, for kernels, that the product of two cosets is a coset and that the cosets form a group, and, in a remark after the proof, that the kernel is normal. From the quotient group it takes only the name $G/K$ and the product of sets that defines it. The theorem on the order of the image uses Lagrange's theorem ([[grp.cosets.lagrange]]) in its first proof and not in its second.
- **What uses them.** Almost every later identification of a quotient. The second isomorphism theorem ([[grp.homs.second-isomorphism]]) is the first applied to the projection $G \to G/N$ restricted to a subgroup $H$. The third ([[grp.homs.third-isomorphism]]) is the first applied to the map $aN \mapsto aM$ that the universal property supplies. $G/Z(G) \cong \operatorname{Inn}(G)$ ([[grp.homs.inner-automorphisms]]) is the first applied to $g \mapsto (x \mapsto g x g^{-1})$. The embedding of $G/\operatorname{core}(H)$ in $S_n$ for a subgroup $H$ of index $n$ ([[grp.actions.n-factorial]]) is the first applied to the action on cosets.
- **What they specialise.** The first isomorphism theorem is the canonical factorisation of a map of sets ([[grp.order.canonical-factorisation]]) in the case of a homomorphism, with the addition that the bijection respects the products. Its counting form is Lagrange's theorem for a normal subgroup, read backwards.
- **What they illuminate.** The classification of cyclic groups ([[grp.foundations.cyclic-classification]]), reached here from $k \mapsto a^k$ in the example [[grp.homs.eg-cyclic-groups-as-quotients-of-z]]; the Chinese remainder theorem ([[grp.products.crt]]), proved in Exercise 13 from $x \mapsto (x + m\mathbb{Z}, x + n\mathbb{Z})$.
- **What they are the same idea as.** The orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]). Let $G$ act on the set $H$ by $a \cdot h = f(a)h$; the orbit of $e$ is $\operatorname{im} f$, its stabiliser is $\ker f$, and the bijection $a \ker f \mapsto f(a)$ of that theorem is $\bar f$. The first isomorphism theorem adds that the bijection is a homomorphism, which makes sense because here the stabiliser is normal and the orbit is a group.
- **What they are easily confused with.** The quotient by the kernel is a copy of the image, not of the target ([[grp.homs.false-quotient-is-codomain]]). It is a copy of the image inside $H$, not of a subgroup of $G$ ([[grp.homs.false-quotient-embeds]]); a subgroup of $G$ that maps isomorphically onto the quotient is a complement of the kernel ([[grp.products.complement]]), and it may not exist. Neither of the kernel and the quotient determines the other, even with $G$ fixed ([[grp.homs.false-iso-subgroups-iso-quotients]], [[grp.homs.false-iso-quotients-iso-kernels]]), and $G$ is not their product ([[grp.homs.false-kernel-times-image]]).
- **Outside group theory.** The same theorem, with the same three proofs, holds for rings, vector spaces and modules; for vector spaces its counting form is the rank–nullity formula. No unit of this library records those versions yet.

## Check record

**Written** on 4 December 2026.

**Attack, round 1 (5 December 2026).** An independent agent, given only this file, read all of it and re-derived by hand every proof (the universal property, Proofs A, B and C, both proofs of the order of the image, both proofs on quotients of products, the classification of cyclic groups, the fourth proof on homomorphisms out of a cyclic group) and every exercise solution, looking also for circularity, and found none. With throwaway scripts it recomputed the witnesses and the smallness claims of the false statements over the groups of order at most $8$, the normal subgroups and quotients of Exercise 6, the products right to left in Exercise 5, the criterion of Exercise 3, the counts of Exercise 7 and of the example on $C_n$, the automorphisms in Exercise 11(b), Exercise 15(c), the determinants in the opening pair, the kernel formula of Exercise 18, and the derived subgroups of $GL_2(\mathbb{F}_p)$ for $p = 2, 3, 5$. Every concrete numerical claim it tested was correct. It did not examine whether this record is true of the script, the claim that the lesson on isomorphisms proves the same three isomorphisms, or the "Where else" pointers to other units. Every unit then in the lesson was examined. It raised 17 objections (1 error, 6 gaps, 3 unclear, 7 nits). All 17 were fixed; none was answered without a change, none is open, and no unit is disputed. Each claim was re-derived before the change; for objection 2 the derived subgroups of $GL_2(\mathbb{F}_p)$ for $p = 2, 3, 5, 7$ and of $GL_3(\mathbb{F}_2)$ were recomputed (orders $3$, $24$, $120$, $336$, $168$, against $\lvert SL \rvert = 6, 24, 120, 336, 168$).

1. **`grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n`, gap.** The proof proved a theorem stated only in another lesson; its paragraphs referred to "part 3" without saying what the parts were, so nobody could check that it proved exactly the theorem. *Fixed:* the statement, with its three numbered parts as the lesson on maps from cyclic groups gives them, now opens the unit, and each paragraph of the proof is labelled by the part it proves (existence in parts 1 and 2, necessity in part 2, uniqueness and the formula in parts 1 and 2, part 3).
2. **`x.grp.homs.first-isomorphism.14`, "Where else", error.** It said that every homomorphism from $GL_n(F)$ to an abelian group factors through the determinant "with two small exceptions". That holds exactly when the derived subgroup of $GL_n(F)$ is $SL_n(F)$, which fails only for $GL_2(\mathbb{F}_2) \cong S_3$; the two exceptions belong to the different statement that $SL_n(F)$ is perfect. *Fixed:* the pointer now says "with one small exception, $GL_2(\mathbb{F}_2) \cong S_3$", cites [[grp.linear.false-derived-subgroup-of-gl2-f2]] beside [[grp.linear.sl-perfect]] (whose planned statement records both facts), and says that the two exceptions $SL_2(\mathbb{F}_2)$, $SL_2(\mathbb{F}_3)$ are those of the other statement.
3. **Front matter, reason for `grp.permutations.sign`, gap.** It said "used only as a concrete homomorphism in the table and in Exercise 14", but the sign is also used in [[grp.homs.false-kernel-times-image]] and Exercise 15(c), and Exercise 14(b) uses the theorem that parity is well defined. *Fixed:* "only" is dropped, all four places are listed, and the Exercise 14(b) entry names the parity theorem.
4. **Front matter `assumes`, gap.** Units cited as warrants in proofs and solutions were missing. *Fixed:* added with reasons, those used only in exercises marked "Exercise only", as the other lessons of this cluster do: [[grp.homs.hom-preserves-structure]], [[grp.homs.homs-from-cyclic]], [[grp.foundations.cyclic-classification]], [[grp.foundations.subgroups-of-cyclic]], [[grp.permutations.alternating-group]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.generators-of-sn]], [[grp.cosets.order-of-element-divides]], [[grp.zoo.s3]], [[grp.zoo.d4]], [[grp.zoo.a4]], [[grp.classification.order-up-to-7]], [[grp.classification.order-8]] and [[grp.order.finite-injective-iff-surjective]]; the reason for [[grp.zoo.q8]] now also names Exercise 6(c).
5. **`grp.homs.eg-circle-as-quotient`, gap.** "The cosets of $0, \tfrac1n, \dots, \tfrac{n-1}n$ form the only subgroup of order $n$" had no argument. *Fixed:* the step is given: in a subgroup of order $n$ every element has order dividing $n$ ([[grp.cosets.order-of-element-divides]]), so $nt \in \mathbb{Z}$; there are exactly $n$ such cosets, so the subgroup is all of them.
6. **`x.grp.homs.first-isomorphism.17`, gap.** The exercise is rule-marked, but the answer gave "one example" while many answers are correct, so no rule was stated. *Fixed:* the answer now states the marking rule (a group $G$, a normal $N \ne \lbrace e \rbrace$, and a surjective homomorphism $G \to G$ with kernel $N$ or an explicit isomorphism $G/N \to G$, with its properties checked; no finite group and not $\mathbb{Z}$), then gives $\mathbb{T}$ as the model answer. The mark stays `rule`.
7. **`grp.homs.false-quotient-embeds`, "Why it is tempting", gap.** "For every finite cyclic group the statement is true" was a general claim with no proof, while the script checks only orders up to $12$. *Fixed:* a short proof is added: the quotient of $C_n = \langle a \rangle$ by its subgroup of order $d$ is generated by $aN$ and has $n/d$ elements, and $\langle a^d \rangle$ is a cyclic subgroup of the same order ([[grp.foundations.subgroups-of-cyclic]], [[grp.foundations.cyclic-classification]]).
8. **`grp.homs.false-kernel-times-image`, "Where the argument fails", unclear.** "To make $G$ a product one would need a subgroup … that commutes with the kernel", read as a necessary condition for an abstract isomorphism $G \cong \ker f \times \operatorname{im} f$, is false for some infinite abelian groups (the attacker's witness: a countable direct sum of copies of $\mathbb{Z}/4 \oplus \mathbb{Z}/2$, with $K$ generated by $2$ in the first $\mathbb{Z}/4$; re-derived and correct). *Fixed:* the sentence now speaks of making $G$ the internal direct product of $\ker f$ and a subgroup, and says that this is where the natural argument breaks, not a test for the isomorphism; for the two witnesses the invariants settle the matter.
9. **`grp.homs.eg-define-on-the-group-not-the-cosets` and the Techniques entry for [[tech.identify-a-quotient-by-a-surjection]], unclear.** Both said every row of the table follows the four steps, but in rows two to five the homomorphism is not onto its stated target. *Fixed:* step 2 now says to take $Q$ to be the image when $f$ was written with a larger target; the example and the Techniques entry say that rows two to five do this.
10. **Techniques section, last paragraph, unclear.** "Each witness is the smallest one, found by going through the groups of order at most $8$" is untrue of the witnesses out of $\mathbb{Z}$ in [[grp.homs.false-any-rule-on-cosets]] and of the infinite cyclic witness in [[grp.homs.false-iso-subgroups-iso-quotients]]. *Fixed:* the claim is restricted to the five false statements that remark on the smallness of a finite witness, named by id, and the infinite witnesses are said to carry no such claim.
11. **`grp.homs.quotient-universal-property.proof-constant-on-cosets` and `grp.homs.first-isomorphism.proof-check-the-induced-map`, "Uses" lines, nit.** The first omitted [[grp.homs.kernel-normal]] (the projection is a homomorphism, in part 3) and [[grp.cosets.coset-equality]] (the injectivity step); the second omitted [[grp.foundations.isomorphic-groups]]. *Fixed:* all three added, and the front-matter reason for [[grp.cosets.coset-equality]] now names the proof of the universal property.
12. **Comparison after the two proofs of [[grp.homs.quotient-of-product]] (in `grp.homs.quotient-of-product.proof-map-on-cosets`), nit.** It counted "five" checks and listed six. *Fixed:* "six (subgroup, normal, well defined, injective, homomorphism, surjective)", counted as the first proof's three are.
13. **`grp.homs.eg-circle-as-quotient`, the $SO_2(\mathbb{R})$ paragraph, nit.** $A A^{\mathsf T} = I$ speaks of rows, and the argument used columns. *Fixed:* the text now says that $A A^{\mathsf T} = I$ makes $A^{\mathsf T}$ the inverse of $A$, so $A^{\mathsf T} A = I$ too, which says the columns are orthonormal.
14. **`x.grp.homs.first-isomorphism.02` and the Techniques section, nit.** Part (c) makes the move of [[tech.identify-a-quotient-by-a-surjection]] and part (b) that of [[tech.map-into-a-product-by-components]] (a kernel of a map into a product as the intersection of kernels), but the exercise was tagged "None from the registry". *Fixed:* both are tagged, part by part; part (a) still uses none, and the Techniques section lists Exercise 2(b) and 2(c) under the two techniques and keeps only Exercise 9 and Exercise 2(a) in its "none" sentence.
15. **`x.grp.homs.first-isomorphism.11`, "Where else", nit.** "(b) shows that the subgroup of squares is characteristic" overstated what the statement of (b) shows. *Fixed:* "the direct argument in (b), that an automorphism sends squares to squares, shows that the subgroup of squares … is one".
16. **Front-matter connection `illuminates grp.products.crt`, nit.** Its reason proved surjectivity by counting, while Exercise 13 proves it through Bézout's identity, which gives $m\mathbb{Z} + n\mathbb{Z} = \mathbb{Z}$. *Fixed:* the reason now gives the Bézout argument of Exercise 13 and mentions counting as a second route.
17. **Connections, first bullet, and the remark after Proof C (in `grp.homs.first-isomorphism.proof-transport-from-the-image`), nit.** They said Proof C proves kernel-normal and quotient-group again, while the proof itself proves only that cosets multiply (normality is in a remark) and takes the name $G/K$ from the quotient group. *Fixed:* both now say that Step 1 proves again that cosets of the kernel multiply, Step 2 makes them a group, a remark after the proof shows normality, and only the name $G/K$ and the product of sets that defines it come from [[grp.cosets.quotient-group]].
**Change made for the second-run namespace rule, not for an objection (5 December 2026).** Units of this lesson may carry only ids of the `grp.homs` cluster. The proof unit `grp.foundations.cyclic-classification.proof-kernel-of-the-power-map`, a proof of a statement of the foundations cluster, was replaced by the example [[grp.homs.eg-cyclic-groups-as-quotients-of-z]], which carries the same argument as a worked application of the first isomorphism theorem and cites [[grp.foundations.cyclic-classification]] for the statement. It now stands in the Examples section, after the table. Every reference inside the lesson was updated: the fourth proof of [[grp.homs.homs-from-cyclic]] cites the example for the isomorphism $\mathbb{Z}/n\mathbb{Z} \to A$, the "Powers" row of the table, the front-matter reasons for [[grp.foundations.subgroups-of-z]] and [[grp.foundations.laws-of-exponents]], the connection to [[grp.foundations.cyclic-classification]], the Techniques entry for [[tech.identify-a-quotient-by-a-surjection]] and the Connections section, and the script's output line. The entry in `proposals.yaml` under `cross_cluster_proofs` is kept and now has `text_in` naming the example. The example was marked `none` after this change; round 2 examined it under its new id, and it is now marked `attacked`. One positional reference was missed by this change and fixed in round 2 (objection 1): the "Winding" row of the table pointed to "the next example", which had become the example on cyclic groups.

**Attack, round 2 (5 December 2026).** An independent agent, given only this file, examined the units changed in round 1 or carrying an error or gap objection in round 1, and the example that replaced a unit under the namespace rule: [[grp.homs.eg-cyclic-groups-as-quotients-of-z]] (including the case $n = 0$, the identification of $n$ with $\lvert C \rvert$ and with the order of $a$, and the absence of circularity with the fourth proof), the fourth proof of [[grp.homs.homs-from-cyclic]], the proof of the universal property, Proofs A and C, the second proof on quotients of products, the table of examples, the examples on the circle and on the method, the false statements that a quotient embeds and that $G$ is the product of kernel and image, Exercises 2, 11, 14 and 17, and the front matter (the `assumes` reasons and the nine connections). It re-derived each by hand and with throwaway scripts recomputed Exercise 2, the subgroup of squares of $C_4 \times C_2$ and its automorphisms, the coset representatives of $Z(Q_8)$, the derived subgroups of $GL_2(\mathbb{F}_2)$ and $GL_2(\mathbb{F}_3)$, the subgroup of order $6$ of $\mathbb{R}/\mathbb{Z}$ and the kernel of doubling on $\mathbb{Q}/\mathbb{Z}$; all were correct, and it found every round-1 objection resolved in the text. It found no mathematical error and raised 10 objections (0 errors, 1 gap, 2 unclear, 7 nits), about a broken cross-reference, the record, the front matter and marking. All 10 were fixed; none was answered without a change, none is open, and no unit is disputed. Each was re-derived before the change. Every changed unit was examined in this round, except Proof B, which was examined in round 1; each change answers an objection on the unit directly, so they stay `attacked`; the example on cyclic groups, examined in this round, is now `attacked` (not `script`: the script asserts only instances of its general claims).

1. **`grp.homs.eg-quotients-by-surjections`, unclear.** The "Winding" reason said the row is "treated in the next example", which since the namespace change is the example on cyclic groups, while the "Powers" reason correctly pointed to that example; the record's claim that every reference was updated was not fully true. *Fixed:* the "Winding" reason now points to [[grp.homs.eg-circle-as-quotient]] by id, and the paragraph on the namespace change records the missed reference.
2. **Front matter `assumes` and `x.grp.homs.first-isomorphism.17`, gap.** The solution of Exercise 17 quotes the structure theorem for divisible abelian groups ([[grp.abelian.divisible-group]]) as the warrant for $\mathbb{T} \cong \mathbb{C}^{\times}$, and draws a conclusion about [[grp.homs.false-quotient-is-codomain]] from it, but the unit was not in `assumes`. *Fixed:* added as a forward reference, quoted without proof, with that reason.
3. **`x.grp.homs.first-isomorphism.17`, unclear.** The exercise was marked `rule`, but the rule ("each with its properties checked") needs a reader for infinite groups, and as a sufficient condition it left undecided correct answers such as $G = \mathbb{C}^{\times}$, $N = \mathbb{R}_{>0}$, where $G/N \cong \mathbb{T} \cong G$ rests on the non-constructive isomorphism. Re-derived: that answer is correct given the quoted fact. *Fixed:* the exercise is now marked `judged`; the solution says that marking needs a reader, gives the condition as "if and only if" (a normal $N \ne \lbrace e \rbrace$ and a correct proof that $G/N \cong G$), and says that a proof resting on a named theorem quoted without proof, such as that example, is correct when the theorem is named and its hypotheses are checked.
4. **Check record, "Script" entry for [[grp.homs.false-quotient-is-codomain]], nit.** It said Exercise 17 "is marked `none`", but its header says `check=attacked`. *Fixed:* "which is not marked `script`".
5. **`grp.homs.first-isomorphism.proof-transport-from-the-image`, nit.** Proof C stopped once $\bar f$ was shown to be an isomorphism and did not mention the theorem's three consequences. *Fixed:* a sentence before the end of the proof says that they follow from the isomorphism exactly as at the end of Proof A. Proof B (`grp.homs.first-isomorphism.proof-universal-property`), outside this round, had the same omission, which the objection noted; the same sentence was added there.
6. **Front matter, reason for `grp.foundations.cyclic-classification`, nit.** It said that the fourth proof on homomorphisms out of a cyclic group uses the isomorphism $\mathbb{Z}/n\mathbb{Z} \to A$, but that proof takes it from the example, which derives it from the first isomorphism theorem. *Fixed:* the reason now leads with the genuine use (the false statement that a quotient embeds), says that the example reaches and cites the statement, and says that the fourth proof does not use it.
7. **`x.grp.homs.first-isomorphism.02` and the Techniques section, nit.** Part (a) was said to use no registered technique, while part (c), doing the same with a map that is onto its target, was tagged [[tech.identify-a-quotient-by-a-surjection]], and the Techniques entry counts rows of the table whose target is replaced by the image as uses. *Fixed:* by the lesson's own standard (a) is a use; the solution of (a) now says that $f$, read as a map onto its image, is a surjection with kernel $\lbrace \bar 0, \bar 4, \bar 8 \rbrace$; (a) is tagged; the Techniques entry lists Exercise 2(a); and the "none" sentence names only Exercise 9. This reverses the part of the round-1 answer to objection 14 that left (a) untagged.
8. **`grp.homs.eg-circle-as-quotient` and the remark after the table, nit.** [[grp.zoo.q-and-q-mod-z]] and [[grp.products.internal-direct-product]] were cited beside claims as if warrants, and are not in `assumes`. *Fixed:* both claims are now proved in place (the isomorphism sends the coset of $\tfrac kn$ to $e^{2\pi i k/n}$; $z = ru$ with $r > 0$, $\lvert u \rvert = 1$ forces $r = \lvert z \rvert$), and the two units are cited as pointers ("see").
9. **`grp.homs.homs-from-cyclic.proof-factor-through-z-mod-n`, part 3, nit.** When $a$ has finite order $n$, a homomorphism is attached to $h$ in part 2 only if $h^n = e$, which the proof did not say. *Fixed:* a parenthesis says that $h^n = e$ holds by the necessity just shown, so part 2 applies.
10. **`grp.homs.eg-cyclic-groups-as-quotients-of-z`, nit.** The tag [[tech.identify-a-quotient-by-a-surjection]] sat on the sentence that concludes by transitivity, not on the application of the theorem. *Fixed:* the tag is moved to the sentence "By [[grp.homs.first-isomorphism]], applied to this surjection, …".

**Script.** `checks/first_isomorphism.py` builds small finite groups as multiplication tables (the cyclic groups of order at most $8$ and of order $12$, $V_4$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $S_3$, $D_4$, $Q_8$ as matrices over the field with three elements, $A_4$, $S_4$), enumerates all homomorphisms between pairs of them, and asserts the following.

*Units marked `script`: every concrete claim of the unit is asserted.*

- [[grp.homs.eg-reduction-z12-to-z4]]: the rule is a homomorphism, its kernel, its image, the quotient.
- [[grp.homs.eg-homs-out-of-cn]]: the two counts and the lists of solutions behind them ($e$ and the three transpositions in $S_3$; $e$ and $c^2$ in $C_4$); and the bijection with the elements $h$ with $h^n = e$, for every $n \le 8$ and six target groups. The bijection in general is the theorem [[grp.homs.homs-from-cyclic]], proved in the Proofs section.
- [[grp.homs.false-any-rule-on-cosets]]: both witnesses, the value $f(6) = 2 + 4\mathbb{Z}$, and the criterion "$n$ divides $m$" for all moduli up to $12$.
- [[grp.homs.false-quotient-is-codomain]]: the two finite witnesses, and that $x \mapsto 2x$ is additive and injective on a window of integers. The fact about $\mathbb{T}$ and $\mathbb{C}^{\times}$ is not stated in this unit; it sits in the solution of Exercise 17, which is not marked `script`.
- [[grp.homs.false-quotient-embeds]]: the witness $Q_8$; that no group of order at most $7$ is a witness; that $Q_8$ is the only one of order $8$; that no cyclic group of order at most $12$ is a witness (the text proves it for every finite cyclic group); that none of the sixteen sets of representatives of the cosets of $Z(Q_8)$ is closed under products, and the squares used in the argument. The lists of groups of those orders are taken from the classification, not proved by the script. The infinite witness rests on the one-line argument in the text.
- [[grp.homs.false-kernel-times-image]]: both witnesses; that $C_4$ has one subgroup of order $2$; that $\langle (1\,2) \rangle$ maps onto the image of the second witness and fails to commute with its kernel; and that for $C_1$, $C_2$, $C_3$ and $V_4$ the group is isomorphic to $K \times G/K$ for every normal subgroup $K$, so that no homomorphism out of them is a witness, whatever its target.
- [[grp.homs.false-iso-subgroups-iso-quotients]] and [[grp.homs.false-iso-quotients-iso-kernels]]: the finite witnesses, that no group of order at most $7$ is a witness for either, and the remark on $C_4$ and $V_4$. Of the infinite witness only the counts of cosets are asserted; that $\langle a^2 \rangle \cong \langle a^3 \rangle$ rests on the one-line argument in the text.
- Exercises 2, 3, 4, 5, 6, 7, 9 and 15, and part (b) of Exercise 11: every stated answer and every witness. In Exercise 3 the general criterion is asserted for all $m, n \le 12$ and all $c$. The general statements that these units prove rather than compute (Exercise 4(a), (b), (e) and the remark in (c); the counting formula of Exercise 7; Exercise 11(a); Exercise 15(a), (b)) are not concrete claims; the script asserts them on instances: Exercise 4(b) for four sources and three targets, Exercise 7's formula for five pairs of groups, Exercise 11(a) for every automorphism of six groups, and Exercise 15(a), (b) for every idempotent endomorphism of eight small groups.

*Units not marked `script` for which the script asserts instances only.* These units make general statements or concern infinite groups, so a finite computation cannot assert every claim.

- The example [[grp.homs.eg-cyclic-groups-as-quotients-of-z]]: for every element $x$ of $C_6$, $C_8$ and $C_{12}$, that the kernel of $k \mapsto x^k$ on a window of integers is the set of multiples of the order of $x$.
- The fourth proof of [[grp.homs.homs-from-cyclic]]: for $n \le 8$, six target groups and every $h$, that $k \mapsto h^k$ is constant on the cosets of $n\mathbb{Z}$ exactly when $h^n = e$, and that the induced map is then a homomorphism sending $1 + n\mathbb{Z}$ to $h$.
- The three main theorems [[grp.homs.quotient-universal-property]], [[grp.homs.first-isomorphism]] and [[grp.homs.order-of-image]]: every clause, for every homomorphism from each of ten groups of order at most $12$ to each of eight groups of order at most $8$ and every normal subgroup of the source; also the equality $F_x F_y = F_{xy}$ of Proof C.
- [[grp.homs.quotient-of-product]]: for five pairs of groups and all pairs of normal subgroups.
- The opening pair, the table of examples and the example on the circle: the identities for determinants, moduli and rotation matrices symbolically; the matrices $X$, $X'$, $Y$; the exponential at multiples of $\tfrac1{12}$, exactly; the determinant on $GL_2(\mathbb{F}_p)$ for $p = 2, 3, 5$; the sign on $S_3$ and $S_4$.
- Exercise 1(b) for $p = 2, 3, 5$; Exercises 8, 10, 12, 13 and 14 on small groups; Exercise 17 (the kernel of squaring, and the finite case); Exercise 18 for ten pairs $(a, b)$ on a box of integer points.

**Not checked by a script.** The proofs in the Proofs section; the solutions of Exercises 1(a), 8, 10, 12, 13, 14, 16, 17 and 18 as arguments (all re-derived by hand in round 1 of the attack, as was the argument of [[grp.homs.eg-cyclic-groups-as-quotients-of-z]] under its old id; Exercises 14 and 17 and that example were re-derived again in round 2); the facts from analysis quoted in the example on the circle; the isomorphism of $\mathbb{T}$ with $\mathbb{C}^{\times}$ quoted in the solution of Exercise 17; the "Where else" pointers, which refer to units of other clusters that are planned and not yet written.
