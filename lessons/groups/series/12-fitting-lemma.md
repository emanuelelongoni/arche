---
id: lesson.grp.series.fitting-lemma
title: Normal endomorphisms and Fitting's lemma
cluster: grp.series
state: draft
assumes:
  - id: grp.series.chain-conditions
    reason: Fitting's lemma assumes Max-n and Min-n; the theorem on the two chains applies Max-n to the kernels of the powers of an endomorphism and Min-n to their images.
  - id: grp.series.endomorphisms-under-chain-conditions
    reason: Its Proof A is the pattern for the theorem on the two chains; Exercise 11 quotes its part 1 and is set against its part 2.
  - id: grp.series.indecomposable-group
    reason: The dichotomy and the theorem on sums of nilpotent endomorphisms are about indecomposable groups, which are different from 1 by definition.
  - id: grp.series.direct-factors-and-idempotents
    reason: It introduced normal endomorphisms and proved that the projections of a direct product are normal; the converse of the dichotomy and the example on projections use this.
  - id: grp.series.operator-group
    reason: The operator form of Fitting's lemma is stated for a group with operators and uses admissible subgroups and operator homomorphisms as defined there.
  - id: grp.series.special-cases-of-operators
    reason: Proof A of the theorem on linear maps uses its part 6, that the admissible subgroups of a vector space with the scalars as operators are the subspaces; the definition uses its part 2.
  - id: grp.homs.homomorphism
    reason: Endomorphisms are homomorphisms from a group to itself; every proof uses that they respect products and inverses.
  - id: grp.homs.kernel-normal
    reason: The kernels of the powers of any endomorphism are normal subgroups, which is why Max-n applies to them without any hypothesis on the endomorphism.
  - id: grp.homs.first-isomorphism
    reason: Proof B of Fitting's lemma uses that the image of f^n is isomorphic to G modulo the kernel of f^n, to count.
  - id: grp.homs.inner-automorphisms
    reason: A normal endomorphism is one that commutes with every inner automorphism; Exercise 4 uses that conjugation by g is an automorphism.
  - id: grp.products.internal-direct-product
    reason: The conclusion G = H x K of Fitting's lemma is reached by its criterion - two normal subgroups with product G and intersection 1.
  - id: grp.cosets.normal-subgroup
    reason: The properties of normal endomorphisms are statements about normal subgroups.
  - id: grp.cosets.centre
    reason: A surjective normal endomorphism moves each element by a central element; the examples and Exercises 3, 4, 5 and 15 use the centre.
  - id: grp.cosets.centraliser
    reason: Part 3 of the theorem on properties says that g^-1 f(g) lies in the centraliser of the image of f.
  - id: grp.cosets.lagrange
    reason: Proof B of Fitting's lemma uses that the order of G is the order of a kernel times the order of the image.
  - id: grp.cosets.product-formula
    reason: Proof B of Fitting's lemma counts the product set of the image and the kernel.
  - id: grp.series.max-and-min-are-independent
    reason: The witnesses Z and the Prufer group for the need for both chain conditions are the groups of that theorem.
  - id: grp.series.indecomposable-cyclic-groups
    reason: Z, the Prufer groups and the cyclic groups of prime power order are quoted as indecomposable in the false statements and in Exercise 10.
  - id: grp.products.internal-semidirect-product
    reason: Exercise 8 recognises a semidirect product from a normal subgroup and a complement.
  - id: grp.homs.homs-between-cyclic
    reason: Exercise 10 uses that an endomorphism of a cyclic group is a power map determined by the image of a generator.
  - id: grp.solvable.commutator
    reason: Exercise 15 computes with commutators [x, y] = x y x^-1 y^-1 and with the derived subgroup.
  - id: grp.abelian.primary-decomposition
    reason: Exercise 14 compares the Fitting decomposition for the p-th power map with the splitting of a finite abelian group into its p-part and the rest.
  - id: grp.products.endomorphisms-as-matrices
    reason: Exercise 16 and the last false statement write the endomorphisms of V_4 as 2 by 2 matrices over the field with two elements.
techniques: [tech.iterate-until-the-chain-stabilises, tech.dualise-the-statement, tech.ask-what-the-proof-used, tech.recognise-a-product-from-inside, tech.compare-sizes-to-force-equality, tech.evaluate-a-product-two-ways, tech.carry-over-by-analogy, tech.expand-a-power-of-a-sum-of-commuting-nilpotents, tech.list-the-possible-kernels, tech.pin-down-a-map-by-generator-images, tech.drop-a-hypothesis, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.translate-into-commutator-language, tech.do-linear-algebra-over-fp]
connections:
  - from: grp.series.endomorphism-chains-stabilise
    rel: same-idea-as
    to: grp.series.endomorphisms-under-chain-conditions
    reason: Both follow the ascending sequence of kernels and the descending sequence of images of the powers of one endomorphism to the step where a chain condition stops them; the theorem here adds that normality of the endomorphism makes the images normal, so that Min-n is enough for them.
  - from: grp.series.fitting-lemma
    rel: uses
    to: grp.series.chain-conditions
    reason: Min-n stops the images of the powers, which gives G = HK, and Max-n stops the kernels, which gives H meet K = 1.
  - from: grp.series.fitting-lemma
    rel: generalises
    to: grp.series.direct-factors-and-idempotents
    reason: For a normal idempotent endomorphism the two chains are constant from the first step, so the decomposition G = im f x ker f of that theorem is the case n = 1 of Fitting's lemma, and there no chain condition is needed.
  - from: grp.series.fitting-lemma-with-operators
    rel: generalises
    to: grp.series.fitting-lemma
    reason: With an empty set of operators the admissible subgroups are all subgroups and the operator form is the lemma itself.
  - from: grp.series.fitting-decomposition-of-a-linear-map
    rel: specialises
    to: grp.series.fitting-lemma-with-operators
    reason: A finite-dimensional vector space with the scalars as operators satisfies both chain conditions on admissible subgroups, which are its subspaces, and a linear map is a normal operator endomorphism.
  - from: grp.series.indecomposable-normal-endomorphisms
    rel: uses
    to: grp.series.fitting-lemma
    reason: In the Fitting decomposition of an indecomposable group one of the two factors is 1, and the two cases are nilpotent and bijective.
  - from: grp.series.krull-remak-schmidt
    rel: uses
    to: grp.series.sum-of-nilpotent-normal-endomorphisms
    reason: The exchange step restricts projections that add up to the identity to an indecomposable factor; since a sum of nilpotent normal endomorphisms cannot be the identity, one of them is an automorphism.
  - from: grp.series.central-automorphism
    rel: specialises
    to: grp.series.normal-endomorphism
    reason: A bijective normal endomorphism moves every element by a central element (part 3 of the theorem on properties and Exercise 4), which is the definition of a central automorphism.
  - from: grp.series.fitting-lemma
    rel: illuminates
    to: grp.abelian.primary-decomposition
    reason: For the p-th power map of a finite abelian group the two Fitting factors are the p-part and the set of elements of order prime to p (Exercise 14).
checks:
  scripts: [checks/fitting_lemma.py]
  attack: {date: "2026-12-10", objections: 4, open: 0, note: "Mathematical review with SageMath."}
---

# Normal endomorphisms and Fitting's lemma

A linear map of a finite-dimensional vector space to itself splits the space in two: a part on which the map is invertible, and a part which a high enough power of the map sends to zero. This lesson proves the same for groups. The maps that play the part of linear maps are the *normal* endomorphisms, those that commute with every conjugation, and finite dimension is replaced by the two chain conditions on normal subgroups. The result is Fitting's lemma. Its main consequence is that an indecomposable group has only two kinds of normal endomorphism, and the lesson ends with what this says about sums; that is the tool the next lesson needs for the uniqueness of direct decompositions ([[grp.series.krull-remak-schmidt]]).

Throughout, $1$ stands for the trivial subgroup $\lbrace e \rbrace$ and for a trivial group, and "$G = H \times K$" for subgroups $H, K$ of $G$ means that $G$ is the internal direct product of $H$ and $K$ ([[grp.products.internal-direct-product]]): both are normal, $HK = G$ and $H \cap K = 1$. An *endomorphism* of $G$ is a homomorphism $f : G \to G$; its image is written $\operatorname{im} f$ and its kernel $\ker f$. Composites are read from right to left, $(f \circ h)(x) = f(h(x))$, and $f^k$ is the composite of $k$ copies of $f$, with $f^0 = \mathrm{id}$, the identity map. The endomorphism $x \mapsto e$ is written $0$. Max-n and Min-n are the ascending and the descending chain condition on normal subgroups ([[grp.series.chain-conditions]]). The dihedral group $D_n$ of order $2n$ is generated by $r$ of order $n$ and $s$ of order $2$ with $s r s^{-1} = r^{-1}$.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-a-matrix-and-squaring-on-c12 check=attacked,script -->
**A matrix on $\mathbb{R}^3$, and squaring on $C_{12}$.**

*Case 1: a linear map.* Let $T : \mathbb{R}^3 \to \mathbb{R}^3$ be the linear map with matrix

$$T = \begin{pmatrix} 2 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}, \qquad\text{so}\qquad T e_1 = 2 e_1, \quad T e_2 = 0, \quad T e_3 = e_2$$

on the standard basis $e_1, e_2, e_3$. Its image is the plane spanned by $e_1$ and $e_2$, and its kernel is the line spanned by $e_2$. The kernel lies inside the image, so the two do not split the space between them: their sum is only the plane.

Apply $T$ twice: $T^2 e_1 = 4 e_1$, $T^2 e_2 = 0$, $T^2 e_3 = T e_2 = 0$. The image of $T^2$ is the line spanned by $e_1$, and the kernel of $T^2$ is the plane spanned by $e_2$ and $e_3$. Now the two meet only in $0$ and together span $\mathbb{R}^3$. Applying $T$ a third time changes neither: $T^3$ has the same image and the same kernel as $T^2$. On the line $\mathbb{R} e_1$ the map $T$ is multiplication by $2$, which is invertible. On the plane spanned by $e_2, e_3$ it sends $e_3 \mapsto e_2 \mapsto 0$.

*Case 2: a map of a group.* Let $C_{12} = \langle g \rangle$ and let $f(x) = x^2$; this is a homomorphism because $C_{12}$ is abelian. Its image is $\langle g^2 \rangle$, of order $6$, and its kernel is $\lbrace e, g^6 \rbrace$. The kernel lies inside the image, so $(\operatorname{im} f)(\ker f) = \langle g^2 \rangle$ is not all of $C_{12}$.

Apply $f$ twice: $f^2(x) = x^4$. The image of $f^2$ is $\langle g^4 \rangle = \lbrace e, g^4, g^8 \rbrace$, and the kernel of $f^2$ is the set of $x$ with $x^4 = e$, which is $\langle g^3 \rangle = \lbrace e, g^3, g^6, g^9 \rbrace$. These two subgroups have orders $3$ and $4$, they meet only in $e$, and their product has $12$ elements. A third application changes neither: $f^3(x) = x^8$ has image $\langle g^8 \rangle = \langle g^4 \rangle$, and $x^8 = e$ holds for the same four elements as $x^4 = e$. On $\langle g^4 \rangle$ the map $f$ exchanges $g^4$ and $g^8$, so it is a bijection. On $\langle g^3 \rangle$ it sends $g^3 \mapsto g^6 \mapsto e$.

**Prompt.** In each case, the image and the kernel of the map itself failed to split the whole, and those of its square succeeded. What made the square succeed, and how does the map act on each of the two pieces? Would the cube have done as well?

<details>
<summary>What the cases share</summary>

In both cases the images of the powers shrink and the kernels grow, for two steps, and then both stop: the third power has the same image and the same kernel as the second. At the step where they have stopped, the image and the kernel meet only in the neutral element and together give everything, so that

$$\mathbb{R}^3 = \mathbb{R} e_1 \oplus (\mathbb{R} e_2 + \mathbb{R} e_3), \qquad C_{12} = \langle g^4 \rangle \times \langle g^3 \rangle .$$

On the first piece the map is a bijection of the piece to itself. On the second piece some power of the map sends everything to the neutral element. The cube, and every higher power, gives the same two pieces, since nothing changes after the second step.

Two things were used without comment. Both sequences did stop; in $\mathbb{R}^3$ that is because dimensions are whole numbers between $0$ and $3$, and in $C_{12}$ because the group is finite. And in $C_{12}$ the images were normal subgroups, because every subgroup of an abelian group is. The lesson replaces the first by the two chain conditions and the second by a condition on the map.

</details>

## Statements

<!-- unit: kind=definition id=grp.series.normal-endomorphism check=attacked -->
**Definition (normal endomorphism; nilpotent endomorphism).** Let $G$ be a group. An endomorphism $f$ of $G$ is *normal* if

$$f(g x g^{-1}) = g\, f(x)\, g^{-1} \qquad \text{for all } g, x \in G .$$

Two more forms of the same condition:

- (a) $f \circ c_g = c_g \circ f$ for every $g \in G$, where $c_g : x \mapsto g x g^{-1}$ is the inner automorphism given by $g$ ([[grp.homs.inner-automorphisms]]). That is, $f$ commutes with every inner automorphism.
- (b) Make $G$ a group with operators by letting each $g \in G$ act as $c_g$ (part 2 of [[grp.series.special-cases-of-operators]]). Then $f$ is normal exactly when it is an operator homomorphism from $G$ to $G$ ([[grp.series.operator-group]]).

Each form is the displayed equation written in other words.

An endomorphism $f$ of $G$ is *nilpotent* if $f^m = 0$ for some $m \ge 1$, that is, $f^m(x) = e$ for every $x \in G$.

Four remarks.

1. The identity $\mathrm{id}$ and the endomorphism $0$ are normal. In an abelian group every endomorphism is normal, because both sides of the condition are $f(x)$.
2. The condition was first met in [[grp.series.direct-factors-and-idempotents]], for endomorphisms with $f \circ f = f$: there the normal ones are exactly the projections of $G$ onto a direct factor along a direct complement.
3. "Normal" is a condition on the map, and it is stronger than "the image is a normal subgroup" (Exercise 3 (a)).
4. If $G \ne 1$, a nilpotent endomorphism is not injective: if $f$ is injective then so is $f^m$, and $0$ is not injective on a group with more than one element. In particular no endomorphism of a group $G \ne 1$ is both nilpotent and an automorphism. On the trivial group the one endomorphism is both.

<!-- unit: kind=theorem id=grp.series.normal-endomorphism-properties check=attacked -->
**Theorem (what normal endomorphisms preserve).** Let $G$ be a group.

1. If $f$ and $h$ are normal endomorphisms of $G$, then so is $f \circ h$. So every power $f^k$ of a normal endomorphism is normal. If $f$ is normal and bijective, then $f^{-1}$ is normal.
2. Let $f$ be a normal endomorphism and $N \trianglelefteq G$. Then $f(N) \trianglelefteq G$. In particular $\operatorname{im} f^k \trianglelefteq G$ for every $k \ge 0$.
3. An endomorphism $f$ of $G$ is normal if and only if, for every $g \in G$, the element $g^{-1} f(g)$ commutes with every element of $\operatorname{im} f$, that is, $g^{-1} f(g) \in C_G(\operatorname{im} f)$. In particular, if $f$ is normal and surjective, then $g^{-1} f(g) \in Z(G)$ for every $g \in G$.

Part 2 is what the rest of the lesson needs. The kernels $\ker f^k$ are normal subgroups for every endomorphism ([[grp.homs.kernel-normal]]); normality of $f$ guarantees normality of the images. For an endomorphism that is not normal the image of a normal subgroup, even of $G$ itself, need not be normal ([[grp.homs.false-image-of-normal-is-normal]]; [[grp.series.eg-retraction-of-s3]]).

<!-- unit: kind=theorem id=grp.series.endomorphism-chains-stabilise check=attacked -->
**Theorem (the two chains of an endomorphism).** Let $f$ be an endomorphism of a group $G$. For $k \ge 0$ put $K_k = \ker f^k$ and $I_k = \operatorname{im} f^k$.

1. *Two monotone sequences.* $1 = K_0 \le K_1 \le K_2 \le \cdots$ and $G = I_0 \ge I_1 \ge I_2 \ge \cdots$. Every $K_k$ is a normal subgroup of $G$. If $f$ is normal, every $I_k$ is a normal subgroup of $G$.
2. *Once stopped, always stopped.* If $K_n = K_{n+1}$, then $K_m = K_n$ for all $m \ge n$. If $I_n = I_{n+1}$, then $I_m = I_n$ for all $m \ge n$.
3. *The chain conditions stop them.* If $G$ satisfies Max-n, there is $n$ with $K_n = K_{n+1}$. If $G$ satisfies Min-n and $f$ is normal, there is $n$ with $I_n = I_{n+1}$.
4. *What each chain gives.* For every $n \ge 0$:
   - (a) $I_n = I_{2n}$ if and only if $G = I_n K_n$;
   - (b) $K_n = K_{2n}$ if and only if $I_n \cap K_n = 1$.

Parts 1, 2 and 4 use no chain condition, and only the last sentence of part 1 uses that $f$ is normal. In part 3 the hypothesis on $f$ is needed for the images and not for the kernels: Max-n speaks about normal subgroups and kernels are always normal, while Min-n can be applied to the $I_k$ only if they are normal. With Min on all subgroups in place of Min-n, the images of any endomorphism stop; that is how part 2 of [[grp.series.endomorphisms-under-chain-conditions]] was proved.

Part 4 separates the two halves of Fitting's lemma. The descending chain is responsible for "the image and the kernel together give $G$", and the ascending chain for "they meet only in $e$".

<!-- unit: kind=theorem id=grp.series.fitting-lemma check=attacked -->
**Theorem (Fitting's lemma).** Let $G$ be a group that satisfies Max-n and Min-n, and let $f$ be a normal endomorphism of $G$. Then there is an integer $n \ge 0$ such that $\ker f^m = \ker f^n$ and $\operatorname{im} f^m = \operatorname{im} f^n$ for all $m \ge n$. For any such $n$, put

$$H = \operatorname{im} f^n, \qquad K = \ker f^n .$$

1. $G = H \times K$.
2. $f(H) = H$, and the restriction of $f$ to $H$ is an automorphism of $H$. $f(K) \le K$, and the restriction of $f$ to $K$ is nilpotent: its $n$-th power is $0$.
3. $H$ and $K$ do not depend on the choice of $n$: $H = \bigcap_{k \ge 0} \operatorname{im} f^k$ and $K = \bigcup_{k \ge 0} \ker f^k$. Moreover they are the only pair of this kind: if $G = H' \times K'$ with $f(H') \le H'$, $f(K') \le K'$, the restriction of $f$ to $H'$ bijective and the restriction of $f$ to $K'$ nilpotent, then $H' = H$ and $K' = K$.

We call $H$ the *stable image* and $K$ the *stable kernel* of $f$, and $G = H \times K$ the *Fitting decomposition* of $G$ for $f$.

Where each hypothesis is used:

- **Min-n** stops the images, and that gives $G = HK$.
- **Max-n** stops the kernels, and that gives $H \cap K = 1$.
- **Normality of $f$** is used twice. It makes the images $\operatorname{im} f^k$ normal subgroups, without which Min-n says nothing about them. And it makes $H$ a normal subgroup, without which $HK = G$ and $H \cap K = 1$ give a semidirect product and not a direct one (Exercise 8).

Every finite group satisfies both chain conditions, and so does every group with a chief series ([[grp.series.composition-series-iff-chain-conditions]]). None of the three hypotheses can be dropped: see [[grp.series.false-fitting-for-arbitrary-endomorphisms]] and [[grp.series.false-fitting-without-chain-conditions]]. The first power does not always do ([[grp.series.false-image-of-a-normal-endomorphism-is-a-direct-factor]]).

<!-- unit: kind=theorem id=grp.series.fitting-lemma-with-operators check=attacked -->
**Theorem (Fitting's lemma for a group with operators).** Let $W$ be a set and $G$ a group with operator set $W$ ([[grp.series.operator-group]]). Suppose that every ascending sequence and every descending sequence of normal $W$-subgroups of $G$ is eventually constant. Let $f : G \to G$ be a $W$-homomorphism that is also a normal endomorphism of $G$. Then the conclusions of [[grp.series.fitting-lemma]] hold, and the stable image $H$ and the stable kernel $K$ are normal $W$-subgroups of $G$.

With $W$ empty this is Fitting's lemma. The hypothesis can be weaker than Max-n and Min-n, since only normal subgroups invariant under every operator are considered; that is the point of the operator form. A vector space of finite dimension $d \ge 1$ over an infinite field is an abelian group with neither chain condition on subgroups, and with both on subspaces.

<!-- unit: kind=theorem id=grp.series.indecomposable-normal-endomorphisms check=attacked -->
**Theorem (in an indecomposable group a normal endomorphism is nilpotent or an automorphism).** Let $G$ be an indecomposable group ([[grp.series.indecomposable-group]]) that satisfies Max-n and Min-n, and let $f$ be a normal endomorphism of $G$. Then exactly one of the following holds:

- $f$ is nilpotent;
- $f$ is an automorphism of $G$.

So a normal endomorphism of $G$ that is not injective is nilpotent, and so is one that is not surjective.

There is a converse, which needs no chain condition: if $G \ne 1$ is decomposable, say $G = A \times B$ with $A \ne 1$ and $B \ne 1$, then the projection $ab \mapsto a$ is a normal endomorphism of $G$ that is neither nilpotent nor an automorphism ([[grp.series.eg-projections-and-their-sum]]). So for a group $G \ne 1$ with Max-n and Min-n, being indecomposable is the same as having every normal endomorphism nilpotent or bijective.

"Exactly one" uses that an indecomposable group is not $1$. The theorem says nothing about endomorphisms that are not normal ([[grp.series.false-fitting-for-arbitrary-endomorphisms]]), and it fails without either chain condition ([[grp.series.false-fitting-without-chain-conditions]]).

<!-- unit: kind=theorem id=grp.series.sum-of-endomorphisms check=attacked -->
**Theorem (the sum of two endomorphisms).** Let $f$ and $g$ be endomorphisms of a group $G$, and let $s : G \to G$ be the map $s(x) = f(x)\, g(x)$.

1. $s$ is an endomorphism of $G$ if and only if every element of $\operatorname{im} f$ commutes with every element of $\operatorname{im} g$. When this holds we say that *the sum of $f$ and $g$ is defined* and write $f + g$ for $s$. Then $g + f$ is defined as well and $g + f = f + g$.
2. If $f$ and $g$ are normal and $f + g$ is defined, then $f + g$ is normal.
3. Let $h$ be an endomorphism of $G$ and suppose that $f + g$ is defined. Then $h \circ f + h \circ g$ and $f \circ h + g \circ h$ are defined, and

$$h \circ (f + g) = h \circ f + h \circ g, \qquad (f + g) \circ h = f \circ h + g \circ h .$$

The sum is a partial operation. $f + 0$ is always defined and equals $f$. The sum $f + f$ is defined exactly when $\operatorname{im} f$ is abelian, and the sum of the identity with itself is defined only in an abelian group ([[grp.series.false-sum-of-endomorphisms-is-an-endomorphism]]). In an abelian group every sum is defined, and the endomorphisms form a ring under $+$ and $\circ$ (Exercise 10 (a)). The name "sum" comes from that case, where the group is usually written additively and $(f + g)(x) = f(x) + g(x)$.

<!-- unit: kind=theorem id=grp.series.sum-of-nilpotent-normal-endomorphisms check=attacked -->
**Theorem (a sum of nilpotent normal endomorphisms is nilpotent).** Let $G$ be an indecomposable group that satisfies Max-n and Min-n. Let $f$ and $g$ be nilpotent normal endomorphisms of $G$ whose sum is defined. Then $f + g$ is nilpotent.

Read the other way, by the dichotomy of [[grp.series.indecomposable-normal-endomorphisms]]: if $f$ and $g$ are normal endomorphisms of $G$ and $f + g$ is defined and is an automorphism, then $f$ or $g$ is an automorphism. This is the form in which the theorem is used in [[grp.series.krull-remak-schmidt]], where projections add up to the identity.

The hypothesis that $G$ is indecomposable cannot be dropped ([[grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent]]). A sum of two automorphisms can be nilpotent: on $C_2$ the sum $\mathrm{id} + \mathrm{id}$ is $x \mapsto x^2 = e$. A nilpotent normal endomorphism plus a normal automorphism is an automorphism (Exercise 13).

<!-- unit: kind=theorem id=grp.series.fitting-decomposition-of-a-linear-map check=attacked -->
**Theorem (the Fitting decomposition of a linear map).** Let $V$ be a vector space of finite dimension $d$ over a field $F$, and let $T : V \to V$ be a linear map. Then there is an integer $n$ with $0 \le n \le d$ such that $\operatorname{im} T^m = \operatorname{im} T^n$ and $\ker T^m = \ker T^n$ for all $m \ge n$, and for any such $n$

$$V = \operatorname{im} T^n \oplus \ker T^n .$$

Both summands are mapped into themselves by $T$. The restriction of $T$ to $\operatorname{im} T^n$ is invertible, and the restriction of $T$ to $\ker T^n$ is nilpotent. In particular $V = \operatorname{im} T^d \oplus \ker T^d$.

This is [[grp.series.fitting-lemma-with-operators]] for the additive group of $V$ with the scalars as operators. It is not Fitting's lemma for the bare abelian group $V$, which need not satisfy either chain condition.

## Proofs

<!-- unit: kind=proof id=grp.series.normal-endomorphism-properties.proof-conjugate-and-compare of=grp.series.normal-endomorphism-properties check=attacked -->
**Proof of the theorem on what normal endomorphisms preserve.**

*Idea.* Each part moves a conjugation past $f$, which is what the definition allows. Part 3 computes $f(g x g^{-1})$ twice, once as a homomorphism and once as a normal map, and compares.

*Part 1.* For $g, x \in G$, using that $h$ is normal and then that $f$ is normal,

$$(f \circ h)(g x g^{-1}) = f\big(g\, h(x)\, g^{-1}\big) = g\, f(h(x))\, g^{-1} .$$

So $f \circ h$ is normal, and by induction on $k$ so is $f^k$ ($f^0 = \mathrm{id}$ is normal). Let $f$ be normal and bijective; its inverse $f^{-1}$ is a homomorphism. For $g, y \in G$ put $x = f^{-1}(y)$. Then $f(g x g^{-1}) = g f(x) g^{-1} = g y g^{-1}$, and applying $f^{-1}$ to both ends gives $g\, f^{-1}(y)\, g^{-1} = f^{-1}(g y g^{-1})$.

*Part 2.* $f(N)$ is a subgroup, as the image of a subgroup under a homomorphism. Let $y \in f(N)$, say $y = f(x)$ with $x \in N$, and let $g \in G$. Then $g y g^{-1} = g f(x) g^{-1} = f(g x g^{-1})$, and $g x g^{-1} \in N$ because $N$ is normal; so $g y g^{-1} \in f(N)$. For the last sentence take $N = G$ and the normal endomorphism $f^k$ (part 1).

*Part 3.* Let $f$ be any endomorphism and $g, x \in G$. Because $f$ is a homomorphism,

$$f(g x g^{-1}) = f(g)\, f(x)\, f(g)^{-1} .$$

So $f$ is normal if and only if $f(g) f(x) f(g)^{-1} = g f(x) g^{-1}$ for all $g, x$. Multiply this equation on the left by $g^{-1}$ and on the right by $f(g)$: it becomes

$$\big(g^{-1} f(g)\big)\, f(x) = f(x)\, \big(g^{-1} f(g)\big) ,$$

and the steps can be reversed. So $f$ is normal if and only if $g^{-1} f(g)$ commutes with $f(x)$ for all $g$ and $x$, that is, with every element of $\operatorname{im} f$. If $f$ is surjective, $\operatorname{im} f = G$ and $C_G(G) = Z(G)$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]]; [[grp.cosets.normal-subgroup]]; [[grp.cosets.centraliser]]; [[grp.cosets.centre]].
*Packaging.* Direct. Part 3 is [[tech.evaluate-a-product-two-ways]]: the one element $f(g x g^{-1})$ is evaluated by two different rules.

<!-- unit: kind=proof id=grp.series.endomorphism-chains-stabilise.proof-apply-the-chain-conditions-to-kernels-and-images of=grp.series.endomorphism-chains-stabilise check=attacked -->
**Proof of the theorem on the two chains.**

*Idea.* The kernels of the powers increase and the images decrease. Kernels are normal for free and images are normal because $f$ is, so each chain condition on normal subgroups applies to one of the sequences. Part 4 is two short computations, each of which can be run backwards.

*Part 1.* If $f^k(x) = e$ then $f^{k+1}(x) = f(f^k(x)) = f(e) = e$; so $K_k \le K_{k+1}$. And $I_{k+1} = f^k(f(G)) \le f^k(G) = I_k$. Each $K_k$ is the kernel of the homomorphism $f^k$, so it is normal ([[grp.homs.kernel-normal]]). If $f$ is normal, each $I_k$ is normal by part 2 of [[grp.series.normal-endomorphism-properties]].

*Part 2.* Suppose $K_n = K_{n+1}$. We show $K_{m+1} = K_m$ for every $m \ge n$ by induction on $m$; the case $m = n$ is the hypothesis. Let $m > n$ and $x \in K_{m+1}$. Then $f^m(f(x)) = e$, so $f(x) \in K_m = K_{m-1}$ by the induction hypothesis, so $f^{m-1}(f(x)) = e$, that is, $x \in K_m$. Hence $K_{m+1} \le K_m$, and the other inclusion is part 1.

Suppose $I_n = I_{n+1}$. For every $k$ we have $f(I_k) = f(f^k(G)) = I_{k+1}$. So $I_{n+2} = f(I_{n+1}) = f(I_n) = I_{n+1}$, and in the same way $I_{m+1} = I_m$ for every $m \ge n$, by induction on $m$.

*Part 3.* By part 1 the $K_k$ form an ascending sequence of normal subgroups, so under Max-n it is eventually constant; in particular $K_n = K_{n+1}$ for some $n$. If $f$ is normal the $I_k$ form a descending sequence of normal subgroups, so under Min-n there is $n$ with $I_n = I_{n+1}$.

*Part 4 (a).* Suppose $I_n = I_{2n}$ and let $x \in G$. Then $f^n(x) \in I_n = I_{2n}$, so $f^n(x) = f^{2n}(y) = f^n(f^n(y))$ for some $y \in G$. Put $k = f^n(y)^{-1} x$. Then $f^n(k) = f^n(f^n(y))^{-1} f^n(x) = e$, so $k \in K_n$, and $x = f^n(y)\, k \in I_n K_n$. Conversely suppose $G = I_n K_n$ as a set of products. Then $I_n = f^n(G) = \lbrace f^n(a)\, f^n(k) : a \in I_n,\ k \in K_n \rbrace = f^n(I_n) = I_{2n}$, because $f^n(k) = e$ for $k \in K_n$.

*Part 4 (b).* Suppose $K_n = K_{2n}$ and let $z \in I_n \cap K_n$. Write $z = f^n(x)$. Then $f^{2n}(x) = f^n(z) = e$, so $x \in K_{2n} = K_n$, so $z = f^n(x) = e$. Conversely suppose $I_n \cap K_n = 1$ and let $x \in K_{2n}$. Then $f^n(x)$ lies in $I_n$, and in $K_n$ because $f^n(f^n(x)) = e$; so $f^n(x) = e$ and $x \in K_n$. Hence $K_{2n} \le K_n$, and the other inclusion is part 1. $\blacksquare$

*Uses.* [[grp.homs.kernel-normal]]; [[grp.series.normal-endomorphism-properties]], part 2; [[grp.series.chain-conditions]].
*Packaging.* Direct, with two inductions on the exponent in part 2. The move is [[tech.iterate-until-the-chain-stabilises]]. The statements about images are those about kernels with ascending and descending, kernel and image exchanged ([[tech.dualise-the-statement]]); what does not survive the exchange is normality, which kernels have for nothing and images must be given.

The mathematics offers one idea here. It is the idea of Proof A of [[grp.series.endomorphisms-under-chain-conditions]], applied to both sequences at once.

<!-- unit: kind=proof id=grp.series.fitting-lemma.proof-stabilise-then-split of=grp.series.fitting-lemma check=attacked -->
**Proof A of Fitting's lemma: stop both chains, then split.**

*Idea.* Take $n$ beyond the point where both chains have stopped. Then $f^n$ and $f^{2n}$ have the same image, which lets every $x$ be corrected by an element of the image so that it falls into the kernel; and they have the same kernel, which makes $f^n$ injective on its own image.

*The integer $n$.* Keep the notation $K_k = \ker f^k$, $I_k = \operatorname{im} f^k$. By part 3 of [[grp.series.endomorphism-chains-stabilise]], Max-n gives $n_1$ with $K_{n_1} = K_{n_1 + 1}$, and Min-n together with the normality of $f$ gives $n_2$ with $I_{n_2} = I_{n_2+1}$. Let $n = \max(n_1, n_2)$. By part 2 of that theorem, $K_m = K_n$ and $I_m = I_n$ for all $m \ge n$. From now on $n$ is any integer with this property, $H = I_n$ and $K = K_n$.

*Part 1.* Since $I_{2n} = I_n$, part 4 (a) of the theorem on the two chains gives $G = HK$. Since $K_{2n} = K_n$, part 4 (b) gives $H \cap K = 1$. $K$ is normal as a kernel, and $H$ is normal because $f^n$ is a normal endomorphism (parts 1 and 2 of [[grp.series.normal-endomorphism-properties]]). Two normal subgroups with $HK = G$ and $H \cap K = 1$: so $G = H \times K$ ([[grp.products.internal-direct-product]]).

*Part 2.* $f(H) = f(I_n) = I_{n+1} = I_n = H$. So $f$ restricts to a surjective homomorphism $H \to H$. Its kernel is $H \cap \ker f \le H \cap K = 1$, because $\ker f = K_1 \le K_n$ if $n \ge 1$, and if $n = 0$ then $K = 1$ and $\ker f = K_1 = K_0 = 1$. So the restriction is bijective, an automorphism of $H$. If $x \in K$ then $f^n(f(x)) = f(f^n(x)) = e$, so $f(x) \in K$; and $f^n(x) = e$ for every $x \in K$, which says that the $n$-th power of the restriction of $f$ to $K$ is $0$. (If $n = 0$ then $K = 1$, and its only endomorphism is nilpotent.)

*Part 3.* The sequence $I_k$ is descending and constant from $k = n$ on, so $\bigcap_k I_k = I_n = H$; the sequence $K_k$ is ascending and constant from $n$ on, so $\bigcup_k K_k = K_n = K$. Neither expression mentions $n$.

Now let $G = H' \times K'$ be as in the statement. The restriction of $f$ to $K'$ is nilpotent, so there is $m$ with $f^m(x) = e$ for all $x \in K'$; hence $K' \le K_m \le K$. The restriction of $f$ to $H'$ is a bijection of $H'$, so $H' = f^n(H') \le I_n = H$. Let $h \in H$ and write $h = h'k'$ with $h' \in H'$, $k' \in K'$. Then $k' = h'^{-1} h$ lies in $K' \le K$ and in $H$, because $h' \in H' \le H$; so $k' \in H \cap K = 1$ and $h = h' \in H'$. So $H = H'$. In the same way, for $k \in K$ written as $k = h'k'$, the element $h' = k k'^{-1}$ lies in $H' \le H$ and in $K$, so $h' = e$ and $k \in K'$. So $K = K'$. $\blacksquare$

*Uses.* [[grp.series.endomorphism-chains-stabilise]]; [[grp.series.normal-endomorphism-properties]]; [[grp.products.internal-direct-product]]; [[grp.series.chain-conditions]].
*Packaging.* Direct. [[tech.iterate-until-the-chain-stabilises]] finds $n$; [[tech.recognise-a-product-from-inside]] concludes.

<!-- unit: kind=proof id=grp.series.fitting-lemma.proof-count-orders-in-a-finite-group of=grp.series.fitting-lemma check=attacked -->
**Proof B of part 1 of Fitting's lemma, for a finite group: count.**

*Idea.* In a finite group only the images need to be followed. Once $f^n$ maps its image onto itself, it is injective there because the image is a finite set; and then the orders of the image and the kernel multiply to $|G|$, which leaves no room for their product to be smaller than $G$.

Let $G$ be finite and $f$ a normal endomorphism. The orders $|I_0| \ge |I_1| \ge \cdots$ are positive integers, so there is $n$ with $|I_n| = |I_{n+1}|$; since $I_{n+1} \le I_n$, this gives $I_n = I_{n+1}$, and then $I_{2n} = I_n$ by part 2 of [[grp.series.endomorphism-chains-stabilise]]. Put $H = I_n$ and $K = K_n$.

The map $f^n$ sends $H = I_n$ onto $f^n(I_n) = I_{2n} = H$. A surjective map from a finite set to itself is injective. So the restriction of $f^n$ to $H$ is injective, which says $H \cap K = 1$.

By the first isomorphism theorem applied to $f^n$ ([[grp.homs.first-isomorphism]]), $G/K \cong H$, so $|G| = |K|\,|H|$ by Lagrange's theorem ([[grp.cosets.lagrange]]). By the product formula ([[grp.cosets.product-formula]]),

$$|HK| = \frac{|H|\,|K|}{|H \cap K|} = |H|\,|K| = |G| ,$$

so $HK = G$. Finally $K$ is normal as a kernel and $H$ is normal because $f^n$ is a normal endomorphism. So $G = H \times K$. $\blacksquare$

*Uses.* [[grp.series.endomorphism-chains-stabilise]], parts 1 and 2; [[grp.series.normal-endomorphism-properties]]; [[grp.homs.first-isomorphism]]; [[grp.cosets.lagrange]]; [[grp.cosets.product-formula]]; [[grp.products.internal-direct-product]].
*Packaging.* Direct, by counting: [[tech.compare-sizes-to-force-equality]], twice (a surjection of a finite set to itself is a bijection; a subset with $|G|$ elements is $G$).

**Comparing the two.** These are two ideas. Proof A follows both chains and uses each for one half of the conclusion; nothing in it is counted, so it works for infinite groups and, word for word, for groups with operators. Proof B follows the images only and gets both halves from them: the trivial intersection from finiteness of the set $H$, and the product from an equality of orders. It never mentions that the kernels stop, although they do (in a finite group $|K_k| = |G| / |I_k|$, so the two sequences stop at the same step). Proof B shows what Proof A hides, that for a finite group one chain is enough; Proof A shows what Proof B hides, which half of the conclusion each chain condition pays for. Both use the normality of $f$ at the same place, to make $H$ normal. Proof B covers part 1 only; parts 2 and 3 are proved as in Proof A.

<!-- unit: kind=proof id=grp.series.fitting-lemma-with-operators.proof-kernels-and-images-are-admissible of=grp.series.fitting-lemma-with-operators check=attacked -->
**Proof of the operator form.**

*Idea.* The kernels and the images of the powers of a $W$-homomorphism are $W$-subgroups. So the two sequences consist of normal $W$-subgroups, the hypothesis stops them, and from there on Proof A does not mention the chain conditions again.

Let $w \in W$ and $k \ge 0$. The map $f^k$ is a $W$-homomorphism: $f^k(w(x)) = w(f^k(x))$, by applying $f(w(x)) = w(f(x))$ $k$ times. If $x \in K_k$ then $f^k(w(x)) = w(f^k(x)) = w(e) = e$, so $w(x) \in K_k$. If $y = f^k(x) \in I_k$ then $w(y) = f^k(w(x)) \in I_k$. So $K_k$ and $I_k$ are $W$-subgroups. They are normal subgroups by part 1 of [[grp.series.endomorphism-chains-stabilise]], since $f$ is a normal endomorphism. By hypothesis the ascending sequence $K_k$ and the descending sequence $I_k$ of normal $W$-subgroups are eventually constant, so there is $n$ with $K_m = K_n$ and $I_m = I_n$ for all $m \ge n$. The three parts of Proof A now apply as written, since after the choice of $n$ that proof uses only parts 2 and 4 of the theorem on the two chains and the normality of $f$. The subgroups $H = I_n$ and $K = K_n$ are normal $W$-subgroups by what was just shown. $\blacksquare$

*Uses.* [[grp.series.operator-group]]; [[grp.series.endomorphism-chains-stabilise]]; [[grp.series.fitting-lemma.proof-stabilise-then-split]].
*Packaging.* Direct; the earlier proof is reread with "normal $W$-subgroup" for "normal subgroup" ([[tech.carry-over-by-analogy]]).

<!-- unit: kind=proof id=grp.series.indecomposable-normal-endomorphisms.proof-one-factor-must-be-trivial of=grp.series.indecomposable-normal-endomorphisms check=attacked -->
**Proof of the dichotomy.**

*Idea.* An indecomposable group cannot be a direct product of two subgroups both different from $1$. So in its Fitting decomposition the stable image or the stable kernel is $1$.

By [[grp.series.fitting-lemma]] there is $n$ with $G = H \times K$, where $H = \operatorname{im} f^n$ and $K = \ker f^n$. Since $G$ is indecomposable, $H = 1$ or $K = 1$.

If $H = 1$, then $f^n(x) = e$ for all $x$. Here $n \ge 1$, because $\operatorname{im} f^0 = G \ne 1$. So $f$ is nilpotent.

If $K = 1$, then $H = HK = G$, and by part 2 of Fitting's lemma the restriction of $f$ to $H = G$ is an automorphism. So $f$ is an automorphism of $G$.

Not both: $G \ne 1$, and a nilpotent endomorphism of a group other than $1$ is not injective (remark 4 of [[grp.series.normal-endomorphism]]).

For the two consequences: a normal endomorphism that is not injective, or not surjective, is not an automorphism, so it is nilpotent. $\blacksquare$

*Uses.* [[grp.series.fitting-lemma]]; [[grp.series.indecomposable-group]].
*Packaging.* Direct, by two cases. The mathematics offers one idea here: the statement is Fitting's lemma read in a group that has no decompositions.

<!-- unit: kind=proof id=grp.series.sum-of-endomorphisms.proof-expand-the-product of=grp.series.sum-of-endomorphisms check=attacked -->
**Proof of the theorem on sums.**

*Idea.* Write out $s(xy)$ and $s(x)s(y)$. They differ by the order of two middle factors, $f(y)$ and $g(x)$.

*Part 1.* For $x, y \in G$, since $f$ and $g$ are homomorphisms,

$$s(xy) = f(x)\, f(y)\, g(x)\, g(y), \qquad s(x)\, s(y) = f(x)\, g(x)\, f(y)\, g(y) .$$

Cancelling $f(x)$ on the left and $g(y)$ on the right, $s(xy) = s(x)s(y)$ if and only if $f(y)\, g(x) = g(x)\, f(y)$. So $s$ is a homomorphism if and only if this holds for all $x, y \in G$, which says that every element of $\operatorname{im} f$ commutes with every element of $\operatorname{im} g$. The condition is symmetric in $f$ and $g$, so $g + f$ is then defined too, and $(g + f)(x) = g(x) f(x) = f(x) g(x) = (f + g)(x)$.

*Part 2.* For $a, x \in G$, using that $f$ and $g$ are normal,

$$(f + g)(a x a^{-1}) = a f(x) a^{-1} \cdot a g(x) a^{-1} = a\, f(x) g(x)\, a^{-1} = a\, (f+g)(x)\, a^{-1} .$$

*Part 3.* The images of $h \circ f$ and $h \circ g$ are $h(\operatorname{im} f)$ and $h(\operatorname{im} g)$; if $u \in \operatorname{im} f$ and $v \in \operatorname{im} g$ then $uv = vu$, so $h(u)h(v) = h(v)h(u)$. So $h \circ f + h \circ g$ is defined, and for $x \in G$

$$\big(h \circ (f + g)\big)(x) = h\big(f(x) g(x)\big) = h(f(x))\, h(g(x)) = (h \circ f + h \circ g)(x) .$$

The images of $f \circ h$ and $g \circ h$ are contained in $\operatorname{im} f$ and $\operatorname{im} g$, so $f \circ h + g \circ h$ is defined, and $\big((f+g) \circ h\big)(x) = f(h(x))\, g(h(x)) = (f \circ h + g \circ h)(x)$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]].
*Packaging.* Direct: [[tech.evaluate-a-product-two-ways]]. The first equation of part 3 uses that $h$ is a homomorphism; the second does not use anything about $h$ beyond its being a map into $G$ composed on the right.

<!-- unit: kind=proof id=grp.series.sum-of-nilpotent-normal-endomorphisms.proof-commuting-nilpotents-and-the-binomial-theorem of=grp.series.sum-of-nilpotent-normal-endomorphisms check=attacked -->
**Proof A of the theorem on sums of nilpotents: commuting nilpotents and the expansion of a power.**

*Idea.* If $f + g$ were an automorphism $h$, dividing by $h$ would give two normal endomorphisms $a$ and $b$ with $a + b = \mathrm{id}$. They are nilpotent by the dichotomy, and they commute. Expanding $\mathrm{id} = (a + b)^m$ as in the binomial theorem, every term contains a high power of $a$ or of $b$ and vanishes; so the identity would be $0$.

*Set-up, shared with Proof B.* By part 2 of [[grp.series.sum-of-endomorphisms]], $h = f + g$ is a normal endomorphism of $G$. By [[grp.series.indecomposable-normal-endomorphisms]] it is nilpotent or an automorphism. Suppose, for a contradiction, that $h$ is an automorphism. Then $h^{-1}$ is a normal automorphism (part 1 of [[grp.series.normal-endomorphism-properties]]). Put

$$a = f \circ h^{-1}, \qquad b = g \circ h^{-1} .$$

These are normal endomorphisms, as composites of normal ones. By part 3 of the theorem on sums, $a + b$ is defined and $a + b = (f + g) \circ h^{-1} = h \circ h^{-1} = \mathrm{id}$. That is,

$$x = a(x)\, b(x) \qquad \text{for all } x \in G. \qquad (1)$$

*$a$ and $b$ are nilpotent.* This does not follow from $f^r = 0$ by taking powers, because $(f \circ h^{-1})^r$ is not $f^r \circ h^{-r}$ unless $f$ and $h$ commute. It follows from the dichotomy. Since $f$ is nilpotent and $G \ne 1$, $f$ is not injective (remark 4 of [[grp.series.normal-endomorphism]]): there is $x \ne e$ with $f(x) = e$. Then $h(x) \ne e$ and $a(h(x)) = f(x) = e$, so $a$ is not injective. A normal endomorphism of $G$ that is not injective is nilpotent. The same argument applies to $b$. Choose $r, t \ge 1$ with $a^r = 0$ and $b^t = 0$.

*$a$ and $b$ commute.* By part 3 of the theorem on sums, applied with $h$ replaced by $a$,

$$a = a \circ (a + b) = a \circ a + a \circ b, \qquad a = (a + b) \circ a = a \circ a + b \circ a .$$

So for every $x$ we have $a(a(x)) \cdot a(b(x)) = a(x) = a(a(x)) \cdot b(a(x))$, and cancelling $a(a(x))$ gives $a(b(x)) = b(a(x))$. So $a \circ b = b \circ a$.

*Expanding.* For $m \ge 1$ let $W_m$ be the set of the $2^m$ sequences $(c_1, \dots, c_m)$ with each $c_i \in \lbrace a, b \rbrace$, and for such a sequence $w$ write $w(x) = c_1(c_2(\cdots c_m(x) \cdots))$. We claim that for every $m \ge 1$ and every $x \in G$, the element $x$ is the product, in a suitable order, of the $2^m$ elements $w(x)$, $w \in W_m$. For $m = 1$ this is (1). Suppose it holds for $m$: $x = w_1(x)\, w_2(x) \cdots w_{2^m}(x)$ for an ordering $w_1, \dots, w_{2^m}$ of $W_m$. Each $w_j$ is a composite of homomorphisms, so applying it to (1) gives $w_j(x) = w_j(a(x))\, w_j(b(x))$. Substituting,

$$x = w_1(a(x))\, w_1(b(x))\; w_2(a(x))\, w_2(b(x)) \cdots w_{2^m}(a(x))\, w_{2^m}(b(x)) ,$$

and the factors are the elements $w'(x)$ for the $2^{m+1}$ sequences $w' \in W_{m+1}$, each once: $w_j(a(x))$ is $w'(x)$ for the sequence $w_j$ followed by $a$, and $w_j(b(x))$ for $w_j$ followed by $b$. This proves the claim.

Now take $m = r + t - 1$. Let $w \in W_m$ have $i$ entries equal to $a$ and $m - i$ equal to $b$. Because $a \circ b = b \circ a$, the composite does not depend on the order of the entries: $w(x) = a^i(b^{m-i}(x))$. Either $i \ge r$, and then $a^i = a^{i - r} \circ a^r = 0$; or $i \le r - 1$, and then $m - i \ge t$, so $b^{m-i}(x) = e$ and $w(x) = a^i(e) = e$. In both cases $w(x) = e$. By the claim, $x$ is a product of elements all equal to $e$. So $x = e$ for every $x \in G$, that is, $G = 1$. This contradicts the fact that an indecomposable group is not $1$.

So $h$ is not an automorphism, and by the dichotomy $h = f + g$ is nilpotent. $\blacksquare$

*Uses.* [[grp.series.indecomposable-normal-endomorphisms]]; [[grp.series.sum-of-endomorphisms]]; [[grp.series.normal-endomorphism-properties]], part 1.
*Packaging.* Contradiction. The expansion is the binomial theorem without its coefficients: the number of sequences in $W_m$ with $i$ entries $a$ is $\binom{m}{i}$, so the claim says "$\mathrm{id} = \sum_i \binom{m}{i} a^i b^{m-i}$", but the proof needs only that every term vanishes, and so never has to ask whether a repeated term such as $a \circ b + a \circ b$ is a defined sum. The move is the proposed [[tech.expand-a-power-of-a-sum-of-commuting-nilpotents]].

<!-- unit: kind=proof id=grp.series.sum-of-nilpotent-normal-endomorphisms.proof-kernel-of-one-summand-is-fixed-by-the-other of=grp.series.sum-of-nilpotent-normal-endomorphisms check=attacked -->
**Proof B of the theorem on sums of nilpotents: the kernel of $b$ is fixed by $a$.**

*Idea.* If $a + b = \mathrm{id}$, an element killed by $b$ is fixed by $a$. A nilpotent map fixes only $e$. So $b$ is injective, and then it cannot be nilpotent.

Suppose, for a contradiction, that $h = f + g$ is an automorphism, and define $a$ and $b$ as in the set-up of Proof A. As shown there, $a$ and $b$ are nilpotent normal endomorphisms and $x = a(x)\, b(x)$ for all $x \in G$.

Let $x \in \ker b$. Then $x = a(x)\, b(x) = a(x)$. Applying $a$ repeatedly, $x = a(x) = a^2(x) = \cdots = a^r(x) = e$, where $a^r = 0$. So $\ker b = 1$ and $b$ is injective. But $b$ is nilpotent and $G \ne 1$, so $b$ is not injective (remark 4 of [[grp.series.normal-endomorphism]]). This is a contradiction. So $h$ is not an automorphism, and by [[grp.series.indecomposable-normal-endomorphisms]] it is nilpotent. $\blacksquare$

*Uses.* [[grp.series.indecomposable-normal-endomorphisms]]; [[grp.series.sum-of-endomorphisms]]; [[grp.series.normal-endomorphism-properties]], part 1.
*Packaging.* Contradiction.

**Comparing the two.** Both proofs divide by $h$ and both need the dichotomy three times: for $h$, and to see that $a$ and $b$ are nilpotent. After that they differ. Proof A uses both nilpotencies and the fact that $a$ and $b$ commute, and it is the argument that shows, in any ring, that the sum of two commuting nilpotent elements is nilpotent. Proof B uses that $a$ is nilpotent and that $b$ is not injective, and nothing about commuting; it is the argument that shows that $1 - a$ is invertible when $a$ is nilpotent. Proof B is shorter and proves more along the way: for any two endomorphisms of any group with $a + b = \mathrm{id}$ and $a$ nilpotent, $b$ is injective. Proof A is the one that a reader who knows rings will recognise. Neither removes the hypothesis that $G$ is indecomposable, which enters through the dichotomy; in $V_4$ the theorem fails.

<!-- unit: kind=proof id=grp.series.fitting-decomposition-of-a-linear-map.proof-vector-space-as-an-operator-group of=grp.series.fitting-decomposition-of-a-linear-map check=attacked -->
**Proof A of the theorem on linear maps: a vector space is a group with operators.**

*Idea.* Let the scalars act on the additive group of $V$. Then the admissible subgroups are the subspaces, a linear map is an operator endomorphism, and finite dimension gives both chain conditions. The operator form of Fitting's lemma does the rest.

Take $W = F$, each $\lambda \in F$ acting on the abelian group $(V, +)$ by $v \mapsto \lambda v$. By part 6 of [[grp.series.special-cases-of-operators]], the $W$-subgroups of $V$ are the subspaces and the $W$-homomorphisms $V \to V$ are the linear maps. Every subgroup of an abelian group is normal, so the normal $W$-subgroups are the subspaces too. If $U_1 < U_2$ are subspaces then $\dim U_1 < \dim U_2$, and dimensions are integers between $0$ and $d$; so a strictly ascending or strictly descending sequence of subspaces has at most $d + 1$ terms, and every monotone sequence of subspaces is eventually constant. The map $T$ is a $W$-homomorphism, and it is a normal endomorphism because $V$ is abelian.

So [[grp.series.fitting-lemma-with-operators]] applies: there is $n$ with $\operatorname{im} T^m = \operatorname{im} T^n$ and $\ker T^m = \ker T^n$ for $m \ge n$, and for each such $n$ the group $V$ is the internal direct product of the subspaces $H = \operatorname{im} T^n$ and $K = \ker T^n$. For subspaces of $V$ this says $H + K = V$ and $H \cap K = 0$, which is $V = H \oplus K$. By part 2 of Fitting's lemma $T(H) = H$ and $T$ is a bijection of $H$; a bijective linear map is invertible. And $T(K) \le K$ with $T^n = 0$ on $K$.

For the bound on $n$: take $n$ least with $\ker T^n = \ker T^{n+1}$. Since $n$ is least, $\ker T^j \ne \ker T^{j+1}$ for every $j < n$, so the subspaces $\ker T^0 < \ker T^1 < \cdots < \ker T^n$ are strictly increasing; their dimensions are $n + 1$ different integers between $0$ and $d$, and $n \le d$. By part 2 of [[grp.series.endomorphism-chains-stabilise]] the kernels are constant from $n$ on. The images stop at the same step, because $\dim \operatorname{im} T^k = d - \dim \ker T^k$ and $\operatorname{im} T^{k+1} \le \operatorname{im} T^k$. $\blacksquare$

*Uses.* [[grp.series.fitting-lemma-with-operators]]; [[grp.series.special-cases-of-operators]], part 6; [[grp.series.endomorphism-chains-stabilise]], part 2. The last paragraph uses the rank–nullity formula $\dim \operatorname{im} S + \dim \ker S = \dim V$ for a linear map $S$ of $V$, from linear algebra.
*Packaging.* Direct, by specialising a theorem: [[tech.carry-over-by-analogy]], run in the direction from groups to vector spaces.

<!-- unit: kind=proof id=grp.series.fitting-decomposition-of-a-linear-map.proof-ranks-of-powers-stabilise of=grp.series.fitting-decomposition-of-a-linear-map check=attacked -->
**Proof B of the theorem on linear maps: the ranks of the powers stop falling.**

*Idea.* The ranks of $T^0, T^1, T^2, \dots$ are a non-increasing sequence of integers between $0$ and $d$. At the step where the rank stops falling, $T^n$ maps its image onto itself, so it is injective there by a count of dimensions; and the dimensions of the image and the kernel add up to $d$.

Let $\rho_k = \dim \operatorname{im} T^k$. Since $\operatorname{im} T^{k+1} \le \operatorname{im} T^k$, we have $d = \rho_0 \ge \rho_1 \ge \cdots \ge 0$. The $d + 2$ integers $\rho_0, \dots, \rho_{d+1}$ lie between $0$ and $d$, so they are not all different: there is $n \le d$ with $\rho_n = \rho_{n+1}$. A subspace of the same finite dimension as a space containing it is that space, so $\operatorname{im} T^{n+1} = \operatorname{im} T^n$, and then $\operatorname{im} T^m = \operatorname{im} T^n$ for all $m \ge n$ by part 2 of [[grp.series.endomorphism-chains-stabilise]]. Put $H = \operatorname{im} T^n$ and $K = \ker T^n$.

Let $S : H \to H$ be the restriction of $T^n$. It is onto, because $T^n(H) = \operatorname{im} T^{2n} = H$. By the rank–nullity formula for $S$, $\dim \ker S = \dim H - \dim H = 0$. So $H \cap K = \ker S = 0$. By the rank–nullity formula for $T^n$ on $V$, $\dim H + \dim K = d$. Hence

$$\dim (H + K) = \dim H + \dim K - \dim (H \cap K) = d ,$$

so $H + K = V$, and $V = H \oplus K$. The restriction of $T$ to $H$ maps $H$ onto $\operatorname{im} T^{n+1} = H$, so it is invertible, again by rank–nullity. If $v \in K$ then $T^n(Tv) = T(T^n v) = 0$, so $T(K) \le K$, and $T^n$ is $0$ on $K$. Finally the kernels are constant from $n$ on as well, because $\dim \ker T^m = d - \rho_m$ and $\ker T^n \le \ker T^m$ for $m \ge n$. $\blacksquare$

*Uses.* The rank–nullity formula and the dimension formula for a sum of two subspaces, from linear algebra; [[grp.series.endomorphism-chains-stabilise]], part 2.
*Packaging.* Direct, by counting dimensions.

**Comparing the two.** Proof A is Proof A of Fitting's lemma, and Proof B is Proof B of Fitting's lemma with dimension in place of order: "a surjective linear map of a finite-dimensional space to itself is injective" stands where "a surjective map of a finite set to itself is injective" stood, and the dimension formula for $H + K$ where the product formula for $|HK|$ stood. So the two pairs of proofs are the same two ideas. Proof B needs nothing from this lesson beyond the remark that a stopped chain stays stopped, and is the proof a linear algebra course would give. Proof A shows that the theorem is not a fact about matrices: the same statement holds for any module with both chain conditions on submodules, by the same proof.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-power-maps-on-cyclic-groups check=attacked,script -->
**Example (the map $x \mapsto x^k$ on $C_n$).** Let $C_n = \langle g \rangle$ and $f(x) = x^k$ with $k \ge 0$. It is an endomorphism because $C_n$ is abelian, and it is normal for the same reason. Split $n$ as

$$n = n_1 n_2, \qquad n_2 = \text{the largest divisor of } n \text{ that is coprime to } k ,$$

so that $n_1$ is the product of the prime powers $p^a$ exactly dividing $n$ for the primes $p$ that divide $k$ (and $n_1 = n$ if $k = 0$). Then the stable kernel of $f$ is the subgroup of order $n_1$, the stable image is the subgroup of order $n_2$, and the least $n_0$ that serves in Fitting's lemma is the least $m \ge 0$ with $n_1$ dividing $k^m$.

The reason: $f^m(x) = x^{k^m}$, so $\ker f^m$ is the set of solutions of $x^{k^m} = e$, which in a cyclic group of order $n$ is the subgroup of order $\gcd(k^m, n)$ ([[grp.foundations.subgroups-of-cyclic]]), and $\operatorname{im} f^m$ has order $n / \gcd(k^m, n)$. Now $\gcd(k^m, n)$ divides $n_1$ for every $m$, because $k^m$ is coprime to $n_2$; and it equals $n_1$ as soon as $n_1$ divides $k^m$, which happens for large $m$ because every prime factor of $n_1$ divides $k$.

| $n$ | $k$ | least $n_0$ | order of the stable image | order of the stable kernel |
|---|---|---|---|---|
| $12$ | $2$ | $2$ | $3$ | $4$ |
| $12$ | $3$ | $1$ | $4$ | $3$ |
| $12$ | $6$ | $2$ | $1$ | $12$ |
| $12$ | $5$ | $0$ | $12$ | $1$ |
| $8$ | $2$ | $3$ | $1$ | $8$ |
| $18$ | $3$ | $2$ | $2$ | $9$ |
| $20$ | $4$ | $1$ | $5$ | $4$ |
| $24$ | $6$ | $3$ | $1$ | $24$ |

The first row is Case 2 of the pair. The second row is the map $x \mapsto x^3$ on $C_{12} = C_4 \times C_3$: it is an automorphism of the factor of order $4$ and sends the factor of order $3$ to $e$ in one step. In the rows with stable image of order $1$ the map is nilpotent, and in the row $k = 5$ it is an automorphism. The script confirms the table, and the rule for all $n \le 40$ and $0 \le k \le n$.

<!-- unit: kind=example id=grp.series.eg-normal-endomorphisms-of-small-groups check=attacked,script -->
**Example (how many endomorphisms are normal).** Counted by the script, by trying every assignment of images to generators:

| group | endomorphisms | normal endomorphisms |
|---|---|---|
| $V_4$ | $16$ | $16$ |
| $S_3$ | $10$ | $2$ |
| $D_4$ | $36$ | $8$ |
| $Q_8$ | $28$ | $8$ |

In $V_4$ every endomorphism is normal, as in every abelian group. In $S_3$ the only normal endomorphisms are $0$ and $\mathrm{id}$; the same is true of $D_5$, $A_4$ and $S_4$. In $D_4$ and in $Q_8$, write $Z$ for the centre, of order $2$. There are four homomorphisms $z : G \to Z$, and the eight normal endomorphisms are the four maps $x \mapsto z(x)$, which are nilpotent, and the four maps $x \mapsto x\, z(x)$, which are automorphisms. Exercise 5 derives all of this by hand, and Exercise 15 explains why no other shape can occur.

All four groups except $V_4$ are indecomposable, and in each of them every normal endomorphism is nilpotent or an automorphism, as the dichotomy says. Among the $16$ endomorphisms of $V_4$ there are six that are neither (Exercise 16).

<!-- unit: kind=example id=grp.series.eg-central-homomorphism-added-to-the-identity check=attacked,script -->
**Example (a homomorphism to the centre, and the identity plus it).** Let $z : G \to Z(G)$ be a homomorphism. Regarded as an endomorphism of $G$, it is normal: $z(g x g^{-1}) = z(g) z(x) z(g)^{-1} = z(x)$ because $Z(G)$ is abelian, and $g\, z(x)\, g^{-1} = z(x)$ because $z(x)$ is central.

The image of $z$ is central, so it commutes with the image of $\mathrm{id}$, and the sum $\mathrm{id} + z$ is defined: it is the map

$$x \mapsto x\, z(x) .$$

By part 2 of [[grp.series.sum-of-endomorphisms]] it is a normal endomorphism. Its kernel is $\lbrace x : z(x) = x^{-1} \rbrace$, which lies in $Z(G)$. It need not be injective: for $G = C_2$ and $z = \mathrm{id}$ it is $x \mapsto x^2$, which is $0$. In $D_4$, let $z$ be the homomorphism with kernel $\langle r \rangle$ and $z(s) = r^2$. Then $\mathrm{id} + z$ fixes $r$ and sends $s \mapsto s r^2$; it is a normal automorphism, and it is not the identity.

Conversely every normal automorphism has the form $\mathrm{id} + z$ (Exercise 4). The automorphisms of this form are the *central automorphisms* of [[grp.series.central-automorphism]], and they are what relates two direct decompositions of the same group in [[grp.series.remak-decompositions-and-central-automorphisms]].

<!-- unit: kind=example id=grp.series.eg-projections-and-their-sum check=attacked,script -->
**Example (the two projections of a direct product).** Let $G = A \times B$ and let $\pi_A : ab \mapsto a$ and $\pi_B : ab \mapsto b$ be the projections ($a \in A$, $b \in B$). By part 1 of [[grp.series.direct-factors-and-idempotents]] they are normal endomorphisms with $\pi_A \circ \pi_A = \pi_A$ and $\pi_B \circ \pi_B = \pi_B$. Their images $A$ and $B$ commute elementwise, so the sum is defined, and

$$\pi_A + \pi_B = \mathrm{id}, \qquad \pi_A \circ \pi_B = \pi_B \circ \pi_A = 0 ,$$

since $(\pi_A + \pi_B)(ab) = ab$ and $\pi_A(b) = e$, $\pi_B(a) = e$.

Suppose $A \ne 1$ and $B \ne 1$. Then $\pi_A$ is not injective, since it kills $B$, and it is not nilpotent, since $\pi_A^m = \pi_A \ne 0$ for every $m \ge 1$. So $\pi_A$ is a normal endomorphism that is neither nilpotent nor an automorphism: this is the converse in [[grp.series.indecomposable-normal-endomorphisms]]. The Fitting decomposition of $G$ for $\pi_A$ is $A \times B$ itself, with $n = 1$. And $\pi_A + \pi_B = \mathrm{id}$ is a sum of two normal endomorphisms, neither an automorphism, that is an automorphism: the theorem on sums of nilpotents has no analogue for "not an automorphism" in a decomposable group. The script checks all of this for $S_3 \times C_2$.

<!-- unit: kind=example id=grp.series.eg-fitting-factor-that-is-a-twisted-copy-of-s3 check=attacked,script -->
**Example (a stable image that is not the factor one expects).** Let $G = S_3 \times C_4$ with $C_4 = \langle c \rangle$, and let $\varepsilon : S_3 \to \lbrace 0, 1 \rbrace$ be $0$ on even permutations and $1$ on odd ones. Define

$$\varphi(\sigma, c^j) = \big(\sigma,\ c^{\,2j + 2\varepsilon(\sigma)}\big) .$$

This is $\pi + z$, where $\pi(\sigma, c^j) = (\sigma, e)$ is the projection onto $S_3 \times 1$ and $z(\sigma, c^j) = (e, c^{2j + 2\varepsilon(\sigma)})$ is a homomorphism from $G$ to its centre $1 \times C_4$ (it is a homomorphism because $\varepsilon(\sigma\tau) \equiv \varepsilon(\sigma) + \varepsilon(\tau) \pmod 2$ and $c^4 = e$). Both are normal endomorphisms and the image of $z$ is central, so $\varphi$ is a normal endomorphism.

- $\operatorname{im} \varphi = S_3 \times \langle c^2 \rangle$, of order $12$, and $\ker \varphi = 1 \times \langle c^2 \rangle$, of order $2$. The kernel lies in the image.
- $\varphi^2(\sigma, c^j) = \varphi\big(\sigma, c^{2j + 2\varepsilon(\sigma)}\big) = \big(\sigma, c^{4j + 4\varepsilon(\sigma) + 2\varepsilon(\sigma)}\big) = \big(\sigma, c^{2\varepsilon(\sigma)}\big)$, and $\varphi^3 = \varphi^2$.
- So $n = 2$, the stable kernel is $K = 1 \times C_4$, and the stable image is

$$H = \lbrace (\sigma, c^{2\varepsilon(\sigma)}) : \sigma \in S_3 \rbrace .$$

$H$ is a subgroup of order $6$ isomorphic to $S_3$, and $G = H \times K$. But $H$ is not the subgroup $S_3 \times 1$: the odd permutations appear in $H$ with second coordinate $c^2$. So $G$ has two direct decompositions with the same second factor, $G = (S_3 \times 1) \times K = H \times K$, and Fitting's lemma for this $\varphi$ finds the less visible one. On $H$ the map $\varphi$ is the identity; on $K$ it is $c \mapsto c^2 \mapsto e$. That a direct factor is not determined as a subgroup by its complement is taken up in [[grp.series.krull-remak-schmidt]].

<!-- unit: kind=example id=grp.series.eg-fitting-decomposition-of-two-matrices check=attacked,script -->
**Example (two matrices).** Over $\mathbb{R}$, let

$$A = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad N = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix} .$$

For $A$: the image is the plane spanned by $e_1, e_2$ and the kernel is the line spanned by $e_3$, and $A^2$ has the same image and kernel. So $n = 1$ and $\mathbb{R}^3 = (\mathbb{R}e_1 + \mathbb{R}e_2) \oplus \mathbb{R}e_3$. On the plane $A$ is invertible, although it is not diagonalisable there. For $N$: $N e_1 = 0$, $N e_2 = e_1$, $N e_3 = e_2$, so the ranks of $N^0, N^1, N^2, N^3$ are $3, 2, 1, 0$. So $n = 3 = d$, the stable image is $0$ and the stable kernel is $\mathbb{R}^3$: the bound $n \le d$ in [[grp.series.fitting-decomposition-of-a-linear-map]] is attained.

The matrix $T$ of the pair lies between the two: $n = 2$, with a stable image of dimension $1$. In terms of eigenvalues, when the characteristic polynomial splits, the stable kernel is the generalised eigenspace for the eigenvalue $0$ and the stable image is the sum of the generalised eigenspaces for the other eigenvalues. The Fitting decomposition is the coarsest part of the Jordan decomposition: it separates the eigenvalue $0$ from the rest and does nothing more. The sentence on eigenvalues is quoted from linear algebra and is not used elsewhere in the lesson.

<!-- unit: kind=example id=grp.series.eg-retraction-of-s3 check=attacked,script -->
**Non-example (an endomorphism of $S_3$ that is not normal).** Let $t = (1\,2)$ and define $\rho : S_3 \to S_3$ by $\rho(\sigma) = e$ for $\sigma \in A_3$ and $\rho(\sigma) = t$ for $\sigma \notin A_3$. It is the sign homomorphism followed by an isomorphism of $\lbrace \pm 1 \rbrace$ with $\langle t \rangle$, so it is an endomorphism, with $\ker \rho = A_3$ and $\operatorname{im} \rho = \langle t \rangle$. Since $\rho(t) = t$, we have $\rho \circ \rho = \rho$.

$\rho$ is not normal: with $c = (1\,2\,3)$, the element $c t c^{-1}$ is a transposition other than $t$, and $\rho(c t c^{-1}) = t \ne c\, t\, c^{-1} = c\, \rho(t)\, c^{-1}$. Its image $\langle t \rangle$ is not a normal subgroup. Both chains of $\rho$ are constant from the first step, $\ker \rho^k = A_3$ and $\operatorname{im} \rho^k = \langle t \rangle$ for $k \ge 1$, and $S_3 = A_3 \langle t \rangle$ with $A_3 \cap \langle t \rangle = 1$. So everything in Fitting's lemma holds except that the product is not direct.

<!-- unit: kind=false-statement id=grp.series.false-fitting-for-arbitrary-endomorphisms check=attacked,script -->
**False: "for every endomorphism $f$ of a finite group $G$, if $n$ is so large that the kernels and the images of the powers of $f$ are constant from $n$ on, then $G = \operatorname{im} f^n \times \ker f^n$; in particular every endomorphism of a finite indecomposable group is nilpotent or an automorphism."**

*Why it is tempting.* A finite group satisfies every chain condition on all subgroups, so the images of the powers of any endomorphism stop, and parts 4 (a) and (b) of the theorem on the two chains need no normality. It looks as if "normal" were only there to make Min-n applicable.

*Witness.* The endomorphism $\rho$ of $S_3$ in [[grp.series.eg-retraction-of-s3]]. Its kernels and images are constant from $n = 1$ on and not from $n = 0$ on. For every $n \ge 1$, $\operatorname{im} \rho^n = \langle (1\,2) \rangle$ is not normal in $S_3$, so $S_3$ is not the internal direct product of $\operatorname{im} \rho^n$ and $\ker \rho^n$. $S_3$ is indecomposable, and $\rho$ is neither nilpotent ($\rho^m = \rho \ne 0$) nor an automorphism.

Order $6$ is the least possible: a group of order less than $6$ is abelian, all its endomorphisms are normal, and Fitting's lemma applies to them.

*Where the argument fails.* At the last step of Proof A: "$H$ is normal because $f^n$ is a normal endomorphism". What survives without normality is $G = KH$ with $K \trianglelefteq G$ and $K \cap H = 1$, a semidirect product (Exercise 8).

<!-- unit: kind=false-statement id=grp.series.false-fitting-without-chain-conditions check=attacked -->
**False: "Fitting's lemma holds for every normal endomorphism of every group", and likewise with only one of Max-n and Min-n.**

*Why it is tempting.* The two chain conditions enter the proof only through the choice of $n$, and nothing in the statement shows that each of them is needed, or that an endomorphism of an infinite group cannot be handled by some limiting choice of $H$ and $K$.

*Witness for Max-n alone.* $G = \mathbb{Z}$, written additively, and $f(x) = 2x$. $\mathbb{Z}$ satisfies Max and does not satisfy Min ([[grp.series.max-and-min-are-independent]]). Here $\ker f^n = 0$ and $\operatorname{im} f^n = 2^n \mathbb{Z}$ for every $n$. The kernels are constant, so the half of the conclusion that rests on Max-n holds: $\operatorname{im} f^n \cap \ker f^n = 0$. The images never stop, and $\operatorname{im} f^n + \ker f^n = 2^n\mathbb{Z} \ne \mathbb{Z}$ for $n \ge 1$; for $n = 0$ the sum is $\mathbb{Z}$, but the images are not constant from $0$ on and $f$ is not bijective on $\operatorname{im} f^0 = \mathbb{Z}$.

*Witness for Min-n alone.* $G = \mathbb{Z}(p^\infty)$, the Prüfer group ([[grp.abelian.prufer-group]]), written additively, and $f(x) = px$. This group satisfies Min and not Max. The map $f$ is surjective, so $\operatorname{im} f^n = G$ for every $n$, and $\ker f^n$ is the subgroup of elements of order dividing $p^n$, which has $p^n$ elements. The images are constant, so the half that rests on Min-n holds: $\operatorname{im} f^n + \ker f^n = G$. The kernels never stop, and $\operatorname{im} f^n \cap \ker f^n = \ker f^n \ne 0$ for $n \ge 1$; for $n = 0$ the intersection is $0$, but $f$ is not injective on $\operatorname{im} f^0 = G$.

Both groups are abelian, so both maps are normal. Both groups are indecomposable ([[grp.series.indecomposable-cyclic-groups]], part 3), and in each the map is neither nilpotent nor an automorphism; so the dichotomy fails as well when either chain condition is missing. For $p = 2$ these are the two maps of [[grp.series.pair-doubling-on-z-and-on-the-prufer-group]].

*Where the argument fails.* At the choice of $n$ in Proof A. In $\mathbb{Z}$ there is no $n_2$ with $I_{n_2} = I_{n_2 + 1}$, and part 4 (a) of the theorem on the two chains then says that $G = I_n K_n$ fails for every $n \ge 1$. In $\mathbb{Z}(p^\infty)$ there is no $n_1$ with $K_{n_1} = K_{n_1+1}$, and part 4 (b) says that $I_n \cap K_n = 1$ fails for every $n \ge 1$.

<!-- unit: kind=false-statement id=grp.series.false-image-of-a-normal-endomorphism-is-a-direct-factor check=attacked,script -->
**False: "the image of a normal endomorphism of a finite group is a direct factor, with the kernel as a complement."**

*Why it is tempting.* It is true for idempotent normal endomorphisms ([[grp.series.direct-factors-and-idempotents]]), the first isomorphism theorem gives $|G| = |\operatorname{im} f|\,|\ker f|$ for every endomorphism, and both subgroups are normal.

*Witness.* $G = C_4 = \langle g \rangle$ and $f(x) = x^2$. Then $\operatorname{im} f = \ker f = \lbrace e, g^2 \rbrace$. This subgroup is not a direct factor at all: $C_4$ has only the three subgroups $1$, $\langle g^2 \rangle$, $C_4$, so $\langle g^2 \rangle$ has no complement. Order $4$ is the least possible: an endomorphism of a group of order $1$, $2$ or $3$ is $0$ or bijective, so its image is $1$ or the whole group.

*Where the argument fails.* The orders multiply to $|G|$, but $\operatorname{im} f \cap \ker f$ need not be $1$: by part 4 (b) of the theorem on the two chains that requires $\ker f = \ker f^2$, and here $\ker f^2 = C_4$. Only the image of a high enough power is a direct factor. For $f^2 = 0$ the decomposition is $C_4 = 1 \times C_4$.

<!-- unit: kind=false-statement id=grp.series.false-nilpotent-normal-endomorphism-is-trivial check=attacked,script -->
**False: "a nilpotent normal endomorphism of an indecomposable group is $0$."**

*Why it is tempting.* In $S_3$, $A_4$, $S_4$ and $D_5$ it is true: their only normal endomorphisms are $0$ and the identity. And for a field in place of a group, the only nilpotent element is $0$; the endomorphisms of a group of prime order form a field.

*Witness.* $x \mapsto x^2$ on $C_4$: it is not $0$, its square $x \mapsto x^4$ is $0$, and $C_4$ is indecomposable. Order $4$ is the least possible: the indecomposable groups of smaller order are $C_2$ and $C_3$, and an endomorphism of a group of prime order is $0$ or injective.

*Where the argument fails.* The dichotomy leaves room for many nilpotent endomorphisms; what it forbids is anything between nilpotent and bijective. What is true in general is that a nilpotent normal endomorphism has its image inside the centre (Exercise 15), which is why there is none except $0$ in a group with trivial centre.

<!-- unit: kind=false-statement id=grp.series.false-sum-of-endomorphisms-is-an-endomorphism check=attacked,script -->
**False: "the map $x \mapsto f(x) g(x)$ is an endomorphism for any two endomorphisms $f, g$."**

*Why it is tempting.* For abelian groups it is true, and it is how the sum of two linear maps or of two homomorphisms into an abelian group is defined.

*Witness.* $G = S_3$ and $f = g = \mathrm{id}$: the map is $x \mapsto x^2$. With $a = (1\,2)$ and $b = (2\,3)$ we get $a^2 = b^2 = e$, while $ab$ has order $3$ and $(ab)^2 \ne e$. So $(ab)^2 \ne a^2 b^2$. Order $6$ is the least possible, because in an abelian group every such map is an endomorphism.

*Where the argument fails.* In $s(x)s(y) = f(x)\,g(x)\,f(y)\,g(y)$ the two middle factors must be exchanged to reach $s(xy)$, and $g(x)$ need not commute with $f(y)$. The criterion is part 1 of [[grp.series.sum-of-endomorphisms]].

<!-- unit: kind=false-statement id=grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent check=attacked,script -->
**False: "in any finite group, the sum of two nilpotent normal endomorphisms, when it is defined, is nilpotent."**

*Why it is tempting.* It is the theorem on sums of nilpotents without the word "indecomposable", and that word looks like a leftover from the setting of the lesson.

*Witness.* $G = V_4 = \langle a \rangle \times \langle b \rangle$, in which every endomorphism is normal and every sum is defined. Let $f$ be the endomorphism with $f(a) = e$, $f(b) = a$, and $g$ the one with $g(a) = b$, $g(b) = e$. Then $f \circ f = 0$ and $g \circ g = 0$, and

$$(f + g)(a) = e \cdot b = b, \qquad (f + g)(b) = a \cdot e = a .$$

So $f + g$ exchanges $a$ and $b$: it is an automorphism. As matrices over the field with two elements ([[grp.products.endomorphisms-as-matrices]]) this is $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} + \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Order $4$ is the least possible: in a group of order $1$, $2$ or $3$ the only nilpotent endomorphism is $0$.

*Where the argument fails.* Both proofs call on the dichotomy, to know that $f + g$ is nilpotent as soon as it is not an automorphism and that $f \circ h^{-1}$ is nilpotent; and $V_4$ is decomposable. One might hope to avoid the dichotomy by expanding $(f + g)^m$ directly into the $2^m$ composites of $f$'s and $g$'s, as in Proof A. That works when $f \circ g = g \circ f$: in an abelian group, a sum of two *commuting* nilpotent endomorphisms is nilpotent, by the same expansion. Here $f \circ g \ne g \circ f$: $(f \circ g)(a) = f(b) = a$ and $(g \circ f)(a) = g(e) = e$, and the composite $f \circ g \circ f \circ g \circ \cdots$ never vanishes on $a$.

The writer looked for the other missing hypothesis as well: two nilpotent endomorphisms of an indecomposable finite group, *not both normal*, with a defined sum that is not nilpotent. The script found none in the eighteen indecomposable groups it tries, of orders up to $24$. Whether one exists is not known to the writer.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $C_n = \langle g \rangle$ and $f(x) = x^k$. For each pair $(n, k)$ below, find the least $n_0$ such that the kernels and the images of the powers of $f$ are constant from $n_0$ on, and give generators of the stable image $H$ and of the stable kernel $K$.

$$(12, 3), \qquad (60, 6), \qquad (72, 2), \qquad (36, 6), \qquad (35, 6) .$$

<details>
<summary>Solution</summary>

**Answer.**

| $(n, k)$ | $n_0$ | $H$ | $K$ |
|---|---|---|---|
| $(12, 3)$ | $1$ | $\langle g^3 \rangle$, order $4$ | $\langle g^4 \rangle$, order $3$ |
| $(60, 6)$ | $2$ | $\langle g^{12} \rangle$, order $5$ | $\langle g^5 \rangle$, order $12$ |
| $(72, 2)$ | $3$ | $\langle g^8 \rangle$, order $9$ | $\langle g^9 \rangle$, order $8$ |
| $(36, 6)$ | $2$ | $1$ | $C_{36}$ |
| $(35, 6)$ | $0$ | $C_{35}$ | $1$ |

Since $f^m(x) = x^{k^m}$, the kernel of $f^m$ is the subgroup of order $\gcd(k^m, n)$ and the image has order $n / \gcd(k^m, n)$. In a cyclic group of order $n$ the subgroup of order $d$ is $\langle g^{n/d} \rangle$.

- $(12, 3)$: $\gcd(3^m, 12) = 1, 3, 3, \dots$ for $m = 0, 1, 2, \dots$ So $n_0 = 1$, $|K| = 3$, $|H| = 4$.
- $(60, 6)$: $\gcd(6^m, 60) = 1, 6, 12, 12, \dots$, since $36 = 12 \cdot 3$ and $60 = 12 \cdot 5$. So $n_0 = 2$, $|K| = 12$, $|H| = 5$.
- $(72, 2)$: $\gcd(2^m, 72) = 1, 2, 4, 8, 8, \dots$ So $n_0 = 3$, $|K| = 8$, $|H| = 9$.
- $(36, 6)$: $\gcd(6^m, 36) = 1, 6, 36, 36, \dots$ So $n_0 = 2$ and $f^2 = 0$: $f$ is nilpotent, $H = 1$ and $K = C_{36}$.
- $(35, 6)$: $\gcd(6^m, 35) = 1$ for all $m$. So $n_0 = 0$: $f$ is an automorphism, $H = C_{35}$ and $K = 1$.

**Techniques.** None from the registry. Each line computes the orders of the kernels from a greatest common divisor.

**Where else.** [[grp.series.eg-power-maps-on-cyclic-groups]]; [[grp.products.cyclic-coprime-splitting]], which gives the same two subgroups when $n_1$ and $n_2$ are coprime.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.02 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 2.** Let $f$ be an endomorphism of a group $G$ and suppose that $\ker f^n = \ker f^{2n}$. The following argument shows that $f^n$ is injective on $\operatorname{im} f^n$. Supply the missing step.

1. Let $z \in \operatorname{im} f^n$ with $f^n(z) = e$. Write $z = f^n(x)$ with $x \in G$.
2. *(missing)*
3. So $z = f^n(x) = e$.

<details>
<summary>Solution</summary>

**Step 2.** $f^{2n}(x) = f^n(f^n(x)) = f^n(z) = e$, so $x \in \ker f^{2n}$. By hypothesis $\ker f^{2n} = \ker f^n$, so $x \in \ker f^n$, that is, $f^n(x) = e$.

The restriction of $f^n$ to the subgroup $\operatorname{im} f^n$ is a homomorphism, and steps 1 to 3 show that its kernel is $1$; a homomorphism with kernel $1$ is injective.

**Techniques.** None from the registry. The step unwinds what $\ker f^{2n} = \ker f^n$ says about one element.

**Where else.** Part 4 (b) of [[grp.series.endomorphism-chains-stabilise]]; part 1 of [[grp.series.endomorphisms-under-chain-conditions.proof-kernels-of-powers-increase]], where the same step is taken with $f$ surjective.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness for each.

- (a) An endomorphism of $G$ whose image is a normal subgroup of $G$ is a normal endomorphism.
- (b) A normal endomorphism of $G$ maps $Z(G)$ into $Z(G)$.
- (c) A normal endomorphism of $G$ maps every normal subgroup of $G$ into itself.
- (d) If $f$ is a normal endomorphism of $G$ and $N \trianglelefteq G$ with $f(N) \le N$, then the restriction of $f$ to $N$ is a normal endomorphism of $N$.
- (e) In the situation of (d), the map $xN \mapsto f(x)N$ is a normal endomorphism of $G/N$.
- (f) If $Z(G) = 1$, the only normal endomorphisms of $G$ are $0$ and $\mathrm{id}$.

<details>
<summary>Solution</summary>

**Answer.** (a) false; (b) true; (c) false; (d) true; (e) true; (f) false.

(a) Let $G = S_3$, $t = (1\,2)$ and $f = c_t : x \mapsto t x t^{-1}$. It is an automorphism, so its image is $S_3$, a normal subgroup. If $f$ were normal then, being surjective, it would satisfy $g^{-1} f(g) \in Z(S_3) = 1$ for all $g$ (part 3 of [[grp.series.normal-endomorphism-properties]]), so $f$ would be the identity. But $f((1\,2\,3)) = (1\,3\,2)$.

(b) Let $z \in Z(G)$ and $g \in G$. Then $g f(z) g^{-1} = f(g z g^{-1}) = f(z)$. So $f(z)$ commutes with every $g$.

(c) Let $G = V_4 = \lbrace e, a, b, ab \rbrace$ and let $f$ exchange $a$ and $b$ and fix $ab$. It is an automorphism, and it is normal because $V_4$ is abelian. The subgroup $\langle a \rangle$ is normal and $f(a) = b \notin \langle a \rangle$. What is true is that $f(N)$ is again a normal subgroup (part 2 of the theorem).

(d) The restriction is an endomorphism of $N$ because $f(N) \le N$. The condition $f(g x g^{-1}) = g f(x) g^{-1}$ holds for all $g, x \in G$, in particular for all $g, x \in N$.

(e) The map $\bar f : xN \mapsto f(x)N$ is well defined: if $xN = yN$ then $x^{-1}y \in N$, so $f(x)^{-1} f(y) = f(x^{-1}y) \in f(N) \le N$. It is a homomorphism because $f$ is. For $g, x \in G$, $\bar f\big((gN)(xN)(gN)^{-1}\big) = f(g x g^{-1})N = g f(x) g^{-1} N = (gN)\, \bar f(xN)\, (gN)^{-1}$.

(f) Let $G = S_3 \times S_3$. Its centre is $Z(S_3) \times Z(S_3) = 1$ ([[grp.products.centre-of-product]]). The projection onto the first factor is a normal endomorphism ([[grp.series.eg-projections-and-their-sum]]) and is neither $0$ nor the identity. The statement becomes true if $G$ is also assumed indecomposable with both chain conditions (Exercise 15).

**Techniques.** [[tech.search-the-small-groups-first]] for the three witnesses, which are $S_3$, $V_4$ and $S_3 \times S_3$.

**Where else.** [[grp.homs.false-image-of-normal-is-normal]]; [[grp.series.direct-factors-and-idempotents]], part 2, where for an idempotent endomorphism "normal" and "normal image" do coincide.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.04 form=prove marking=judged level=2 check=attacked -->
**Exercise 4.** Let $\alpha$ be an automorphism of a group $G$. Prove that the following are equivalent.

- (i) $\alpha$ is a normal endomorphism.
- (ii) $g^{-1} \alpha(g) \in Z(G)$ for every $g \in G$.
- (iii) $\alpha(g) Z(G) = g Z(G)$ for every $g \in G$: the automorphism $\alpha$ maps every coset of the centre to itself.

Prove also that, when they hold, the map $z : g \mapsto g^{-1}\alpha(g)$ is a homomorphism from $G$ to $Z(G)$, so that $\alpha = \mathrm{id} + z$ in the notation of the lesson.

<details>
<summary>Solution</summary>

(i) implies (ii): $\alpha$ is surjective, so this is the last sentence of part 3 of [[grp.series.normal-endomorphism-properties]].

(ii) implies (i): by part 3 of the same theorem, $\alpha$ is normal as soon as $g^{-1}\alpha(g)$ commutes with every element of $\operatorname{im} \alpha$, and a central element commutes with everything.

(ii) and (iii) say the same: $g^{-1}\alpha(g) \in Z(G)$ if and only if $\alpha(g) \in g Z(G)$, if and only if the cosets $\alpha(g) Z(G)$ and $g Z(G)$ are equal.

Now assume (ii) and put $z(g) = g^{-1}\alpha(g)$. For $g, h \in G$,

$$z(gh) = h^{-1} g^{-1} \alpha(g)\, \alpha(h) = h^{-1}\, z(g)\, \alpha(h) = z(g)\, h^{-1} \alpha(h) = z(g)\, z(h) ,$$

where the third step moves the central element $z(g)$ past $h^{-1}$. So $z$ is a homomorphism into $Z(G)$, and $\alpha(g) = g\, z(g) = (\mathrm{id} + z)(g)$; the sum is defined because the image of $z$ is central.

A remark on (i). By form (a) of the definition, (i) says that $\alpha$ commutes with every inner automorphism of $G$. So the normal automorphisms of $G$ are the elements of $\operatorname{Aut}(G)$ that centralise the subgroup $\operatorname{Inn}(G)$. They are called central automorphisms ([[grp.series.central-automorphism]]).

**Techniques.** None from the registry. The equivalences apply part 3 of the theorem on properties, and the last part is a direct computation using that $z(g)$ is central.

**Where else.** [[grp.series.eg-central-homomorphism-added-to-the-identity]] is the converse construction; [[grp.series.central-automorphism]]; [[grp.homs.inner-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** How many normal endomorphisms does each of the groups $V_4$, $S_3$, $D_4$ and $Q_8$ have? Describe them.

<details>
<summary>Solution</summary>

**Answer.** $16$, $2$, $8$ and $8$.

*$V_4$.* It is abelian, so all its endomorphisms are normal. An endomorphism is determined by the images of two generators $a, b$, and any choice of two images extends, since all non-identity elements have order $2$ and commute. So there are $4 \cdot 4 = 16$.

For the other three groups we use that each is finite and indecomposable, so that every normal endomorphism is nilpotent or an automorphism ([[grp.series.indecomposable-normal-endomorphisms]]). They are indecomposable by part 2 of [[grp.series.indecomposability-criteria]]: in $S_3$ every normal subgroup other than $1$ contains $A_3$, and in $D_4$ and $Q_8$ every normal subgroup other than $1$ contains the central element of order $2$.

*$S_3$.* Let $f$ be a normal automorphism. By Exercise 4, $g^{-1}f(g) \in Z(S_3) = 1$ for all $g$, so $f = \mathrm{id}$. Let $f$ be a nilpotent normal endomorphism. Its image is a normal subgroup of $S_3$ (part 2 of [[grp.series.normal-endomorphism-properties]]), so it is $1$, $A_3$ or $S_3$. Its kernel is a normal subgroup other than $1$, so it contains $A_3$, and $|\operatorname{im} f| = |S_3| / |\ker f| \le 2$. So $\operatorname{im} f = 1$ and $f = 0$. The normal endomorphisms are $0$ and $\mathrm{id}$.

*$D_4$.* The centre is $Z = \langle r^2 \rangle$, of order $2$. A homomorphism $z : D_4 \to Z$ is trivial or has a kernel of index $2$. The subgroups of index $2$ are $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, sr \rangle$, and each is the kernel of exactly one homomorphism onto the group $Z$ of order $2$. So there are four homomorphisms $z$. Each kills $r^2$, because $z(r^2) = z(r)^2 = e$.

Normal automorphisms. By Exercise 4 a normal automorphism is $\mathrm{id} + z$ for one of the four $z$. Conversely each $\mathrm{id} + z$ is a normal endomorphism ([[grp.series.eg-central-homomorphism-added-to-the-identity]]), and it is injective: if $x\, z(x) = e$ then $x = z(x)^{-1} \in Z = \lbrace e, r^2 \rbrace$; since $z$ kills $r^2$, this gives $z(x) = e$, so $x = e$. So there are exactly four normal automorphisms. They are different maps, since $z$ can be recovered as $x \mapsto x^{-1}(\mathrm{id} + z)(x)$.

Nilpotent normal endomorphisms. Let $f$ be one. Its kernel is a normal subgroup other than $1$, so it contains $r^2$. Every square in $D_4$ lies in $\langle r^2 \rangle$: $(r^k)^2 = (r^2)^k$ and $(s r^k)^2 = e$. So $f(x)^2 = f(x^2) = e$ for every $x$: every element of $\operatorname{im} f$ has order at most $2$. Also $\operatorname{im} f \cong D_4 / \ker f$ has order at most $4$, and $\operatorname{im} f$ is a normal subgroup. If $|\operatorname{im} f| = 4$, then $\operatorname{im} f$ is a normal subgroup of order $4$ without elements of order $4$, so it is $A = \langle r^2, s' \rangle$ for a reflection $s'$ (it is not $\langle r \rangle$). The centraliser of $A$ is $A$: it contains the abelian group $A$, which has index $2$, so it is $A$ or $D_4$; and it is not $D_4$, because $s' \in A$ is not central. By part 3 of the theorem on properties $r^{-1} f(r) \in C_G(A) = A$, and $f(r) \in A$, so $r^{-1} \in A$ and $r \in A$, which is false. So $|\operatorname{im} f| \le 2$. A normal subgroup of order at most $2$ lies in the centre (the conjugates of its non-identity element are that element). So $f$ is one of the four homomorphisms $z : D_4 \to Z$. Conversely each of these is a normal endomorphism, and it is nilpotent: $z(z(x)) = e$ because $z$ kills $Z$.

Total: $4 + 4 = 8$, namely $z$ and $\mathrm{id} + z$ for the four $z$.

*$Q_8$.* The same argument, with $Z = \lbrace 1, -1 \rbrace$. There are three subgroups of index $2$, namely $\langle i \rangle, \langle j \rangle, \langle k \rangle$, so four homomorphisms $z : Q_8 \to Z$, and each kills $-1 = i^2$. This gives four normal automorphisms $\mathrm{id} + z$ as before. For a nilpotent normal $f$: its kernel contains $-1$, and every square in $Q_8$ is $1$ or $-1$, so $f(x)^2 = f(x^2) = 1$ for all $x$. The only element of order $2$ in $Q_8$ is $-1$. So $\operatorname{im} f \le Z$, and $f$ is one of the four $z$. Total $8$.

**Techniques.** [[tech.list-the-possible-kernels]]: the kernel and the image of a normal endomorphism are normal subgroups, and these groups have few.

**Where else.** [[grp.series.eg-normal-endomorphisms-of-small-groups]]; [[grp.zoo.dn-normal-subgroups]]; [[grp.series.unique-decomposition-without-central-automorphisms]], where the homomorphisms from $G$ to $Z(G)$ are counted for the same reason.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** The lines below, in some order, prove: *if $G$ satisfies Min-n and $f$ is a normal endomorphism of $G$, then there is $n$ with $G = (\operatorname{im} f^n)(\ker f^n)$.* Put the lines of the proof in order. Two lines do not belong.

- **A.** Put $k = f^n(y)^{-1} x$. Then $f^n(k) = f^{2n}(y)^{-1} f^n(x) = e$.
- **B.** By Min-n there is $n$ with $I_n = I_{n+1}$.
- **C.** Let $x \in G$. Then $f^n(x) \in I_n = I_{2n}$, so $f^n(x) = f^{2n}(y)$ for some $y \in G$.
- **D.** For $k \ge 0$ let $I_k = \operatorname{im} f^k$. Each $f^k$ is a normal endomorphism, so each $I_k$ is a normal subgroup of $G$.
- **E.** So $x = f^n(y)\, k$ with $f^n(y) \in \operatorname{im} f^n$ and $k \in \ker f^n$.
- **F.** Since $f(I_m) = I_{m+1}$ for every $m$, it follows that $I_m = I_n$ for all $m \ge n$; in particular $I_{2n} = I_n$.
- **G.** Moreover $I_{k+1} = f^k(f(G)) \le f^k(G) = I_k$, so the $I_k$ form a descending sequence of normal subgroups.
- **X.** Since $\ker f^n = \ker f^{2n}$, it follows that $f^n(x) = e$.
- **Y.** Since $I_n$ is a normal subgroup, $f^n$ is injective on $I_n$.

<details>
<summary>Solution</summary>

**Answer.** D, G, B, F, C, A, E. Lines X and Y do not belong.

D and G produce a descending sequence of normal subgroups; B applies Min-n to it; F extends the equality from one step to all later steps; C, A, E then split an arbitrary $x$. Line X uses that the kernels have stopped, which Min-n does not give and the statement does not need. Line Y is false: normality of a subgroup says nothing about injectivity, and in $\mathbb{Z}(p^\infty)$ with $f(x) = px$ the image $I_n$ is the whole group and $f^n$ is not injective on it.

**Techniques.** [[tech.iterate-until-the-chain-stabilises]].

**Where else.** Part 4 (a) of [[grp.series.endomorphism-chains-stabilise]]; part 2 of [[grp.series.endomorphisms-under-chain-conditions.proof-kernels-of-powers-increase]]; [[grp.series.direct-decomposition-exists]].

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following argument claims to prove: *for every endomorphism $f$ of a finite group $G$ there is $n \ge 1$ with $G = \operatorname{im} f^n \times \ker f^n$.* Exactly one step is wrong. Which, and why?

1. The kernels of $f, f^2, \dots$ increase and the images decrease. As $G$ is finite, there is $n \ge 1$ with $\ker f^n = \ker f^{2n}$ and $\operatorname{im} f^n = \operatorname{im} f^{2n}$. Put $H = \operatorname{im} f^n$ and $K = \ker f^n$.
2. If $z \in H \cap K$, write $z = f^n(x)$; then $f^{2n}(x) = e$, so $x \in \ker f^{2n} = K$ and $z = e$. So $H \cap K = 1$.
3. If $x \in G$, then $f^n(x) = f^{2n}(y)$ for some $y$, and $k = f^n(y)^{-1}x$ lies in $K$. So $x = f^n(y) k \in HK$, and $HK = G$.
4. $K$ is a normal subgroup of $G$, being a kernel. $H$ is a normal subgroup of $G$, being the image of the normal subgroup $G$ under the homomorphism $f^n$.
5. $H$ and $K$ are normal subgroups with $HK = G$ and $H \cap K = 1$. So $G = H \times K$.

<details>
<summary>Solution</summary>

**Answer.** Step 4, in its second sentence.

A homomorphism $\varphi : G \to G'$ carries a normal subgroup of $G$ to a normal subgroup of $\varphi(G)$, not of $G'$ ([[grp.homs.image-of-normal-subgroup]]). Applied to $N = G$ this says only that $H$ is normal in $H$. The claim is false: for the endomorphism $\rho$ of $S_3$ with kernel $A_3$ and image $\langle (1\,2) \rangle$ ([[grp.series.eg-retraction-of-s3]]), $n = 1$ serves in step 1 and $H = \langle (1\,2) \rangle$ is not normal in $S_3$.

Steps 1, 2 and 3 are correct for every endomorphism of a finite group, and step 5 would follow from step 4. The argument never uses that $f$ is normal, and step 4 is where that hypothesis is needed: if $f$ is normal then so is $f^n$, and the image of a normal endomorphism is a normal subgroup.

**Techniques.** [[tech.ask-what-the-proof-used]]: a proof of Fitting's lemma that does not mention normality of $f$ must be wrong, and the place to look is the one step where the hypothesis enters the true proof.

**Where else.** [[grp.series.false-fitting-for-arbitrary-endomorphisms]]; [[grp.homs.false-image-of-normal-is-normal]]; Exercise 7 of the previous lesson, [[x.grp.series.indecomposable-groups.07]], where a complement is likewise mistaken for a direct factor.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $f$ be an endomorphism of a finite group $G$, not assumed normal.

- (a) Prove that there is $n$ such that, with $K = \ker f^n$ and $H = \operatorname{im} f^n$: $K \trianglelefteq G$, $KH = G$ and $K \cap H = 1$; $f$ maps $H$ bijectively onto $H$; and $f(K) \le K$ with $f^n$ equal to $0$ on $K$. What kind of product of $K$ and $H$ is $G$?
- (b) In $D_4$, show that there is an endomorphism $u$ with $u(r) = s$ and $u(s) = r^2$. Find $n$, $K$ and $H$ for it. Is $u$ normal? Is its image central?

<details>
<summary>Solution</summary>

(a) $G$ is finite, so it has finitely many subgroups and the monotone sequences $K_k = \ker f^k$ and $I_k = \operatorname{im} f^k$ are eventually constant; by part 2 of [[grp.series.endomorphism-chains-stabilise]] there is $n$ with $K_m = K_n$ and $I_m = I_n$ for all $m \ge n$. Parts 4 (a) and (b) of that theorem hold for every endomorphism and give $G = I_n K_n$ and $I_n \cap K_n = 1$. $K = K_n$ is normal as a kernel, and then $HK = KH$. The statements about $f$ on $H$ and on $K$ are proved exactly as in part 2 of Proof A of Fitting's lemma, which uses only that the chains are constant from $n$ on.

So $G$ is the internal semidirect product of the normal subgroup $K$ by the complement $H$ ([[grp.products.internal-semidirect-product]]). It is the direct product exactly when $H$ is normal as well.

(b) The quotient $D_4 / \langle r^2 \rangle$ has order $4$ and every element of it has order at most $2$, since every square in $D_4$ lies in $\langle r^2 \rangle$. So it is the internal direct product of the subgroups of order $2$ generated by the cosets $\bar r$ and $\bar s$. The elements $s$ and $r^2$ of $D_4$ commute and have order $2$, so there is a homomorphism $D_4 / \langle r^2 \rangle \to D_4$ with $\bar r \mapsto s$ and $\bar s \mapsto r^2$, namely $\bar r^{\,i} \bar s^{\,j} \mapsto s^i r^{2j}$. Let $u$ be the quotient map followed by this homomorphism. Then $u$ is an endomorphism of $D_4$ with $u(r) = s$, $u(s) = r^2$, and $u(r^i s^j) = s^i r^{2j}$.

- $\operatorname{im} u = \langle s, r^2 \rangle$, of order $4$, and $\ker u = \lbrace e, r^2 \rbrace$, the elements $r^i s^j$ with $i$ and $j$ even.
- $u^2(r) = u(s) = r^2$ and $u^2(s) = u(r^2) = e$. So $\operatorname{im} u^2 = \lbrace e, r^2 \rbrace$ and $\ker u^2 = \langle r^2, s \rangle$.
- $u^3(r) = u(r^2) = e$ and $u^3(s) = e$. So $u^3 = 0$.

Hence $n = 3$, $K = D_4$ and $H = 1$: $u$ is nilpotent, and the decomposition of (a) is $D_4 = D_4 \rtimes 1$.

$u$ is not normal: $u(r \cdot r \cdot r^{-1}) = u(r) = s$, while $r\, u(r)\, r^{-1} = r s r^{-1} = s r^{-2} = s r^2 \ne s$. Its image $\langle s, r^2 \rangle$ is not contained in the centre $\langle r^2 \rangle$. Compare Exercise 15: a nilpotent endomorphism that is normal always has central image.

**Techniques.** [[tech.recognise-a-product-from-inside]] for (a): a normal subgroup and a complement give a semidirect product. [[tech.ask-what-the-proof-used]]: part (a) is Fitting's lemma with every use of normality of $f$ removed.

**Where else.** [[grp.series.direct-factors-and-idempotents]], part 2, is the case $f \circ f = f$; [[grp.products.split-iff-section]]; [[grp.series.false-fitting-for-arbitrary-endomorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** Find a group $G$ of the least possible order that has an endomorphism $f$ with

$$\ker f \ne \ker f^2 \ne \ker f^3 ,$$

and show that no group of smaller order has one. ($f$ need not be normal.)

<details>
<summary>Solution</summary>

**Answer.** $G = C_8 = \langle g \rangle$ with $f(x) = x^2$; the order $8$ is least.

For this $f$: $\ker f = \lbrace e, g^4 \rbrace$, $\ker f^2 = \lbrace x : x^4 = e \rbrace = \langle g^2 \rangle$ of order $4$, and $\ker f^3 = \lbrace x : x^8 = e \rbrace = C_8$.

Lower bound. Let $f$ be an endomorphism of a finite group $G$ with $\ker f \ne \ker f^2 \ne \ker f^3$. Also $\ker f \ne 1$: otherwise $f$ is injective, so are its powers, and all the kernels are $1$. So

$$1 < \ker f < \ker f^2 < \ker f^3 \le G$$

is a chain of subgroups with three strict inclusions. By Lagrange's theorem the order of each subgroup in a strict inclusion is a proper divisor of the order of the next, so each order is at least twice the one before, and $|G| \ge 2 \cdot 2 \cdot 2 = 8$.

**Techniques.** None from the registry. The bound is Lagrange's theorem applied along a chain of subgroups.

**Where else.** [[grp.series.eg-power-maps-on-cyclic-groups]], the row $(8, 2)$; [[grp.series.length-inequalities]], where the same doubling bounds the length of a chain of subgroups by $\log_2 |G|$.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.10 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 10.** Let $A$ be an abelian group.

- (a) Prove that the endomorphisms of $A$, with the sum of this lesson and with composition, form a ring with identity.
- (b) Let $A = C_{p^k} = \langle g \rangle$ with $p$ prime and $k \ge 1$. Prove that every endomorphism of $A$ is $\mu_m : x \mapsto x^m$ for exactly one $m$ with $0 \le m < p^k$, and that $\mu_m + \mu_{m'} = \mu_{m + m'}$ and $\mu_m \circ \mu_{m'} = \mu_{m m'}$, with exponents read modulo $p^k$.
- (c) Without using Fitting's lemma, prove that $\mu_m$ is nilpotent if $p$ divides $m$ and an automorphism if not. Deduce directly that in $C_{p^k}$ the sum of two nilpotent endomorphisms is nilpotent, and that the sum of a nilpotent endomorphism and an automorphism is an automorphism.
- (d) Name an endomorphism of $C_6$ that is neither nilpotent nor an automorphism.

<details>
<summary>Solution</summary>

(a) In an abelian group the images of any two endomorphisms commute, so every sum $f + g$ is defined ([[grp.series.sum-of-endomorphisms]], part 1). Addition is associative and commutative because the product in $A$ is: $((f+g)+h)(x) = f(x)g(x)h(x) = (f + (g+h))(x)$. The endomorphism $0$ is neutral. The map $-f : x \mapsto f(x)^{-1}$ is an endomorphism, because $(f(x)f(y))^{-1} = f(x)^{-1}f(y)^{-1}$ in an abelian group, and $f + (-f) = 0$. Composition is associative with neutral element $\mathrm{id}$. The two distributive laws are part 3 of the theorem on sums.

(b) Let $f$ be an endomorphism and write $f(g) = g^m$ with $0 \le m < p^k$; there is exactly one such $m$ because $g$ has order $p^k$. Then $f(g^i) = f(g)^i = g^{mi} = (g^i)^m$, so $f = \mu_m$. Each $\mu_m$ is an endomorphism because $A$ is abelian, and different $m$ in the range give different images of $g$. Finally $(\mu_m + \mu_{m'})(x) = x^m x^{m'} = x^{m+m'}$ and $\mu_m(\mu_{m'}(x)) = x^{m'm}$.

(c) By (b), $\mu_m^j = \mu_{m^j}$. If $p$ divides $m$, then $p^k$ divides $m^k$, so $\mu_m^k = \mu_{m^k} = 0$: nilpotent. If $p$ does not divide $m$, then $\gcd(m, p^k) = 1$, so $g^m$ has order $p^k$ ([[grp.foundations.order-of-power]]) and generates $A$; so $\mu_m$ is surjective, and a surjective map of a finite set to itself is bijective. The two cases exclude each other and cover every $m$, so the nilpotent endomorphisms are the $\mu_m$ with $p \mid m$ and the automorphisms are the $\mu_m$ with $p \nmid m$.

If $p \mid m$ and $p \mid m'$ then $p \mid m + m'$: a sum of two nilpotents is nilpotent. If $p \mid m$ and $p \nmid m'$ then $p \nmid m + m'$: nilpotent plus automorphism is an automorphism.

(d) $\mu_3 : x \mapsto x^3$ on $C_6 = \langle g \rangle$. Its image is $\lbrace e, g^3 \rbrace$, so it is not surjective; and $\mu_3 \circ \mu_3 = \mu_9 = \mu_3$, so no power of it is $0$. The argument of (c) breaks because an integer can fail to be coprime to $6$ without all its powers being divisible by $6$. This agrees with the dichotomy: $C_6$ is decomposable.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]] in (b).

**Where else.** [[grp.homs.homs-between-cyclic]]; [[grp.homs.aut-of-cyclic]], which finds the automorphisms among the power maps in the same way; [[grp.series.indecomposable-cyclic-groups]].

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.**

- (a) Let $G$ be a group that satisfies Min-n, and let $f$ be an injective normal endomorphism of $G$. Prove that $f$ is surjective.
- (b) The group $S = \mathrm{FAlt}(\mathbb{N})$ of even finitary permutations of $\mathbb{N}$ is simple, so it satisfies Min-n; and the map that shifts every label up by $1$ is an injective endomorphism of $S$ that is not surjective, since every permutation in its image fixes $1$ ([[grp.series.false-injective-endomorphism-is-surjective-under-min-sn]]). Why does this not contradict (a)?
- (c) Let $G$ satisfy Max-n and Min-n and let $f$ be a normal endomorphism of $G$. Prove that $f$ is injective if and only if it is surjective. Which of the two implications holds for endomorphisms that are not normal?

<details>
<summary>Solution</summary>

(a) Let $I_k = \operatorname{im} f^k$. Since $f$ is normal, the $I_k$ form a descending sequence of normal subgroups of $G$ (part 1 of [[grp.series.endomorphism-chains-stabilise]]), so by Min-n there is $n$ with $I_n = I_{n+1}$. Let $x \in G$. Then $f^n(x) \in I_{n+1}$, so $f^n(x) = f^{n+1}(y) = f^n(f(y))$ for some $y$. The map $f^n$ is injective, as a composite of injective maps; so $x = f(y)$. Hence $f$ is surjective.

(b) The shift is not a normal endomorphism. Its image is the set of elements of $S$ that fix $1$, which is a subgroup different from $1$ and from $S$; as $S$ is simple, this subgroup is not normal. The image of a normal endomorphism is a normal subgroup (part 2 of [[grp.series.normal-endomorphism-properties]]). So (a) does not apply. In (a) the hypothesis "normal" is what allows Min-n to replace the condition Min on all subgroups.

(c) If $f$ is injective, it is surjective by (a). If $f$ is surjective, it is injective by part 1 of [[grp.series.endomorphisms-under-chain-conditions]], which needs Max-n and nothing about $f$. So "surjective implies injective" holds for every endomorphism of a group with Max-n, and "injective implies surjective" needs $f$ normal if only Min-n is assumed, by (b).

A second proof of (c) reads it off the Fitting decomposition $G = H \times K$: $f$ is injective if and only if $K = 1$ (because $\ker f \le K$, and if $K \ne 1$ the nilpotent restriction of $f$ to $K$ is not injective), and $f$ is surjective if and only if $H = G$ (because $\operatorname{im} f \ge H$, and if $\operatorname{im} f = G$ then every $\operatorname{im} f^k = G$). And $K = 1$ if and only if $H = G$.

**Techniques.** [[tech.iterate-until-the-chain-stabilises]] in (a); [[tech.dualise-the-statement]]: (a) is the mirror image of the statement about surjective endomorphisms, and the exercise tracks what the mirror does to the hypotheses.

**Where else.** [[grp.series.endomorphisms-under-chain-conditions]]; [[grp.free.hopfian]], where "surjective implies injective" is proved for finitely generated free groups, which do not satisfy Max-n, by a different method.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** Let $B : \mathbb{Q}^3 \to \mathbb{Q}^3$ be the linear map with matrix

$$B = \begin{pmatrix} -1 & -2 & -1 \\ 2 & 2 & 2 \\ 1 & 2 & 1 \end{pmatrix} .$$

Find the least $n$ from which the images and the kernels of the powers of $B$ are constant, give a basis of each summand of $\mathbb{Q}^3 = \operatorname{im} B^n \oplus \ker B^n$, and describe how $B$ acts on each.

<details>
<summary>Solution</summary>

**Answer.** $n = 2$; $\operatorname{im} B^2$ is spanned by $v = (-1, 1, 1)$, on which $B$ is multiplication by $2$; $\ker B^2$ is the plane $x + y + z = 0$, with basis $w = (1, -1, 0)$, $u = (1, 0, -1)$, on which $B$ sends $w \mapsto u \mapsto 0$.

*$n = 0$ fails:* the third row of $B$ is minus the first, so $B$ is not invertible and $\ker B \ne 0 = \ker B^0$.

*$n = 1$ fails.* The first two rows are independent, so $B$ has rank $2$ and a kernel of dimension $1$. Solving $-x - 2y - z = 0$, $2x + 2y + 2z = 0$ gives $y = 0$, $z = -x$: $\ker B$ is spanned by $u = (1, 0, -1)$. The image is spanned by the columns $(-1, 2, 1)$ and $(-2, 2, 2)$, and $u = (-1, 2, 1) - (-2, 2, 2)$ lies in it. So $\ker B \le \operatorname{im} B$ and the two do not meet only in $0$; by part 4 (b) of [[grp.series.endomorphism-chains-stabilise]] the kernels have not stopped.

*$n = 2$ works.* Multiplying out,

$$B^2 = \begin{pmatrix} -4 & -4 & -4 \\ 4 & 4 & 4 \\ 4 & 4 & 4 \end{pmatrix} .$$

Its rank is $1$; its image is spanned by $v = (-1, 1, 1)$ and its kernel is the plane $x + y + z = 0$. The vector $v$ has coordinate sum $1$, so it is not in the plane: $\operatorname{im} B^2 \cap \ker B^2 = 0$, and the dimensions $1 + 2$ add up to $3$. So $\mathbb{Q}^3 = \operatorname{im} B^2 \oplus \ker B^2$.

*The action.* $Bv = (1 - 2 - 1,\ -2 + 2 + 2,\ -1 + 2 + 1) = (-2, 2, 2) = 2v$. $Bw = (-1 + 2,\ 2 - 2,\ 1 - 2) = (1, 0, -1) = u$ and $Bu = 0$. In the basis $v, u, w$ the matrix of $B$ is

$$\begin{pmatrix} 2 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix} ,$$

which is the matrix $T$ of the pair. Since $B^3 = 2B^2$, nothing changes after the second step.

**Techniques.** None from the registry. The solution computes ranks, kernels and images of $B$ and $B^2$.

**Where else.** [[grp.series.pair-a-matrix-and-squaring-on-c12]]; [[grp.series.eg-fitting-decomposition-of-two-matrices]]; [[grp.series.dimension-from-jordan-holder]], another place where a fact of linear algebra is a fact about groups with operators.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.13 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $G$ be an indecomposable group that satisfies Max-n and Min-n. Let $f$ be a nilpotent normal endomorphism and $\alpha$ a normal automorphism of $G$, and suppose that $f + \alpha$ is defined.

- (a) Prove that $f + \alpha$ is an automorphism.
- (b) Show by an example in $V_4$ that (a) fails for decomposable groups.

<details>
<summary>Solution</summary>

(a) Put $h = f + \alpha$; it is a normal endomorphism (part 2 of [[grp.series.sum-of-endomorphisms]]). Put $a = f \circ \alpha^{-1}$. By part 3 of the same theorem,

$$h \circ \alpha^{-1} = f \circ \alpha^{-1} + \alpha \circ \alpha^{-1} = a + \mathrm{id}, \qquad\text{that is,}\qquad (h \circ \alpha^{-1})(x) = a(x)\, x \quad\text{for all } x .$$

The map $a$ is a normal endomorphism, as a composite of $f$ and the normal automorphism $\alpha^{-1}$ (part 1 of [[grp.series.normal-endomorphism-properties]]). It is not injective: $f$ is nilpotent and $G \ne 1$, so there is $x \ne e$ with $f(x) = e$, and then $a(\alpha(x)) = e$ with $\alpha(x) \ne e$. By [[grp.series.indecomposable-normal-endomorphisms]], $a$ is nilpotent; say $a^r = 0$.

We show that $h \circ \alpha^{-1}$ is injective. Let $a(x)\, x = e$. Then $a(x) = x^{-1}$, so $a^2(x) = a(x^{-1}) = a(x)^{-1} = x$, and by induction $a^{2j}(x) = x$ for every $j \ge 0$. Taking $2j \ge r$ gives $x = e$.

So $h \circ \alpha^{-1}$ is an injective normal endomorphism of $G \ne 1$. It is not nilpotent, so by the dichotomy it is an automorphism. Hence $h = (h \circ \alpha^{-1}) \circ \alpha$ is an automorphism.

(b) Let $V_4 = \langle a \rangle \times \langle b \rangle$. Let $f(a) = e$, $f(b) = a$; then $f \circ f = 0$. Let $\alpha$ exchange $a$ and $b$; it is an automorphism. All endomorphisms of $V_4$ are normal and all sums are defined. Now $(f + \alpha)(a) = e \cdot b = b$ and $(f + \alpha)(b) = a \cdot a = e$. So $f + \alpha$ kills $b$ and is not an automorphism. In the proof of (a), what fails is the step "not injective, hence nilpotent": here $f \circ \alpha^{-1}$ sends $a \mapsto a$ and $b \mapsto e$, a projection.

**Techniques.** None from the registry. The key step iterates the relation $a(x) = x^{-1}$ until a power of the nilpotent map $a$ is reached, as in Proof B of the theorem on sums of nilpotents.

**Where else.** [[grp.series.sum-of-nilpotent-normal-endomorphisms.proof-kernel-of-one-summand-is-fixed-by-the-other]]; Exercise 10 (c), where the statement is $p \nmid m + m'$; [[grp.series.krull-remak-schmidt]], whose exchange step needs that the normal endomorphisms of an indecomposable factor that are not automorphisms cannot add up to one.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $A$ be a finite abelian group, written multiplicatively, let $p$ be a prime, and let $f_p : A \to A$ be the map $x \mapsto x^p$.

- (a) Find the Fitting decomposition of $A$ for $f_p$, and the least $n$ from which the kernels and images of the powers of $f_p$ are constant, for $A = C_{12}$ and for $A = C_4 \times C_6$, each with $p = 2, 3, 5$.
- (b) Describe the stable kernel, the stable image and the least $n$ for general $A$ and $p$, in terms of the orders of elements. Prove your description.
- (c) What does (b), applied to one prime after another, say about $A$?
- (d) What changes if $p$ is replaced by an arbitrary integer $m \ge 1$?

<details>
<summary>Solution</summary>

(a) Write $K$ for the stable kernel and $H$ for the stable image.

| $A$ | $p$ | $n$ | order of $K$ | order of $H$ |
|---|---|---|---|---|
| $C_{12}$ | $2$ | $2$ | $4$ | $3$ |
| $C_{12}$ | $3$ | $1$ | $3$ | $4$ |
| $C_{12}$ | $5$ | $0$ | $1$ | $12$ |
| $C_4 \times C_6$ | $2$ | $2$ | $8$ | $3$ |
| $C_4 \times C_6$ | $3$ | $1$ | $3$ | $8$ |
| $C_4 \times C_6$ | $5$ | $0$ | $1$ | $24$ |

For $C_{12}$ these are rows of [[grp.series.eg-power-maps-on-cyclic-groups]]. In $C_4 \times C_6$ with $p = 2$: $f_2^j(x) = x^{2^j}$, and the elements with $x^2 = e$ number $2 \cdot 2 = 4$, those with $x^4 = e$ number $4 \cdot 2 = 8$, and $x^8 = e$ has the same $8$ solutions. With $p = 3$: $x^3 = e$ and $x^9 = e$ both have $3$ solutions. With $p = 5$: $f_5$ is injective, since no element has order $5$.

(b) *Conjecture from the table.* $K$ is the set $A_p$ of elements whose order is a power of $p$; $H$ is the set $A_{p'}$ of elements whose order is not divisible by $p$; and the least $n$ is given by $p^n = $ the largest order of an element of $A_p$.

*Proof.* $f_p$ is an endomorphism because $A$ is abelian, and it is normal for the same reason; $A$ is finite, so Fitting's lemma applies. Since $f_p^j(x) = x^{p^j}$,

$$\ker f_p^j = \lbrace x \in A : x^{p^j} = e \rbrace ,$$

and $K$ is the union of these, which is the set of elements whose order divides some power of $p$: $K = A_p$. Let $p^n$ be the largest order of an element of $A_p$. Then $\ker f_p^n = A_p$, while $\ker f_p^{n-1}$ misses an element of order $p^n$ (if $n \ge 1$). So the kernels stop exactly at $n$, and the images stop at the same step because $|\operatorname{im} f_p^j| = |A| / |\ker f_p^j|$.

By Fitting's lemma $A = H \times K$ and $f_p$ is injective on $H$. Let $h \in H$. If $p$ divided the order $d$ of $h$, then $h^{d/p}$ would be an element of $H$ of order $p$, so a non-identity element of $H \cap \ker f_p$; so $p \nmid d$, and $H \subseteq A_{p'}$. Conversely let $x \in A_{p'}$ have order $d$ with $p \nmid d$, and write $x = hk$ with $h \in H$, $k \in K$. Then $e = x^d = h^d k^d$, so $k^d = h^{-d} \in H \cap K = 1$. The order of $k$ divides $d$ and is a power of $p$, so it is $1$: $k = e$ and $x = h \in H$. So $H = A_{p'}$.

(c) For every prime $p$, $A = A_p \times A_{p'}$: the elements of $p$-power order and the elements of order prime to $p$ are subgroups, and $A$ is their direct product. Applying the same to $A_{p'}$ and a second prime $q$, and so on through the primes dividing $|A|$ (the orders fall, so this ends), gives

$$A = A_{p_1} \times A_{p_2} \times \cdots \times A_{p_t} ,$$

the decomposition of a finite abelian group into its primary parts ([[grp.abelian.primary-decomposition]]). So Fitting's lemma for the power maps is another route to that theorem. At each step one checks that the $q$-part of $A_{p'}$ is $A_q$, which holds because an element of $q$-power order has order prime to $p$.

(d) For $f_m : x \mapsto x^m$ the same proof gives: $K$ is the set of elements whose order divides a power of $m$, which is the product of the $A_p$ over the primes $p$ dividing $m$; $H$ is the set of elements of order coprime to $m$, the product of the other $A_p$; and the least $n$ is the least $j$ such that $m^j$ is divisible by the order of every element of $K$. For cyclic $A$ this is the rule of [[grp.series.eg-power-maps-on-cyclic-groups]].

*What else a reader might find.* The projection of $A$ onto $A_{p'}$ along $A_p$ is itself a power map $x \mapsto x^c$, for any $c$ with $c \equiv 0$ modulo the order of $A_p$ and $c \equiv 1$ modulo the order of $A_{p'}$; this is how [[grp.abelian.primary-decomposition.proof-bezout-idempotents]] proceeds. For a non-abelian group $x \mapsto x^p$ need not be an endomorphism, and the elements of $p$-power order need not form a subgroup ([[grp.abelian.false-primary-parts-nonabelian]]).

**Techniques.** [[tech.tabulate-and-guess]] for (a) and the conjecture; [[tech.iterate-until-the-chain-stabilises]], through Fitting's lemma, for the proof.

**Where else.** [[grp.abelian.primary-decomposition]]; [[grp.abelian.coprime-splitting]]; [[grp.abelian.subgroup-and-quotient-types.proof-kernels-and-images-of-powers]], which also reads the structure of an abelian group from the kernels and images of power maps.

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Let $f$ be a normal endomorphism of a group $G$. Write $[x, y] = x y x^{-1} y^{-1}$, and $G'$ for the subgroup generated by all $[x, y]$.

- (a) Prove that $f(f(d)) = f(d)$ for every $d \in G'$.
- (b) Prove that if $f$ is nilpotent, then $f(G') = 1$ and $\operatorname{im} f \le Z(G)$.
- (c) Let $G$ be indecomposable with Max-n and Min-n, and suppose that $Z(G) = 1$ or $G' = G$. Determine all normal endomorphisms of $G$. What does this give for $S_n$ with $n \ge 3$?

<details>
<summary>Solution</summary>

(a) Let $x, y \in G$. Because $f$ is normal, $f(x y x^{-1}) = x f(y) x^{-1}$, so

$$f([x, y]) = f(x y x^{-1})\, f(y)^{-1} = x\, f(y)\, x^{-1} f(y)^{-1} = [x, f(y)] . \qquad (\ast)$$

Because $f$ is a homomorphism, $f([x, y]) = [f(x), f(y)]$. Apply $(\ast)$ with $f(x)$ in place of $x$: $f([f(x), y]) = [f(x), f(y)]$. Also, by the same computation in the other variable, $f([x, y]) = f(x)\, f(y x^{-1} y^{-1}) = f(x)\, y f(x)^{-1} y^{-1} = [f(x), y]$. Therefore

$$f\big(f([x, y])\big) = f\big([f(x), y]\big) = [f(x), f(y)] = f([x, y]) .$$

So $f \circ f$ and $f$ agree on every commutator. Both are homomorphisms, so they agree on the subgroup $G'$ generated by the commutators.

(b) Let $f^m = 0$ with $m \ge 1$. By (a), for $d \in G'$ we have $f^2(d) = f(d)$, hence $f^{j}(d) = f(d)$ for every $j \ge 1$ by induction ($f^{j+1}(d) = f^{j-1}(f^2(d)) = f^{j-1}(f(d)) = f^j(d)$). So $f(d) = f^m(d) = e$: $f(G') = 1$. Now let $x, y \in G$. By $(\ast)$, $[x, f(y)] = f([x, y]) = e$, so $f(y)$ commutes with $x$. As $x$ is arbitrary, $f(y) \in Z(G)$.

(c) **Answer.** Only $0$ and $\mathrm{id}$.

Let $f$ be a normal endomorphism. By [[grp.series.indecomposable-normal-endomorphisms]] it is nilpotent or an automorphism.

If $f$ is nilpotent, then by (b) $\operatorname{im} f \le Z(G)$ and $f(G') = 1$. If $Z(G) = 1$ the first gives $f = 0$; if $G' = G$ the second does.

If $f$ is an automorphism, then $g^{-1}f(g) \in Z(G)$ for all $g$ (part 3 of [[grp.series.normal-endomorphism-properties]]); if $Z(G) = 1$ this gives $f = \mathrm{id}$. If $G' = G$, then by (a) $f(f(x)) = f(x)$ for all $x \in G$, and since $f$ is injective, $f(x) = x$.

For $n \ge 3$ the group $S_n$ is finite, indecomposable ([[grp.series.decomposition-of-dihedral-groups]], part 3) and has trivial centre ([[grp.permutations.centre-of-sn]]). So its only normal endomorphisms are $0$ and the identity. The same holds for every finite simple non-abelian group, by either hypothesis.

*A remark.* Part (a) says more when $G' = G$, with no other hypothesis: every normal endomorphism of a perfect group is idempotent, so by [[grp.series.direct-factors-and-idempotents]] it is the projection onto a direct factor. And part (b) explains the shape found in Exercise 5: a nilpotent normal endomorphism is a homomorphism from $G$ to $Z(G)$ that kills $G'$.

**Techniques.** [[tech.evaluate-a-product-two-ways]]: $f([x, y])$ is computed once with normality in each variable and once as the image of a commutator. [[tech.translate-into-commutator-language]] in (b): "$f(y)$ is central" is read as "$[x, f(y)] = e$ for all $x$".

**Where else.** [[grp.series.normal-endomorphism-properties.proof-conjugate-and-compare]]; [[grp.series.unique-decomposition-without-central-automorphisms]], where a trivial centre or a trivial abelian quotient again leaves no room; [[grp.solvable.commutator-identities]].

</details>

<!-- unit: kind=exercise id=x.grp.series.fitting-lemma.16 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 16.** Let $V_4 = \lbrace e, a, b, ab \rbrace$.

- (a) Of its $16$ endomorphisms, how many are automorphisms, how many are nilpotent, and how many are neither?
- (b) How many ordered pairs $(f, g)$ of different nilpotent endomorphisms, both other than $0$, have a sum $f + g$ that is an automorphism?

<details>
<summary>Solution</summary>

**Answer.** (a) $6$ automorphisms, $4$ nilpotent, $6$ neither. (b) All $6$ such pairs.

Every element of $V_4$ other than $e$ has order $2$, so $V_4$ is a vector space of dimension $2$ over the field $\mathbb{F}_2$ with two elements, its subgroups are its subspaces and its endomorphisms are the linear maps: $2 \times 2$ matrices over $\mathbb{F}_2$, of which there are $2^4 = 16$.

(a) *Automorphisms.* An automorphism sends $a$ to one of the three elements other than $e$ and $b$ to one of the two remaining ones, and every such choice gives an automorphism; so there are $6$.

*Nilpotent.* Let $f \ne 0$ be nilpotent. It is not injective, so its kernel has order $2$ or $4$, and not $4$ since $f \ne 0$. So $\ker f = \lbrace e, c \rbrace$ for one of the three elements $c \ne e$, and $\operatorname{im} f$ has order $2$. If $\operatorname{im} f$ were $\lbrace e, c' \rbrace$ with $c' \ne c$, then $f(c') \ne e$, so $f(c') = c'$ and no power of $f$ would kill $c'$. So $\operatorname{im} f = \ker f = \lbrace e, c \rbrace$, and $f$ is the map

$$N_c : \quad c \mapsto e, \qquad x \mapsto c \ \text{ for } x \notin \lbrace e, c \rbrace .$$

Each $N_c$ is an endomorphism (it is the quotient map onto $V_4 / \langle c \rangle$, a group of order $2$, followed by the isomorphism of that group with $\langle c \rangle$), and $N_c \circ N_c = 0$. So the nilpotent endomorphisms are $0$, $N_a$, $N_b$, $N_{ab}$: four.

*Neither.* $16 - 6 - 4 = 6$. These are the endomorphisms with kernel $\langle c \rangle$ and image $\langle c' \rangle$, $c' \ne c$; each satisfies $f \circ f = f$ and is a projection onto $\langle c' \rangle$ along $\langle c \rangle$.

(b) Let $c \ne d$ be two of the three elements other than $e$; the third is $cd$. Then

$$(N_c + N_d)(c) = e \cdot d = d, \qquad (N_c + N_d)(d) = c \cdot e = c, \qquad (N_c + N_d)(cd) = c \cdot d = cd .$$

So $N_c + N_d$ exchanges $c$ and $d$ and fixes $cd$: an automorphism. There are $3 \cdot 2 = 6$ ordered pairs $(c, d)$, and all of them work. (And $N_c + N_c = 0$.)

So in $V_4$ the sum of two different non-zero nilpotent endomorphisms is never nilpotent. This is the opposite of what happens in an indecomposable group.

**Techniques.** [[tech.do-linear-algebra-over-fp]]: $V_4$ is read as a plane over $\mathbb{F}_2$.

**Where else.** [[grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent]]; [[grp.series.eg-idempotent-endomorphisms-of-small-groups]], which counts the $8$ idempotent endomorphisms of $V_4$ (the $6$ here, with $0$ and $\mathrm{id}$); [[grp.products.endomorphisms-as-matrices]].

</details>

## Techniques in this lesson

**[[tech.iterate-until-the-chain-stabilises]]: form the kernels and the images of the powers of an endomorphism and let a chain condition stop them.** This is the whole of [[grp.series.endomorphism-chains-stabilise]] and the first step of Proof A of Fitting's lemma; Exercises 6, 11 and 14 use it. Where else: [[grp.series.endomorphisms-under-chain-conditions]], where one chain at a time is followed; [[grp.series.direct-decomposition-exists]], with the factors of repeated splittings in place of kernels and images; [[grp.series.composition-series-iff-chain-conditions]].

**[[tech.dualise-the-statement]]: exchange kernels with images, ascending with descending, injective with surjective.** The two halves of part 4 of the theorem on the two chains are mirror images, and so are the two witnesses $\mathbb{Z}$ and $\mathbb{Z}(p^\infty)$. The mirror does not preserve normality: kernels are always normal and images need not be, and that asymmetry is the reason for the word "normal" in the lesson (Exercise 11). Where else: [[grp.series.endomorphisms-under-chain-conditions]]; [[grp.series.max-and-min-are-independent]].

**[[tech.ask-what-the-proof-used]]: mark where each hypothesis enters.** The list under Fitting's lemma assigns one half of the conclusion to each chain condition and two jobs to normality; Exercise 7 finds the flaw by looking where normality should have been used, and Exercise 8 states what remains when it is removed. Where else: [[grp.series.direct-factors-and-idempotents]], part 2, which does the same for idempotent endomorphisms; [[grp.actions.orbit-stabiliser]].

**[[tech.recognise-a-product-from-inside]]: two subgroups with product $G$ and intersection $1$, and the question which of them is normal.** The conclusion of Fitting's lemma is reached this way, and Exercise 8 gets a semidirect product from the same data with one normal subgroup fewer. Where else: [[grp.products.internal-direct-product]]; [[grp.products.internal-semidirect-product]]; [[grp.series.indecomposable-group]].

**[[tech.compare-sizes-to-force-equality]]: prove a surjection of a finite set to itself, or an inclusion between sets of equal size, and let the count finish.** Proof B of Fitting's lemma uses it twice, and Proof B of the theorem on linear maps does the same with dimensions. Where else: [[grp.products.crt]]; [[grp.abelian.coprime-splitting.proof-count-kernel-and-image]].

**[[tech.evaluate-a-product-two-ways]]: compute one element by two rules and compare.** Part 3 of the theorem on properties ($f(g x g^{-1})$ as a homomorphism and as a normal map), part 1 of the theorem on sums ($s(xy)$ against $s(x)s(y)$), the step $a \circ b = b \circ a$ in Proof A of the theorem on sums of nilpotents ($a \circ (a+b)$ against $(a+b) \circ a$), and Exercise 15 ($f([x,y])$ in three ways). Where else: [[grp.solvable.commutator-identities]]; [[grp.products.internal-direct-product-equivalents]].

**[[tech.expand-a-power-of-a-sum-of-commuting-nilpotents]] (proposed): expand $(a + b)^m$ into the $2^m$ composites of $a$'s and $b$'s; if $a$ and $b$ commute and are nilpotent, every composite vanishes once $m$ is large.** Proof A of [[grp.series.sum-of-nilpotent-normal-endomorphisms]]. The false statement [[grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent]] shows the move failing when the two maps do not commute. Where else: [[grp.series.krull-remak-schmidt]], which uses the result; the registry technique nearest to it is [[tech.expand-one-plus-nilpotent-binomially]], where one of the two summands is the identity.

**[[tech.carry-over-by-analogy]]: replace each term by its analogue and reread the proof.** The operator form of Fitting's lemma is Proof A reread with normal $W$-subgroups, and the theorem on linear maps is that form for a vector space; the pair runs the analogy in the other direction, from a matrix to a group. Where else: [[grp.series.operator-jordan-holder]]; [[grp.series.dimension-from-jordan-holder]]; [[grp.series.chief-series]].

**[[tech.list-the-possible-kernels]]** (Exercise 5: the kernel and the image of a normal endomorphism are normal subgroups, and $S_3$, $D_4$, $Q_8$ have few), **[[tech.pin-down-a-map-by-generator-images]]** (Exercise 10), **[[tech.tabulate-and-guess]]** (Exercise 14), **[[tech.translate-into-commutator-language]]** (Exercise 15) and **[[tech.do-linear-algebra-over-fp]]** (Exercise 16) are each used once, as named in the solutions. Where else: [[grp.homs.simple-group]]; [[grp.homs.aut-of-cyclic]]; [[grp.solvable.derived-subgroup]].

**[[tech.drop-a-hypothesis]], [[tech.search-the-small-groups-first]] and [[tech.test-against-infinite-groups]].** Each hypothesis of Fitting's lemma is dropped in turn: normality ($S_3$), Min-n ($\mathbb{Z}$), Max-n ($\mathbb{Z}(p^\infty)$); "indecomposable" is dropped from the theorem on sums ($V_4$). The witnesses are $C_4$, $V_4$ and $S_3$, each with the reason why no smaller group will do. Where else: [[grp.zoo.counterexamples]]; [[grp.series.false-endomorphism-theorem-with-the-conditions-exchanged]].

Exercises 1, 2, 4, 9, 12 and 13 use no registry technique.

## Connections

- **What the lesson uses.** The chain conditions and the first theorem on endomorphisms come from [[grp.series.chain-conditions]] and [[grp.series.endomorphisms-under-chain-conditions]]; the theorem on the two chains is that theorem's Proof A applied to kernels and images at once. Normal endomorphisms were introduced in [[grp.series.direct-factors-and-idempotents]], where the idempotent ones are shown to be the projections onto direct factors. Indecomposable groups are those of [[grp.series.indecomposable-group]]. The operator form rests on [[grp.series.operator-group]] and [[grp.series.special-cases-of-operators]].
- **The idempotent case.** For a normal endomorphism with $f \circ f = f$ both chains are constant from the first step, and Fitting's lemma with $n = 1$ is part 1 of the theorem on idempotents; there no chain condition is needed, because nothing has to be stopped. Fitting's lemma says that under the chain conditions every normal endomorphism behaves, after enough iterations, like a projection on which an automorphism and a nilpotent map have been superposed.
- **The abelian and linear cases.** In an abelian group every endomorphism is normal and every sum is defined, and the endomorphisms form a ring. For a finite-dimensional vector space the lemma is [[grp.series.fitting-decomposition-of-a-linear-map]]. For the power maps of a finite abelian group it gives the primary decomposition ([[grp.abelian.primary-decomposition]], Exercise 14); the proof there by idempotent power maps ([[grp.abelian.primary-decomposition.proof-bezout-idempotents]]) constructs directly the projections that Fitting's lemma finds by iteration.
- **What uses it.** The next lesson. [[grp.series.krull-remak-schmidt]] compares two Remak decompositions of a group with both chain conditions. Its exchange step ([[grp.series.exchange-property]]) restricts the projections of one decomposition to an indecomposable factor of the other; they add up to the identity there, so by [[grp.series.sum-of-nilpotent-normal-endomorphisms]] one of them is not nilpotent, and by [[grp.series.indecomposable-normal-endomorphisms]] it is an automorphism. The normal automorphisms themselves, which by Exercise 4 are the maps $x \mapsto x\,z(x)$ with $z : G \to Z(G)$ a homomorphism, are the central automorphisms of [[grp.series.central-automorphism]].
- **Easily confused.** A normal endomorphism is more than an endomorphism with normal image. The image of a normal endomorphism is normal but need not be a direct factor; under both chain conditions the image of a sufficiently high power is. For an arbitrary endomorphism of a finite group the stable image and stable kernel give a semidirect product, which is direct exactly when the stable image is normal. "Nilpotent endomorphism" has nothing to do with nilpotent groups ([[grp.nilpotent.nilpotent-group]]). The sum of two endomorphisms is not always defined, and "$f + f$" is defined only when $\operatorname{im} f$ is abelian.
- **Looked for and not found.** A second idea for the dichotomy, which seems to be Fitting's lemma and nothing else. A witness showing that "normal" is needed in the theorem on sums of nilpotents: the script found none among the indecomposable groups it tries, and the writer does not know whether one exists. A witness showing that the chain conditions are needed in that same theorem: the endomorphism rings of $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{Z}(p^\infty)$ have no nilpotent elements except $0$, so these groups do not provide one.

## Check record

Written 9 December 2026. **Mathematics review, 10 December 2026.** Re-derived the arguments and checked linear maps, finite endomorphisms and power maps with `lessons/audit/cas/sage/fitting_lemma.py`. Corrected the scope of the operator hypothesis, the power-map and image-normality claims, and the hypotheses needed for the stable splitting.

**Script.** `checks/fitting_lemma.py` is plain Python with its own permutation arithmetic. It finds every endomorphism of a finite group by trying every assignment of images to a generating set, and tests normality, kernels, images and powers directly. It asserts:

- for the pair: the images and kernels of $T$, $T^2$, $T^3$ and of $x \mapsto x^2$ and its powers on $C_{12}$, and the action on each piece;
- for the examples: the table of $x \mapsto x^k$ on $C_n$ and the rule for all $n \le 40$, $0 \le k \le n$; the counts $16/16$, $10/2$, $36/8$, $28/8$ of endomorphisms and normal endomorphisms of $V_4$, $S_3$, $D_4$, $Q_8$, that $D_5$, $A_4$, $S_4$ have only $0$ and the identity, and that the normal endomorphisms of $D_4$ and $Q_8$ are exactly the maps $z$ and $\mathrm{id} + z$; that $\mathrm{id} + z$ is a normal endomorphism with central kernel for every homomorphism $z$ to the centre in eight groups, and the example in $D_4$; the projections of $S_3 \times C_2$; the endomorphism $\varphi$ of $S_3 \times C_4$ with its image, kernel, stable image and stable kernel; the matrices $A$, $N$ and the matrix $B$ of Exercise 12; the endomorphism $\rho$ of $S_3$;
- for the false statements with `check=script`: the witnesses in $S_3$, $C_4$ and $V_4$, and that no group of order $1$, $2$ or $3$ has a non-zero nilpotent endomorphism;
- for Exercises 1, 3, 5, 7, 8, 9, 10, 12, 13, 14 and 16: the answers and witnesses given. For Exercise 3 this covers the witnesses of (a), (c) and (f) and, on instances, (b) and (d). For Exercise 9 the script confirms on the groups $C_1, \dots, C_7$, $V_4$, $S_3$ that no endomorphism has three strict steps. For Exercise 10 it checks $C_4$, $C_8$, $C_9$, $C_5$, $C_7$ and the witness in $C_6$. For Exercise 13 it checks (a) on its indecomposable groups and the witness of (b). For Exercise 14 it checks the description of the two factors and of the least $n$ on six abelian groups for $p = 2, 3, 5$.

**Tested on instances, and not marked `script`.** The script runs through $28$ finite groups of orders up to $24$ (cyclic groups, $V_4$, $S_3$, $D_4$, $Q_8$, $C_4 \times C_2$, $C_2^3$, $C_3 \times C_3$, $D_5$, $D_6$, $A_4$, $S_3 \times C_2$, the dicyclic group of order $12$, four groups of order $16$, $S_4$, $S_3 \times C_4$) and tests:

- [[grp.series.normal-endomorphism-properties]] for every normal endomorphism, and the criterion of part 3 for every endomorphism;
- [[grp.series.endomorphism-chains-stabilise]] and [[grp.series.fitting-lemma]] for every endomorphism: the semidirect decomposition of Exercise 8 always, and normality of all images and of the stable image when the endomorphism is normal;
- [[grp.series.indecomposable-normal-endomorphisms]] in the $18$ indecomposable groups of the list, and its converse in the others;
- [[grp.series.sum-of-endomorphisms]], parts 1 and 2, for all pairs of endomorphisms of nine groups;
- [[grp.series.sum-of-nilpotent-normal-endomorphisms]] for all pairs of nilpotent normal endomorphisms with commuting images in the $18$ indecomposable groups;
- Exercise 4 (normal automorphisms are those inducing the identity modulo the centre) and Exercise 15 (a) and (b), for every normal endomorphism of the $28$ groups.

It also searches the $18$ indecomposable groups for two nilpotent endomorphisms, not both normal, with a defined sum that is not nilpotent, and reports that it found none.

**Not checked by the script.** Everything about infinite groups: [[grp.series.false-fitting-without-chain-conditions]], Exercise 11, and the general theorems beyond finite groups. The operator form and the theorem on linear maps, apart from the four matrices. Part 3 of Fitting's lemma (uniqueness of the pair). The claims "order $N$ is least" are argued in the text and are supported by the script only where stated above. The general theorems stand on their proofs alone.

**Departures from the plan.**

- A theorem is added, [[grp.series.normal-endomorphism-properties]], with a proof. The plan puts its claims (images and kernels of powers are normal; $g^{-1}f(g)$ centralises the image) in the gist of the definition; they need proof, so they are a unit of their own. It also adds composites, inverses, and the converse in part 3. The definition unit also defines nilpotent endomorphisms, which no plan unit does.
- [[grp.series.endomorphism-chains-stabilise]] has two parts more than the plan: "once stopped, always stopped", and part 4, which says exactly what each chain gives. The plan states the theorem for a normal endomorphism; here only the statements about normality of images and about Min-n assume that, and the rest is stated for every endomorphism.
- [[grp.series.fitting-lemma]]: part 3 (the two factors do not depend on $n$ and are the only pair of their kind) is added.
- A theorem is added, [[grp.series.fitting-lemma-with-operators]]. The plan's proof of the theorem on linear maps says "run the same proof" for a vector space with the scalars as operators; that needs an operator form of the lemma, since a vector space over an infinite field does not satisfy the chain conditions as a bare group.
- [[grp.series.indecomposable-normal-endomorphisms]]: "exactly one", the two consequences and the converse are added.
- [[grp.series.sum-of-nilpotent-normal-endomorphisms]]: the plan's idea line says that $f h^{-1}$ and $g h^{-1}$ "would be nilpotent normal endomorphisms". That they are nilpotent does not follow from $f$ and $g$ being nilpotent, because $f$ and $h^{-1}$ need not commute; the proof gets it from the dichotomy, and says so. The expansion is done into $2^m$ composites, without binomial coefficients, so that no sum of a term with itself is formed. A second proof is added (`proof-kernel-of-one-summand-is-fixed-by-the-other`).
- [[grp.series.fitting-decomposition-of-a-linear-map]]: the bound $n \le d$ and the behaviour of $T$ on the two summands are added.
- The pair is not the plan's. The plan sets the matrix with rows $(1\,1\,0)$, $(0\,1\,0)$, $(0\,0\,0)$ beside $x \mapsto x^3$ on $C_{12}$; in both the first power already splits. The pair here uses a matrix and a map for which the first power fails and the second succeeds, so that the need to iterate is visible. The plan's two cases are kept, as the matrix $A$ of [[grp.series.eg-fitting-decomposition-of-two-matrices]] and as a row of [[grp.series.eg-power-maps-on-cyclic-groups]]. The plan's example "a $3 \times 3$ matrix with eigenvalues $0, 0, 2$" is the matrix of the pair and the matrix of Exercise 12.
- [[grp.series.false-fitting-for-arbitrary-endomorphisms]] is worded with "$n$ so large that the chains are constant", because with $n = 0$ the plan's wording is true for every endomorphism ($G = G \times 1$).
- A false statement is added, [[grp.series.false-sum-of-nilpotent-endomorphisms-is-nilpotent]], and an example, [[grp.series.eg-fitting-factor-that-is-a-twisted-copy-of-s3]].
- Exercise themes of the plan not set as written. "The image and kernel of a normal endomorphism are normal; $g^{-1}f(g)$ centralises the image" is the added theorem; Exercise 3 asks neighbouring statements. "Prove Fitting's lemma for finite groups by counting" is Proof B; Exercises 7 and 8 ask where normality is used. "Every normal endomorphism of a finite indecomposable group is nilpotent or an automorphism" is a theorem; its direct form for cyclic groups is Exercise 10. "The criterion for the pointwise product" is a theorem; the ring of endomorphisms of an abelian group is Exercise 10 (a). "The composite of two normal endomorphisms is normal; the inverse of a normal automorphism is normal" are part 1 of the added theorem. "The normal endomorphisms that are not automorphisms are closed under those sums that are defined" is the theorem on sums of nilpotents; Exercise 13 asks the neighbouring statement about a nilpotent plus an automorphism. "A surjective normal endomorphism of a group with Max-n is an automorphism" is part 1 of [[grp.series.endomorphisms-under-chain-conditions]], which needs no normality; Exercise 11 sets the dual, where normality is needed, and points to the Hopf property. The example hunt asks for three strict steps in place of two.
- Exercises 15 and 16 are not in the plan.
- The `assumes` list is not the plan's: `grp.cosets.product-formula`, `grp.cosets.centraliser`, `grp.homs.kernel-normal` and the units used by the exercises are added.
- Of the plan's six technique ids only `tech.count-two-ways` is in the registry, and the lesson does not use it: Proof B compares sizes and does not count one set in two ways. Registry ids are used for the others (`tech.iterate-until-the-chain-stabilises` for `tech.stabilise-a-chain` and `tech.kernels-of-powers`, `tech.carry-over-by-analogy` for `tech.read-linear-algebra-as-group-theory`), and `tech.expand-a-power-of-a-sum-of-commuting-nilpotents` is proposed for `tech.commuting-nilpotents-binomial`. `tech.projection-endomorphisms` has no counterpart here.
