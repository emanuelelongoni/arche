---
id: lesson.grp.homs.isomorphisms
title: Isomorphisms and what they preserve
cluster: grp.homs
state: draft
assumes:
  - id: grp.homs.homomorphism
    reason: Every statement here is about homomorphisms. The proofs use that a homomorphism sends e to e, inverses to inverses and a^k to f(a)^k, and that a homomorphism with trivial kernel is injective.
  - id: grp.foundations.order-of-element
    reason: Both proofs of part 2 of the theorem on invariants use that a^k = e exactly when the order of a divides k, or that the order is the least positive such k.
  - id: grp.foundations.cyclic-classification
    reason: The definition of isomorphism classes uses it to justify the name "the cyclic group of order n"; Exercises 5 and 13 use it to recognise a cyclic group.
  - id: grp.cosets.centre
    reason: Part 4 of the theorem on invariants, the false statement about centres and Exercise 8 are about the centre.
  - id: grp.cosets.normal-subgroup
    reason: Part 5 of the theorem on invariants says that an isomorphism carries normal subgroups to normal subgroups; Exercise 10 compares a normal and a non-normal subgroup.
  - id: grp.cosets.lagrange
    reason: Exercises 5, 7, 11 and 13 use that the order of an element or subgroup divides the order of a finite group.
  - id: grp.cosets.prime-order-cyclic
    reason: The false statement that groups of equal order are isomorphic uses that a group of prime order is cyclic, to say that no witness has fewer than 4 elements.
  - id: grp.cosets.quotient-group
    reason: The theorem on models of the circle is about the quotient group R/Z, whose elements are the cosets t + Z.
  - id: grp.order.equivalence-and-partition
    reason: The theorem that being isomorphic is an equivalence relation is used to split a set of groups into isomorphism classes.
  - id: grp.zoo.dn
    reason: Proof A that D_3 is isomorphic to S_3 uses the normal form s^i r^k of the elements of D_3 and the relation s r s^-1 = r^-1; Proof B uses the normal form to derive the formula of part 1; Exercises 6 and 7 use the same normal form and relation in D_3, and Exercise 11 in D_4.
  - id: grp.zoo.q8
    reason: The example of telling groups apart and the example of conditions that fix a group up to isomorphism compute in Q_8 = {±1, ±i, ±j, ±k}; Exercises 1, 5(c) and 11 count in Q_8, and Exercise 16 uses Q_8 x C_2.
  - id: grp.zoo.circle
    reason: The theorem on models of the circle compares the unit circle in the complex plane with SO_2(R) and R/Z.
  - id: grp.zoo.v4
    reason: The example of telling groups apart, the false statement on equal orders and Exercises 4, 5(d), 10 and 13 compare groups with the Klein four-group V_4 = {e, a, b, ab}.
  - id: grp.zoo.d4
    reason: The example of telling groups apart and Exercises 1, 5(c) and 11 count elements and subgroups in D_4, the symmetries of a square; the false statement that D_n is isomorphic to S_n takes D_4 as its witness.
  - id: grp.zoo.heisenberg-p
    reason: The witness to the false statement on equal counts of elements of each order is the unitriangular group over Z/3.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: Exercises 7 and 10 use that conjugating a permutation renames the points in its cycles.
  - id: grp.permutations.sign
    reason: Exercise 8(a) uses the sign of a permutation as a surjective homomorphism from S_3 onto {1, -1}.
  - id: grp.foundations.transport-of-structure
    reason: The example of R/Z as an interval and the remark on why isomorphism classes are not sets carry a group operation along a bijection.
  - id: grp.products.direct-product
    reason: A forward reference, used only as a source of concrete groups with the product taken coordinate by coordinate. Exercise 1 counts orders in C_4 x C_2 and C_2 x C_2 x C_2, the false statement on equal counts of orders uses C_3 x C_3 x C_3, Exercise 8(c) computes the centre of C_2 x S_3, and Exercise 16 uses C_4 x C_4, Q_8 x C_2 and C_6 x C_2.
techniques: [tech.transport-structure-along-an-isomorphism, tech.distinguish-by-an-invariant, tech.identify-by-a-faithful-action-and-order, tech.compare-sizes-to-force-equality, tech.count-elements-by-order, tech.check-well-definedness, tech.rewrite-to-a-normal-form, tech.define-on-generators-and-check-relations, tech.pin-down-a-map-by-generator-images, tech.check-on-generators, tech.split-cases-by-largest-element-order, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.test-against-infinite-groups]
connections:
  - from: grp.homs.isomorphic-groups
    rel: equivalent-to
    to: grp.foundations.isomorphic-groups
    reason: Both define an isomorphism as a bijection f with f(ab) = f(a)f(b). The unit here adds isomorphism classes and the meaning of "unique up to isomorphism".
  - from: grp.homs.isomorphism-invariants
    rel: generalises
    to: grp.foundations.isomorphism-preserves-order
    reason: Parts 2 and 3 of the theorem here are that statement (orders of elements, commutativity, being cyclic); parts 4, 5 and 6 add the centre, the subgroups with their orders, indices and normality, and the set of squares.
  - from: grp.homs.d3-is-s3
    rel: contrasts-with
    to: grp.permutations.cayley
    reason: Cayley's theorem embeds D_3 in S_6, through the action of D_3 on its own six elements; the action on the three vertices embeds D_3 in S_3, and that embedding is onto.
  - from: grp.homs.first-isomorphism
    rel: illuminates
    to: grp.homs.circle-models
    reason: t -> exp(2 pi i t) is a surjective homomorphism from (R, +) onto the unit circle with kernel Z, so the first isomorphism theorem gives the isomorphism from R/Z to the circle without the separate check, made here, that the rule on cosets is well defined.
  - from: grp.homs.false-same-order-isomorphic
    rel: equivalent-to
    to: grp.foundations.false-same-order-isomorphic
    reason: The same false statement with the same smallest witness, C_4 against V_4.
  - from: grp.homs.inverse-of-isomorphism
    rel: contrasts-with
    to: grp.order.order-isomorphism
    reason: The inverse of a bijective homomorphism of groups is a homomorphism, but the inverse of a bijective order-preserving map need not preserve order; the false statement on ordered sets in this lesson gives a two-element witness.
checks:
  scripts: [checks/isomorphisms.py]
  attack: {date: 2026-12-04, objections: 17, open: 0, note: "two rounds: each read the whole lesson"}
---

# Isomorphisms and what they preserve

Throughout, $G$, $H$ and $K$ are groups, written multiplicatively with identity $e$. A homomorphism $f \colon G \to H$ is a map with $f(ab) = f(a) f(b)$ for all $a, b \in G$ ([[grp.homs.homomorphism]]). From the lesson on homomorphisms we use that such a map sends $e$ to $e$, sends $a^{-1}$ to $f(a)^{-1}$, and sends $a^k$ to $f(a)^k$ for every integer $k$; and that $f$ is injective when the only element it sends to $e$ is $e$. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

## Two cases first

<!-- unit: kind=pair id=grp.homs.pair-triangle-and-powers-of-two check=attacked,script -->
**Two tables that are one table.**

*Case 1: the symmetries of a triangle and the permutations of its corners.* Label the corners of an equilateral triangle $1, 2, 3$ anticlockwise. Let $r$ be the rotation by a third of a turn anticlockwise about the centre, which carries corner $1$ to $2$, $2$ to $3$ and $3$ to $1$, and let $s$ be the reflection in the line through corner $1$ and the centre, which fixes $1$ and swaps $2$ and $3$. The triangle has six symmetries, $e, r, r^2, s, sr, sr^2$, where $sr$ means "first $r$, then $s$". Record each symmetry by what it does to the corners:

| Symmetry | $e$ | $r$ | $r^2$ | $s$ | $sr$ | $sr^2$ |
|---|---|---|---|---|---|---|
| Permutation of the corners | $e$ | $(1\,2\,3)$ | $(1\,3\,2)$ | $(2\,3)$ | $(1\,3)$ | $(1\,2)$ |

For instance $sr$ takes corner $1$ to $2$ (by $r$) and then to $3$ (by $s$), takes $3$ to $1$ and then leaves it at $1$, and takes $2$ to $3$ and then back to $2$: it is $(1\,3)$. All six permutations of the three corners appear, each once. Now multiply. Doing $s$ and then $r$ is the symmetry $rs$, which turns out to be $sr^2$: both send corner $1$ to $2$, $2$ to $1$ and fix $3$. On the other side, $(1\,2\,3)(2\,3)$ sends $1 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 1$ and $3 \mapsto 2 \mapsto 3$, so it is $(1\,2)$, the entry under $sr^2$.

Working out every product in the same way gives the multiplication table of the six symmetries. The entry in row $x$ and column $y$ is $xy$, "first $y$, then $x$":

| $\cdot$ | $e$ | $r$ | $r^2$ | $s$ | $sr$ | $sr^2$ |
|---|---|---|---|---|---|---|
| $e$ | $e$ | $r$ | $r^2$ | $s$ | $sr$ | $sr^2$ |
| $r$ | $r$ | $r^2$ | $e$ | $sr^2$ | $s$ | $sr$ |
| $r^2$ | $r^2$ | $e$ | $r$ | $sr$ | $sr^2$ | $s$ |
| $s$ | $s$ | $sr$ | $sr^2$ | $e$ | $r$ | $r^2$ |
| $sr$ | $sr$ | $sr^2$ | $s$ | $r^2$ | $e$ | $r$ |
| $sr^2$ | $sr^2$ | $s$ | $sr$ | $r$ | $r^2$ | $e$ |

*Case 2: adding modulo $4$ and multiplying modulo $5$.* Let $\mathbb{Z}/4$ be the integers modulo $4$ under addition, and let $U$ be the set with elements $1, 2, 3, 4$ of non-zero residues modulo $5$, under multiplication modulo $5$. The powers of $2$ modulo $5$ are $2^0 = 1$, $2^1 = 2$, $2^2 = 4$, $2^3 = 8 = 3$, so $k \mapsto 2^k$ is a bijection from $\mathbb{Z}/4$ to $U$. Here are the two tables, with the rows and columns of the second in the order $1, 2, 4, 3$:

| $+$ | $0$ | $1$ | $2$ | $3$ |
|---|---|---|---|---|
| $0$ | $0$ | $1$ | $2$ | $3$ |
| $1$ | $1$ | $2$ | $3$ | $0$ |
| $2$ | $2$ | $3$ | $0$ | $1$ |
| $3$ | $3$ | $0$ | $1$ | $2$ |

| $\times$ | $1$ | $2$ | $4$ | $3$ |
|---|---|---|---|---|
| $1$ | $1$ | $2$ | $4$ | $3$ |
| $2$ | $2$ | $4$ | $3$ | $1$ |
| $4$ | $4$ | $3$ | $1$ | $2$ |
| $3$ | $3$ | $1$ | $2$ | $4$ |

**Prompt.** In each case there is a bijection between two groups. Take the multiplication table of the first group (the table of the six symmetries in Case 1, the addition table in Case 2) and replace every entry, and every row and column label, by its image under the bijection. What do you get? What does that say about the bijection and products?

<details>
<summary>What the two cases share</summary>

In both cases relabelling turns the first table into the second. In Case 2, replacing $0, 1, 2, 3$ by $1, 2, 4, 3$ in the addition table gives the multiplication table entry for entry, because $2^{k + l} = 2^k \cdot 2^l$: the image of a sum is the product of the images. In Case 1, replacing each symmetry by the permutation under it in the first table turns the table of symmetries into the multiplication table of $S_3$: the bijection sends a symmetry to the permutation of the corners it causes, and doing one symmetry after another causes the composite permutation, so the image of a product is the product of the images. The check of $rs = sr^2$ against $(1\,2\,3)(2\,3) = (1\,2)$ is one entry of this.

A bijection $f$ with $f(xy) = f(x) f(y)$ for all $x, y$ is exactly a relabelling of the elements under which the table of one group becomes the table of the other. The two groups differ in the names of their elements and in nothing that the group operation can see. Such a bijection is called an isomorphism.

</details>

## Statements

<!-- unit: kind=definition id=grp.homs.isomorphic-groups check=attacked -->
**Definition (isomorphism, isomorphic groups, isomorphism class).** An *isomorphism* from $G$ to $H$ is a homomorphism $f \colon G \to H$ that is a bijection. The groups $G$ and $H$ are *isomorphic*, written $G \cong H$, if there is an isomorphism from $G$ to $H$.

- A property of groups is *invariant under isomorphism* if, whenever $G$ has it and $G \cong H$, then $H$ has it too.
- By [[grp.homs.isomorphism-equivalence]], being isomorphic is an equivalence relation on any set of groups, and its classes are called *isomorphism classes*. To say that two groups are *the same up to isomorphism* is to say that they are isomorphic.
- A list of conditions on a group *determines the group up to isomorphism*, and the group is then *essentially unique*, if some group satisfies the conditions and any two groups that satisfy them are isomorphic.
- Names attach to classes, not to single groups. *The* cyclic group of order $n$, written $C_n$, means any cyclic group of order $n$; this is a fair use of "the" because any two cyclic groups of order $n$ are isomorphic ([[grp.foundations.cyclic-classification]]). Likewise any group isomorphic to $Q_8$ is called a *quaternion group*, and any group isomorphic to $V_4$ a *Klein four-group*.

*Why "class" and not "set".* All the groups isomorphic to a given group do not form a set. Take a group $G$ and any set $x$. If $x$ is not an element of $G$, let $Y$ be the set obtained from $G$ by removing $e$ and putting $x$ in its place, and let $\beta \colon G \to Y$ send $e$ to $x$ and fix every other element; $\beta$ is a bijection. Carrying the operation of $G$ along $\beta$, that is, setting $y \ast y' = \beta\big(\beta^{-1}(y)\, \beta^{-1}(y')\big)$, makes $Y$ a group and $\beta$ an isomorphism ([[grp.foundations.transport-of-structure]]). So for every set $x$ some group isomorphic to $G$ has $x$ among its elements (if $x \in G$, the group $G$ itself). A set containing all the groups isomorphic to $G$ would then give, by taking the elements of each, a set containing every set, and there is no such set (Russell's paradox). So the relation is stated on a given set of groups, and "isomorphism class" is used as a figure of speech for "all groups isomorphic to this one". No argument in this library needs more.

<!-- unit: kind=theorem id=grp.homs.inverse-of-isomorphism check=attacked -->
**Proposition (inverses and embeddings).** Let $f \colon G \to H$ be a homomorphism.

1. If $f$ is a bijection, its inverse map $f^{-1} \colon H \to G$ is a homomorphism, so it is an isomorphism from $H$ to $G$.
2. If $f$ is injective, its image $f(G)$ is a subgroup of $H$, and the map $f_0 \colon G \to f(G)$ given by $f_0(a) = f(a)$ is an isomorphism. So an injective homomorphism (an *embedding*) identifies $G$ with the subgroup $f(G)$ of $H$.

<!-- unit: kind=theorem id=grp.homs.isomorphism-equivalence check=attacked -->
**Proposition (being isomorphic is an equivalence relation).** For all groups $G$, $H$, $K$:

1. $G \cong G$;
2. if $G \cong H$ then $H \cong G$;
3. if $G \cong H$ and $H \cong K$ then $G \cong K$.

So on any set of groups, being isomorphic is an equivalence relation, and the set is the disjoint union of its isomorphism classes ([[grp.order.equivalence-and-partition]]).

<!-- unit: kind=theorem id=grp.homs.isomorphism-invariants check=attacked -->
**Theorem (what an isomorphism preserves).** Let $f \colon G \to H$ be an isomorphism.

1. $G$ and $H$ have the same number of elements.
2. For every $a \in G$, the elements $a$ and $f(a)$ have the same order: both infinite, or both finite and equal. So for each $n \ge 1$, $f$ maps the set of elements of order $n$ in $G$ bijectively onto the set of elements of order $n$ in $H$.
3. $G$ is abelian if and only if $H$ is; $G$ is cyclic if and only if $H$ is, and if $G = \langle a \rangle$ then $H = \langle f(a) \rangle$.
4. $f(Z(G)) = Z(H)$.
5. For every subgroup $L \le G$, the image $f(L)$ is a subgroup of $H$ with the same number of elements, $[H : f(L)] = [G : L]$, and $f(L)$ is normal in $H$ if and only if $L$ is normal in $G$. The rule $L \mapsto f(L)$ is a bijection from the subgroups of $G$ to the subgroups of $H$; so $G$ and $H$ have the same number of subgroups of each order.
6. $f$ maps the set of squares $\lbrace g^2 : g \in G \rbrace$ onto the set of squares $\lbrace h^2 : h \in H \rbrace$.

Each of these is used in the same way: to show that two groups are *not* isomorphic, find one of these features on which they differ.

<!-- unit: kind=theorem id=grp.homs.d3-is-s3 check=attacked -->
**Theorem (the symmetries of a triangle are all the permutations of its corners).** Let $D_3$ be the group of the six symmetries of an equilateral triangle with corners $1, 2, 3$, with $r$ and $s$ as in Case 1, so that $r$ has order $3$, $s$ has order $2$ and $s r s^{-1} = r^{-1}$.

1. The map $\varphi \colon D_3 \to S_3$ that sends each symmetry to the permutation of the corners it causes is an isomorphism. On the elements written in the form $s^i r^k$ with $i \in \lbrace 0, 1 \rbrace$ and $k \in \lbrace 0, 1, 2 \rbrace$ it is
$$\varphi(s^i r^k) = (2\,3)^i (1\,2\,3)^k .$$
2. For $n \ge 4$, the map from $D_n$, the group of the $2n$ symmetries of a regular $n$-gon, to $S_n$ that sends a symmetry to the permutation of the $n$ corners it causes is an injective homomorphism and is not surjective, because $2n < n!$. In particular $D_n$ is not isomorphic to $S_n$ for $n \ge 4$.

<!-- unit: kind=theorem id=grp.homs.circle-models check=attacked -->
**Theorem (three models of the circle).** Let $\mathbb{T} = \lbrace z \in \mathbb{C} : z \bar z = 1 \rbrace$ be the complex numbers of modulus $1$ under multiplication ([[grp.zoo.circle]]); let $SO_2(\mathbb{R})$ be the real $2 \times 2$ matrices $A$ with $A^{\mathsf T} A = I$ and $\det A = 1$, under matrix multiplication; and let $\mathbb{R}/\mathbb{Z}$ be the quotient of the additive group of the reals by the integers ([[grp.cosets.quotient-group]]), written additively.

1. The rule $\Phi(t + \mathbb{Z}) = e^{2\pi i t}$ is a well-defined isomorphism $\Phi \colon \mathbb{R}/\mathbb{Z} \to \mathbb{T}$. Its inverse sends $e^{2\pi i t}$ to $t + \mathbb{Z}$.
2. The rule
$$\Psi(x + iy) = \begin{pmatrix} x & -y \\ y & x \end{pmatrix}$$
is an isomorphism $\Psi \colon \mathbb{T} \to SO_2(\mathbb{R})$. It sends $e^{i\theta}$ to the matrix of the rotation of the plane by the angle $\theta$.
3. Hence $\Psi \circ \Phi$, which sends $t + \mathbb{Z}$ to the rotation by $2\pi t$, is an isomorphism from $\mathbb{R}/\mathbb{Z}$ to $SO_2(\mathbb{R})$, and the three groups are isomorphic.

## Proofs

<!-- unit: kind=proof id=grp.homs.inverse-of-isomorphism.proof-pull-back-through-f of=grp.homs.inverse-of-isomorphism check=attacked -->
**Proof of the proposition on inverses and embeddings.**

*Idea.* To compare two elements of $G$, compare their images under $f$: an injective map loses nothing.

*Part 1.* Write $g = f^{-1}$; it exists because $f$ is a bijection, and it is a bijection from $H$ to $G$. Let $x, y \in H$. Since $f$ is a homomorphism,

$$f\big(g(x)\, g(y)\big) = f(g(x))\, f(g(y)) = xy = f\big(g(xy)\big).$$

So $g(x) g(y)$ and $g(xy)$ have the same image under $f$, and as $f$ is injective they are equal. So $g$ is a homomorphism, and being a bijection it is an isomorphism.

*Part 2.* The image $f(G)$ contains $e = f(e)$. If $f(a), f(b) \in f(G)$ then $f(a) f(b) = f(ab) \in f(G)$ and $f(a)^{-1} = f(a^{-1}) \in f(G)$. So $f(G)$ is a subgroup of $H$. The map $f_0$ satisfies $f_0(ab) = f(ab) = f(a) f(b) = f_0(a) f_0(b)$, so it is a homomorphism; it is injective because $f$ is, and surjective onto $f(G)$ by the definition of $f(G)$. So $f_0$ is an isomorphism. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.homs.isomorphism-equivalence.proof-identity-inverse-composite of=grp.homs.isomorphism-equivalence check=attacked -->
**Proof that being isomorphic is an equivalence relation.**

*Idea.* Each property of an equivalence relation comes from one kind of isomorphism: the identity map, the inverse map and the composite.

*Reflexive.* The identity map of $G$ is a bijection and $\mathrm{id}(ab) = ab = \mathrm{id}(a)\,\mathrm{id}(b)$.

*Symmetric.* If $f \colon G \to H$ is an isomorphism, then $f^{-1} \colon H \to G$ is an isomorphism by part 1 of [[grp.homs.inverse-of-isomorphism]].

*Transitive.* Let $f \colon G \to H$ and $h \colon H \to K$ be isomorphisms. The composite $h \circ f$ is a bijection, as a composite of bijections, and for $a, b \in G$

$$(h \circ f)(ab) = h\big(f(a) f(b)\big) = h(f(a))\, h(f(b)),$$

using first that $f$ and then that $h$ is a homomorphism. So $h \circ f$ is an isomorphism from $G$ to $K$.

On a set of groups the relation is therefore reflexive, symmetric and transitive, and its classes partition the set. $\blacksquare$

*Uses.* [[grp.homs.inverse-of-isomorphism]], [[grp.order.equivalence-and-partition]].
*Packaging.* Direct, one property at a time.

<!-- unit: kind=proof id=grp.homs.isomorphism-invariants.proof-transport-each-property of=grp.homs.isomorphism-invariants check=attacked -->
**Proof A of the theorem on invariants: carry each defining equation across.**

*Idea.* Each feature in the list is defined by equations in the group operation. A bijection that preserves products turns each such equation in $G$ into the same equation in $H$, and since every element of $H$ is $f$ of something, nothing in $H$ is missed.

*Part 1.* $f$ is a bijection from $G$ to $H$.

*Part 2.* For every integer $k$, $f(a)^k = f(a^k)$, and $f(x) = e$ exactly when $x = e$, because $f(e) = e$ and $f$ is injective. So

$$a^k = e \iff f(a^k) = e \iff f(a)^k = e .$$

The set of integers $k$ with $a^k = e$ is therefore the same as the set with $f(a)^k = e$. The order of an element is the least positive member of this set if there is one, and infinite if there is none ([[grp.foundations.order-of-element]]), so $a$ and $f(a)$ have the same order. Hence $f$ maps the elements of order $n$ in $G$ into the elements of order $n$ in $H$; the map is injective because $f$ is, and onto because each $h \in H$ of order $n$ is $f(a)$ for some $a$, which then has order $n$.

*Part 3.* Suppose $G$ is abelian and let $x, y \in H$. Write $x = f(a)$ and $y = f(b)$, using that $f$ is onto. Then $xy = f(ab) = f(ba) = yx$. So $H$ is abelian. Suppose $G = \langle a \rangle$. Every element of $H$ is $f(a^k)$ for some integer $k$, and $f(a^k) = f(a)^k$, so $H = \langle f(a) \rangle$. The converses follow by applying the same arguments to $f^{-1}$, which is an isomorphism by [[grp.homs.inverse-of-isomorphism]].

*Part 4.* Let $z \in Z(G)$ and $y \in H$; write $y = f(g)$. Then $f(z) y = f(zg) = f(gz) = y f(z)$. So $f(Z(G)) \subseteq Z(H)$. Applying this to the isomorphism $f^{-1}$ gives $f^{-1}(Z(H)) \subseteq Z(G)$, and applying $f$ to both sides gives $Z(H) \subseteq f(Z(G))$.

*Part 5.* Let $L \le G$. Then $e = f(e) \in f(L)$, and for $a, b \in L$ we have $f(a) f(b) = f(ab) \in f(L)$ and $f(a)^{-1} = f(a^{-1}) \in f(L)$; so $f(L) \le H$, and it has as many elements as $L$ because $f$ is injective. The same holds for $f^{-1}$, and since $f$ is a bijection, $f^{-1}(f(L)) = L$ for every subgroup $L$ of $G$ and $f(f^{-1}(M)) = M$ for every subgroup $M$ of $H$. So $L \mapsto f(L)$ is a bijection from the subgroups of $G$ to those of $H$, with inverse $M \mapsto f^{-1}(M)$, and it preserves the number of elements. For the index: $f(aL) = f(a) f(L)$, so the rule $aL \mapsto f(aL)$ sends left cosets of $L$ to left cosets of $f(L)$; it is injective because $f$ is injective on subsets, and onto because $h f(L) = f(f^{-1}(h) L)$. So $[H : f(L)] = [G : L]$. For normality: $f(g L g^{-1}) = f(g) f(L) f(g)^{-1}$. If $L$ is normal, then $f(g) f(L) f(g)^{-1} = f(L)$ for every $g$, and every element of $H$ is some $f(g)$, so $f(L)$ is normal. The converse follows by applying this to $f^{-1}$.

*Part 6.* $f(g^2) = f(g)^2$, so $f$ maps squares to squares; and every square $h^2$ in $H$ is $f(g)^2 = f(g^2)$ where $f(g) = h$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.inverse-of-isomorphism]], [[grp.foundations.order-of-element]], [[grp.cosets.centre]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, part by part; each converse by applying the forward direction to $f^{-1}$.

<!-- unit: kind=proof id=grp.homs.isomorphism-invariants.proof-divisibility-both-ways of=grp.homs.isomorphism-invariants check=attacked -->
**Proof B of part 2: the order of an image divides the order, in both directions.**

*Idea.* A homomorphism can only shrink the order of an element, to a divisor. An isomorphism has a homomorphism going back, so the order cannot shrink either way.

Let $a \in G$ have finite order $n$. Then $f(a)^n = f(a^n) = f(e) = e$, so $f(a)$ has finite order dividing $n$ ([[grp.foundations.order-of-element]]). The inverse $f^{-1}$ is a homomorphism by [[grp.homs.inverse-of-isomorphism]], so the same argument applied to $f^{-1}$ and the element $f(a)$ shows that $a = f^{-1}(f(a))$ has order dividing the order of $f(a)$. Two positive integers that divide each other are equal.

If $a$ has infinite order, so does $f(a)$: otherwise the previous paragraph, applied to $f^{-1}$ and $f(a)$, would give $a$ finite order. The count of elements of each order then follows as in Proof A. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.inverse-of-isomorphism]], [[grp.foundations.order-of-element]].
*Packaging.* Direct, with the infinite case by contradiction.

**Comparing the two proofs of part 2.** They rest on one fact, $f(a)^k = f(a^k)$, together with the fact that nothing but $e$ goes to $e$ in either direction. Proof A uses injectivity directly and shows that the two sets of exponents are equal; Proof B uses the homomorphism going back and the divisibility of orders. So they are one idea in two packagings. Proof A shows more for less: its argument for a single element never uses surjectivity, so it proves that any *injective* homomorphism preserves orders (Exercise 2). Proof B shows what survives for a homomorphism that is not injective: the order of $f(a)$ still divides that of $a$.

<!-- unit: kind=proof id=grp.homs.d3-is-s3.proof-normal-form-and-relation of=grp.homs.d3-is-s3 check=attacked,script -->
**Proof A of part 1: write every element in one form and check one relation.**

*Idea.* Every element of $D_3$ is $s^i r^k$ in exactly one way, and the relation $s r s^{-1} = r^{-1}$ gives a formula for the product of two such elements. The permutations $\sigma = (2\,3)$ and $\rho = (1\,2\,3)$ satisfy the same relation, so the same formula multiplies them.

From [[grp.zoo.dn]] we take that the six elements $s^i r^k$, with $i \in \lbrace 0, 1 \rbrace$ and $k \in \lbrace 0, 1, 2 \rbrace$, are distinct and are all of $D_3$, and that $r^3 = e$, $s^2 = e$ and $s r s^{-1} = r^{-1}$.

*A product formula in $D_3$.* From $s r s^{-1} = r^{-1}$ we get $s r^k s^{-1} = (s r s^{-1})^k = r^{-k}$ for every integer $k$, so $r^k s = s r^{-k}$, and so $r^k s^j = s^j r^{(-1)^j k}$ for $j \in \lbrace 0, 1 \rbrace$. Hence

$$(s^i r^k)(s^j r^l) = s^{i+j}\, r^{(-1)^j k + l}, \qquad (\ast)$$

where the exponent of $s$ is read modulo $2$ and that of $r$ modulo $3$.

*The same formula in $S_3$.* Let $\sigma = (2\,3)$ and $\rho = (1\,2\,3)$. Then $\sigma^2 = e$, $\rho^3 = e$, and $\sigma \rho \sigma^{-1} = (2\,3)(1\,2\,3)(2\,3)$ sends $1 \mapsto 1 \mapsto 2 \mapsto 3$, $2 \mapsto 3 \mapsto 1 \mapsto 1$ and $3 \mapsto 2 \mapsto 3 \mapsto 2$, reading right to left, so it is $(1\,3\,2) = \rho^{-1}$. The derivation of $(\ast)$ used only these three equations, so $(\sigma^i \rho^k)(\sigma^j \rho^l) = \sigma^{i+j} \rho^{(-1)^j k + l}$ with the same reading of exponents.

*The map.* Define $\psi(s^i r^k) = \sigma^i \rho^k$; this is a definition, because each element of $D_3$ has exactly one such form. By $(\ast)$ and its copy in $S_3$,

$$\psi\big((s^i r^k)(s^j r^l)\big) = \sigma^{i+j} \rho^{(-1)^j k + l} = (\sigma^i \rho^k)(\sigma^j \rho^l) = \psi(s^i r^k)\, \psi(s^j r^l),$$

so $\psi$ is a homomorphism. Its six values are

$$e,\quad \rho = (1\,2\,3),\quad \rho^2 = (1\,3\,2),\quad \sigma = (2\,3),\quad \sigma\rho = (1\,3),\quad \sigma\rho^2 = (1\,2),$$

which are distinct and are all six elements of $S_3$. So $\psi$ is a bijection, hence an isomorphism.

*It is the map on corners.* The map $\varphi$ that sends a symmetry to the permutation of the corners it causes is a homomorphism, because doing one symmetry after another permutes the corners by the composite permutation. By Case 1 it agrees with $\psi$ on $r$ and on $s$: $\varphi(r) = (1\,2\,3) = \rho$ and $\varphi(s) = (2\,3) = \sigma$. The elements on which two homomorphisms agree form a subgroup: if $\varphi(a) = \psi(a)$ and $\varphi(b) = \psi(b)$, then $\varphi(ab) = \varphi(a)\varphi(b) = \psi(a)\psi(b) = \psi(ab)$ and $\varphi(a^{-1}) = \varphi(a)^{-1} = \psi(a)^{-1} = \psi(a^{-1})$, and both send $e$ to $e$. This subgroup contains $r$ and $s$, and every element of $D_3$ is a product $s^i r^k$ of them, so it is all of $D_3$. So $\varphi = \psi$. $\blacksquare$

*Uses.* [[grp.zoo.dn]], [[grp.homs.homomorphism]].
*Packaging.* Direct: an explicit map, checked on a normal form.

<!-- unit: kind=proof id=grp.homs.d3-is-s3.proof-faithful-action-and-count of=grp.homs.d3-is-s3 check=attacked -->
**Proof B of both parts: an action on the corners that loses nothing, and a count.**

*Idea.* The corner map is a homomorphism because symmetries compose as maps. Only the identity fixes every corner, so the map is injective, and then the sizes decide whether it is onto.

Let $n \ge 3$ and let $\varphi \colon D_n \to S_n$ send a symmetry of the regular $n$-gon to the permutation of its corners that it causes. A symmetry carries corners to corners, and doing $g$ and then $h$ moves each corner as $h \circ g$ does, so $\varphi(hg) = \varphi(h) \varphi(g)$ with permutations composed right to left; so $\varphi$ is a homomorphism.

*Injective.* Suppose $\varphi(g) = e$, so that $g$ fixes every corner. Then $g$ is an isometry of the plane fixing three corners, which do not lie on one line. An isometry of the plane that fixes three points not on one line is the identity (a fact of plane geometry, taken as known: a point of the plane is determined by its distances from three such points). So $g = e$, the kernel of $\varphi$ is trivial and $\varphi$ is injective.

*Part 1.* For $n = 3$, $D_3$ has $6$ elements and $S_3$ has $3! = 6$. An injective map between two finite sets with the same number of elements is a bijection. So $\varphi$ is an isomorphism. Its values on $r$ and $s$ are read off from Case 1: $\varphi(r) = (1\,2\,3)$ and $\varphi(s) = (2\,3)$. Every element of $D_3$ is $s^i r^k$ ([[grp.zoo.dn]]), and since $\varphi$ is a homomorphism, $\varphi(s^i r^k) = \varphi(s)^i \varphi(r)^k = (2\,3)^i (1\,2\,3)^k$, which is the formula of part 1.

*Part 2.* For $n \ge 4$, $\varphi$ is still injective, but $n! \ge n(n-1)(n-2) \ge n \cdot 3 \cdot 2 = 6n > 2n$, using $n - 1 \ge 3$ and $n - 2 \ge 2$. So $\varphi$ is not surjective, and since $D_n$ and $S_n$ have different numbers of elements, part 1 of [[grp.homs.isomorphism-invariants]] shows they are not isomorphic at all. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.zoo.dn]], [[grp.homs.isomorphism-invariants]].
*Packaging.* Direct; injectivity by the kernel, then a comparison of sizes.

**Comparing the two proofs.** They have different ideas. Proof A is algebra: it needs the normal form and the relation of $D_3$, computes one conjugate in $S_3$, and produces the formula $s^i r^k \mapsto (2\,3)^i (1\,2\,3)^k$; it uses no geometry, so it shows that any group $G$ of order $6$ generated by an element $r$ of order $3$ and an element $s$ of order $2$ with $s r s^{-1} = r^{-1}$ is isomorphic to $S_3$. For such a $G$ the distinctness of the $s^i r^k$, which Proof A took from [[grp.zoo.dn]], needs one more step: by $(\ast)$ the six products $s^i r^k$ are closed under multiplication and include $e$; in a finite group the inverse of each element is a positive power of it, so every element of $G$, being a product of $r$, $s$ and their inverses, is a product of copies of $r$ and $s$ and so is one of the six; as $|G| = 6$, the six are distinct. Proof B uses one fact of geometry and multiplies no two permutations; it gets the formula only by reading off $\varphi(r)$ and $\varphi(s)$ and using that $\varphi$ is a homomorphism, but it explains *why* the map is a homomorphism (symmetries compose as maps) and it generalises at once to every $n$, where it shows exactly what breaks: injectivity survives and surjectivity was only an accident of $6 = 3!$. Proof B is an instance of identifying a group by a faithful action and a comparison of orders, which recurs throughout the subject.

<!-- unit: kind=proof id=grp.homs.circle-models.proof-explicit-maps of=grp.homs.circle-models check=attacked -->
**Proof of the theorem on models of the circle.**

*Idea.* Write down the maps and check each property; the one subtle point is that $\Phi$ is defined on cosets, so its value must not depend on the number $t$ chosen to name the coset.

Four facts about the complex exponential are taken as known: for real $\alpha, \beta$, (E1) $e^{i\alpha} e^{i\beta} = e^{i(\alpha + \beta)}$; (E2) $e^{i\alpha} = \cos\alpha + i \sin\alpha$, which has modulus $1$; (E3) $e^{i\alpha} = 1$ exactly when $\alpha$ is an integer multiple of $2\pi$; (E4) every complex number of modulus $1$ is $e^{i\alpha}$ for some real $\alpha$.

*Part 1.* *Well defined.* Suppose $t + \mathbb{Z} = t' + \mathbb{Z}$. Then $t' = t + m$ for an integer $m$, and $e^{2\pi i t'} = e^{2\pi i t} e^{2\pi i m} = e^{2\pi i t}$ by (E1) and (E3). So $\Phi$ does not depend on the representative, and its values lie in $\mathbb{T}$ by (E2). *Homomorphism.* $\Phi\big((t + \mathbb{Z}) + (t' + \mathbb{Z})\big) = \Phi(t + t' + \mathbb{Z}) = e^{2\pi i (t + t')} = e^{2\pi i t} e^{2\pi i t'}$ by (E1). *Injective.* If $\Phi(t + \mathbb{Z}) = 1$ then $2\pi t$ is an integer multiple of $2\pi$ by (E3), so $t \in \mathbb{Z}$ and $t + \mathbb{Z}$ is the identity of $\mathbb{R}/\mathbb{Z}$; a homomorphism with trivial kernel is injective. *Surjective.* By (E4) each $z \in \mathbb{T}$ is $e^{i\alpha} = \Phi(\alpha/2\pi + \mathbb{Z})$. So $\Phi$ is an isomorphism. Its inverse sends $e^{2\pi i t}$ to $t + \mathbb{Z}$, and it is a homomorphism by [[grp.homs.inverse-of-isomorphism]]. That this inverse rule is well defined (two numbers $t, t'$ with $e^{2\pi i t} = e^{2\pi i t'}$ give the same coset) is exactly the injectivity of $\Phi$.

*Part 2.* Write $M(x, y)$ for the matrix in the statement. *Values in $SO_2(\mathbb{R})$.* If $x^2 + y^2 = 1$ then $M(x,y)^{\mathsf T} M(x, y) = (x^2 + y^2) I = I$ and $\det M(x, y) = x^2 + y^2 = 1$. *Homomorphism.* $(x + iy)(u + iv) = (xu - yv) + i(xv + yu)$, and multiplying out,

$$M(x, y)\, M(u, v) = \begin{pmatrix} xu - yv & -(xv + yu) \\ xv + yu & xu - yv \end{pmatrix} = M(xu - yv,\ xv + yu).$$

*Injective.* $M(x, y)$ determines $x$ and $y$ as its first column. *Surjective.* Let $A \in SO_2(\mathbb{R})$ have columns $c_1 = (a, b)$ and $c_2$. The equation $A^{\mathsf T} A = I$ says that $c_1$ and $c_2$ have length $1$ and are perpendicular. The vectors of length $1$ perpendicular to $(a, b)$ are $(-b, a)$ and $(b, -a)$, and the second gives $\det A = -a^2 - b^2 = -1$. So $c_2 = (-b, a)$, $a^2 + b^2 = 1$, and $A = M(a, b) = \Psi(a + ib)$. By (E2), $\Psi(e^{i\theta}) = M(\cos\theta, \sin\theta)$, which is the matrix of the rotation by $\theta$.

*Part 3.* A composite of isomorphisms is an isomorphism ([[grp.homs.isomorphism-equivalence]]), and $\Psi(\Phi(t + \mathbb{Z})) = \Psi(e^{2\pi i t})$ is the rotation by $2\pi t$. $\blacksquare$

*Uses.* [[grp.cosets.quotient-group]], [[grp.homs.homomorphism]], [[grp.homs.inverse-of-isomorphism]], [[grp.homs.isomorphism-equivalence]].
*Packaging.* Direct: explicit maps.

The isomorphism of part 1 is obtained again, without the check that $\Phi$ is well defined, from the first isomorphism theorem ([[grp.homs.first-isomorphism]]) applied to the homomorphism $t \mapsto e^{2\pi i t}$ from $(\mathbb{R}, +)$ onto $\mathbb{T}$, whose kernel is $\mathbb{Z}$. That proof belongs to the lesson on that theorem; it packages the check made here once and for all.

## Examples and false neighbours

<!-- unit: kind=example id=grp.homs.eg-telling-groups-apart check=attacked -->
**Example (telling groups apart by an invariant).** Each row gives two groups with the same number of elements and a feature, preserved by every isomorphism by [[grp.homs.isomorphism-invariants]], on which they differ. Here $V_4$ is the Klein four-group, $\lbrace e, a, b, ab \rbrace$ with $a^2 = b^2 = e$ and $ab = ba$ ([[grp.zoo.v4]]); $D_4$ is the group of the eight symmetries of a square ([[grp.zoo.d4]]); $Q_8$ is the quaternion group $\lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$.

| Groups | Feature | Values |
|---|---|---|
| $C_4$ and $V_4$ | number of elements of order $2$ | $1$ and $3$ |
| $C_6$ and $S_3$ | abelian | yes and no |
| $\mathbb{Z}$ and $\mathbb{Q}$, under addition | cyclic | yes and no |
| $D_4$ and $Q_8$ | number of elements of order $2$ | $5$ and $1$ |

The last row needs a feature finer than the first ones: $D_4$ and $Q_8$ both have $8$ elements, both are non-abelian, and both have a centre of order $2$ (the half turn in $D_4$, and $-1$ in $Q_8$). In $D_4$ the elements of order $2$ are the half turn and the four reflections; in $Q_8$ only $-1$, since $(\pm i)^2 = (\pm j)^2 = (\pm k)^2 = -1$.

That $\mathbb{Q}$ is not cyclic: if $\mathbb{Q} = \langle q \rangle$ then $q \ne 0$, and $q/2 = mq$ for some integer $m$, so $m = 1/2$, which is not an integer.

<!-- unit: kind=example id=grp.homs.eg-quaternion-by-conditions check=attacked -->
**Example (conditions that determine a group up to isomorphism).** Let $G$ be a group of order $8$ generated by two elements $a, b$ with

$$a^4 = e, \qquad b^2 = a^2, \qquad b a b^{-1} = a^{-1} .$$

Then $G$ is a quaternion group: $G \cong Q_8$.

*Every element is $a^i b^j$.* From $b a b^{-1} = a^{-1}$ we get $b a = a^{-1} b$, and so $b a^k = a^{-k} b$ for every integer $k$. Also $b^4 = a^4 = e$, so $a^{-1} = a^3$ and $b^{-1} = b^3$, and every element of $G$ is a product of copies of $a$ and $b$. Let $S$ be the set of the eight products $a^i b^j$ with $0 \le i \le 3$ and $0 \le j \le 1$. Multiplying an element of $S$ on the right by $a$ or by $b$ gives an element of $S$:

$$a^i b^j \cdot a = a^{i + (-1)^j} b^j, \qquad a^i b^0 \cdot b = a^i b, \qquad a^i b \cdot b = a^i b^2 = a^{i+2}.$$

Since $e \in S$, every product of copies of $a$ and $b$ lies in $S$, so $S = G$. As $G$ has $8$ elements, the eight products $a^i b^j$ are distinct.

*The multiplication is forced.* Moving $a^k$ past $b^j$ and then replacing $b^2$ by $a^2$ gives, with exponents of $a$ read modulo $4$,

$$(a^i b^j)(a^k b^l) = \begin{cases} a^{\,i + (-1)^j k}\, b^{\,j+l} & \text{if } j + l \le 1, \\ a^{\,i - k + 2} & \text{if } j = l = 1. \end{cases}$$

The right side depends only on $i, j, k, l$. So if $G'$ is a second group of order $8$ with generators $a', b'$ satisfying the same three equations, the bijection $a^i b^j \mapsto a'^i b'^j$ carries products to products, and $G \cong G'$.

*Some group satisfies the conditions.* In $Q_8$ take $a = i$ and $b = j$. Then $i^4 = 1$, $j^2 = -1 = i^2$, and $j i j^{-1} = j\, i\, (-j) = (-k)(-j) = kj = -i = i^{-1}$; and $i$ and $j$ generate $Q_8$, since $ij = k$ and $i^2 = -1$. So the three equations together with "order $8$" determine $Q_8$ up to isomorphism.

*The condition on the order is needed.* The cyclic group $C_2 = \langle c \rangle$ with $a = b = c$ satisfies all three equations ($c^4 = e$, $c^2 = c^2$, $c c c^{-1} = c = c^{-1}$), and it is not a quaternion group. Presentations of groups by generators and equations, and what they determine without a condition on the order, are the subject of [[grp.free.presentation]].

<!-- unit: kind=example id=grp.homs.eg-embedding-onto-image check=attacked -->
**Example (an embedding is an isomorphism onto its image).** By part 2 of [[grp.homs.inverse-of-isomorphism]]:

- $n \mapsto 2n$ is an injective homomorphism from $(\mathbb{Z}, +)$ to itself, so $\mathbb{Z} \cong 2\mathbb{Z}$: an infinite group can be isomorphic to a proper subgroup of itself. A finite group cannot, since a proper subgroup has fewer elements.
- The homomorphism $C_2 = \lbrace e, c \rbrace \to S_3$ with $c \mapsto (1\,2)$ is injective, so $C_2$ is isomorphic to the subgroup $\lbrace e, (1\,2) \rbrace$ of $S_3$.
- Sending $\sigma \in S_3$ to the permutation of the set with elements $1, 2, 3, 4$ that agrees with $\sigma$ on $1, 2, 3$ and fixes $4$ is an injective homomorphism $S_3 \to S_4$. So $S_3$ is isomorphic to the subgroup of $S_4$ of permutations fixing $4$, which has $6$ elements.

<!-- unit: kind=example id=grp.homs.eg-r-mod-z-as-interval check=attacked -->
**Example ($\mathbb{R}/\mathbb{Z}$ as an interval with addition modulo $1$).** Each coset $t + \mathbb{Z}$ contains exactly one number in the interval $[0, 1)$: it contains $t - \lfloor t \rfloor$, where $\lfloor t \rfloor$ is the greatest integer at most $t$; and two numbers of $[0, 1)$ differ by less than $1$, so they cannot differ by a non-zero integer. So $\beta(x) = x + \mathbb{Z}$ is a bijection from $[0, 1)$ to $\mathbb{R}/\mathbb{Z}$. Carrying the addition of cosets back along $\beta$ gives the operation

$$x \oplus y = \begin{cases} x + y & \text{if } x + y < 1, \\ x + y - 1 & \text{if } x + y \ge 1, \end{cases}$$

since $0 \le x + y < 2$ and the representative of $x + y + \mathbb{Z}$ in $[0, 1)$ is the one given. With this operation $[0, 1)$ is a group and $\beta$ is an isomorphism ([[grp.foundations.transport-of-structure]]). For instance $0.7 \oplus 0.6 = 0.3$, the identity is $0$, the inverse of $x \ne 0$ is $1 - x$, and the only element of order $2$ is $1/2$: $x \oplus x = 0$ with $x \ne 0$ means $2x = 1$. Through [[grp.homs.circle-models]], $x$ corresponds to the rotation by the fraction $x$ of a full turn, and $\oplus$ is "turn, then turn again, and forget whole turns".

<!-- unit: kind=false-statement id=grp.homs.false-same-order-isomorphic check=attacked -->
**False: "two groups with the same number of elements are isomorphic."**

*Why it is tempting.* There is a bijection between any two sets of the same size, and for the orders $1, 2, 3, 5, 7$ all groups of that order are isomorphic: for order $1$ because a group with one element is $\lbrace e \rbrace$ and any two such groups are isomorphic by the only map between them, and for the primes $2, 3, 5, 7$ because a group of prime order is cyclic ([[grp.cosets.prime-order-cyclic]]).

*Witness.* $C_4 = \lbrace e, c, c^2, c^3 \rbrace$ and $V_4$. In $C_4$ only $c^2$ has order $2$; in $V_4$ all three elements other than $e$ do. No smaller witness exists, since every order below $4$ is $1$ or a prime.

*Where the argument fails.* A bijection exists, but an isomorphism must also carry products to products, and then by part 2 of [[grp.homs.isomorphism-invariants]] it would carry the one element of order $2$ in $C_4$ onto the three in $V_4$.

<!-- unit: kind=false-statement id=grp.homs.false-same-order-profile-isomorphic check=attacked,script -->
**False: "two finite groups with the same number of elements of each order are isomorphic."**

*Why it is tempting.* The number of elements of each order distinguishes the finite pairs in the example above. For $\mathbb{Z}$ and $\mathbb{Q}$ the counts agree, and the example instead uses cyclicity.

*Witness.* Let $G = C_3 \times C_3 \times C_3$, the triples of integers modulo $3$ under componentwise addition, and let $H$ be the group of upper unitriangular $3 \times 3$ matrices over the integers modulo $3$ ([[grp.zoo.heisenberg-p]]),

$$\begin{pmatrix} 1 & x & z \\ 0 & 1 & y \\ 0 & 0 & 1 \end{pmatrix}, \qquad x, y, z \in \mathbb{Z}/3 .$$

Both have $27$ elements. In $G$ every element other than the identity has order $3$, since $3(x, y, z) = 0$. In $H$, writing $[x, y, z]$ for the matrix above, the product is $[x, y, z][x', y', z'] = [x + x',\ y + y',\ z + z' + x y']$, and by induction $[x, y, z]^n = [nx,\ ny,\ nz + \tfrac{n(n-1)}{2} xy]$; for $n = 3$ this is $[0, 0, 3z + 3xy] = [0, 0, 0]$. So in both groups the identity has order $1$ and the other $26$ elements have order $3$. But $G$ is abelian and $H$ is not: $[1, 0, 0][0, 1, 0] = [1, 1, 1]$ while $[0, 1, 0][1, 0, 0] = [1, 1, 0]$. By part 3 of [[grp.homs.isomorphism-invariants]], $G \not\cong H$. A witness with $16$ elements is the subject of Exercise 16.

*Where the argument fails.* An isomorphism must carry each element of order $n$ to an element of order $n$, so equal counts are necessary. They are not sufficient: a bijection matching orders need not carry products to products, and the counts say nothing about how two elements multiply.

<!-- unit: kind=false-statement id=grp.homs.false-bijection-is-isomorphism check=attacked,script -->
**False: "if $G \cong H$, then every bijection from $G$ to $H$ that sends $e$ to $e$ is an isomorphism."**

*Why it is tempting.* Isomorphic groups are "the same group", so it seems that any matching of their elements should do.

*Witness.* Let $C_4 = \lbrace e, c, c^2, c^3 \rbrace$ and let $\beta \colon C_4 \to C_4$ swap $c$ and $c^2$ and fix $e$ and $c^3$. Then $\beta(c \cdot c) = \beta(c^2) = c$, but $\beta(c)\beta(c) = c^2 c^2 = e$.

*Where the argument fails.* $G \cong H$ says that *some* bijection carries products to products, not that every one does. Here $\beta$ sends $c$, of order $4$, to $c^2$, of order $2$, which no isomorphism can do. Of the $3! = 6$ bijections of $C_4$ fixing $e$, exactly two are isomorphisms: the identity, and the map swapping $c$ and $c^3$.

<!-- unit: kind=false-statement id=grp.homs.false-dn-is-sn check=attacked -->
**False: "the symmetry group $D_n$ of a regular $n$-gon is isomorphic to $S_n$ for every $n \ge 3$."** (The hypothesis $n = 3$ of part 1 of [[grp.homs.d3-is-s3]], dropped.)

*Why it is tempting.* For the triangle, every permutation of the corners is a symmetry, and the corner map is an isomorphism.

*Witness.* $n = 4$: $D_4$ has $8$ elements and $S_4$ has $24$. Concretely, label the corners of the square $1, 2, 3, 4$ in order round it, so that $1$ and $2$, $2$ and $3$, $3$ and $4$, $4$ and $1$ are neighbours and $1$ and $3$ are opposite. The transposition $(1\,2)$ of two neighbouring corners is not caused by any symmetry: corners $2$ and $3$ are neighbours, and $(1\,2)$ sends them to $1$ and $3$, which are opposite, while a symmetry carries neighbouring corners to neighbouring corners.

*Where the argument fails.* In Proof B the corner map is injective for every $n$. Only the last step, the comparison of sizes, used $n = 3$: $2 \cdot 3 = 3!$, while $2n < n!$ for $n \ge 4$.

<!-- unit: kind=false-statement id=grp.homs.false-hom-carries-centre check=attacked,script -->
**False: "a homomorphism carries the centre into the centre."** (The hypothesis that $f$ is bijective in part 4 of [[grp.homs.isomorphism-invariants]], dropped.)

*Why it is tempting.* An isomorphism carries the centre onto the centre, and an element that commutes with everything seems to keep doing so after it is mapped.

*Witness.* Let $L = \lbrace e, (1\,2) \rbrace \le S_3$ and let $f \colon L \to S_3$ be the inclusion. The group $L$ is abelian, so $Z(L) = L$. But $(1\,2)$ is not in $Z(S_3)$: $(1\,2)(1\,3) = (1\,3\,2)$ while $(1\,3)(1\,2) = (1\,2\,3)$. So $f(Z(L)) \not\subseteq Z(S_3)$. In fact $Z(S_3) = \lbrace e \rbrace$.

*Where the argument fails.* In Proof A of part 4, $f(z)$ is shown to commute with every element $y$ of $H$ by writing $y = f(g)$. That step needs $f$ to be onto. Here $f(z) = (1\,2)$ commutes with every element of $f(L)$, but not with $(1\,3)$, which is not in the image.

<!-- unit: kind=false-statement id=grp.homs.false-monotone-bijection-inverse-monotone check=attacked -->
**False: "a bijection between two partially ordered sets that preserves the order has an inverse that preserves the order."** (Part 1 of [[grp.homs.inverse-of-isomorphism]] with "group" and "product" replaced by "ordered set" and "order", in the sense of [[grp.order.order-isomorphism]].)

*Why it is tempting.* For groups, the inverse of a bijective homomorphism is a homomorphism, and the proof looks as though it would go through for any kind of structure.

*Witness.* Let $X$ be a set with two elements $p, q$. Order it first by equality alone ($p \le_1 p$, $q \le_1 q$ and nothing else), and second by $p \le_2 q$ as well. The identity map from $(X, \le_1)$ to $(X, \le_2)$ is a bijection and preserves the order: every relation $x \le_1 y$ is also a relation $x \le_2 y$. Its inverse does not: $p \le_2 q$, but $p \le_1 q$ is false.

*Where the argument fails.* Proof of the proposition, part 1, starts from the element $g(x) g(y)$, which exists for every $x, y$, applies $f$ and cancels by injectivity. A product is always defined, and $f$ determines it. A relation $g(x) \le g(y)$ may simply fail to hold, and nothing in "$f$ preserves the order" forces it to hold; preserving relations that exist is weaker than reflecting them. For orders, an isomorphism has to be defined as a bijection that both preserves and reflects the order.

## Exercises

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of the groups $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$, each with $8$ elements, give the number of elements of order $1$, $2$, $4$ and $8$. Which of the five groups are isomorphic to each other?

<details>
<summary>Solution</summary>

**Answer.** Counts for orders $1, 2, 4, 8$:

| Group | order $1$ | order $2$ | order $4$ | order $8$ |
|---|---|---|---|---|
| $C_8$ | $1$ | $1$ | $2$ | $4$ |
| $C_4 \times C_2$ | $1$ | $3$ | $4$ | $0$ |
| $C_2 \times C_2 \times C_2$ | $1$ | $7$ | $0$ | $0$ |
| $D_4$ | $1$ | $5$ | $2$ | $0$ |
| $Q_8$ | $1$ | $1$ | $6$ | $0$ |

No two of them are isomorphic.

*$C_8 = \langle c \rangle$.* The element $c^k$ has order $8/\gcd(k, 8)$: order $8$ for $k = 1, 3, 5, 7$, order $4$ for $k = 2, 6$, order $2$ for $k = 4$.

*$C_4 \times C_2$*, pairs $(x, y)$ with $x \in \mathbb{Z}/4$, $y \in \mathbb{Z}/2$, added componentwise. The order of $(x, y)$ is the least common multiple of the orders of $x$ and $y$. It is $2$ exactly when $x \in \lbrace 0, 2 \rbrace$ and $(x, y) \ne (0, 0)$: three pairs. It is $4$ when $x \in \lbrace 1, 3 \rbrace$: four pairs.

*$C_2 \times C_2 \times C_2$.* Every element is its own inverse, so the seven elements other than the identity have order $2$.

*$D_4$.* The rotations $r, r^3$ have order $4$; the half turn $r^2$ and the four reflections have order $2$.

*$Q_8$.* $-1$ has order $2$; each of $\pm i, \pm j, \pm k$ squares to $-1$, so has order $4$.

The five rows are different, so by part 2 of [[grp.homs.isomorphism-invariants]] no two of the groups are isomorphic.

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]].

**Where else.** That these five are all the groups of order $8$ up to isomorphism is [[grp.classification.order-8]]; the counts above show that the five are pairwise non-isomorphic, which is the half of that classification that says the list has no repeats. The same comparison separates the groups of order $12$ in [[grp.classification.order-12]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.02 form=prove marking=judged level=1 check=attacked -->
**Exercise 2.** Let $f \colon G \to H$ be an injective homomorphism, not necessarily surjective. Show that for every $a \in G$ the elements $a$ and $f(a)$ have the same order. Show by an example that "injective" cannot be replaced by "surjective".

<details>
<summary>Solution</summary>

*First way.* For every integer $k$, $f(a)^k = f(a^k)$. Since $f(e) = e$ and $f$ is injective, $f(x) = e$ exactly when $x = e$. So $a^k = e$ if and only if $f(a)^k = e$: the two sets of exponents are equal, and the order of an element is the least positive member of its set, or infinite if the set is $\lbrace 0 \rbrace$ ([[grp.foundations.order-of-element]]). So the orders agree.

*Second way.* By part 2 of [[grp.homs.inverse-of-isomorphism]], $f$ is an isomorphism from $G$ onto the subgroup $f(G)$, so $a$ and $f(a)$ have the same order in $f(G)$ by [[grp.homs.isomorphism-invariants]]. The order of $f(a)$ is the same whether it is computed in $f(G)$ or in $H$, because the powers of $f(a)$ and the identity are the same in both.

*Surjective is not enough.* Reduction modulo $2$ from $(\mathbb{Z}, +)$ onto $\mathbb{Z}/2$ is a surjective homomorphism; $1 \in \mathbb{Z}$ has infinite order and its image has order $2$.

**Techniques.** None from the registry. The first way rewrites the defining equation of the order through $f$; the second reduces to the case of an isomorphism.

**Where else.** The divisibility that survives for every homomorphism is Proof B of [[grp.homs.isomorphism-invariants]]. The same use of an embedding is made in [[grp.permutations.cayley]], where orders of elements are read off from permutations.

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** The following proof that $G \cong H$ implies $H \cong G$ quotes no result on inverses. One step is missing. Supply it.

> Let $f \colon G \to H$ be an isomorphism. Since $f$ is a bijection it has an inverse map $g \colon H \to G$, which is also a bijection. Let $x, y \in H$.
>
> [missing step]
>
> So $g(xy) = g(x)\, g(y)$ for all $x, y \in H$. Hence $g$ is a bijective homomorphism from $H$ to $G$, and $H \cong G$.

<details>
<summary>Solution</summary>

**Answer.** Since $f$ is a homomorphism, $f\big(g(x)\, g(y)\big) = f(g(x))\, f(g(y)) = xy$, and also $f\big(g(xy)\big) = xy$. So $g(x) g(y)$ and $g(xy)$ have the same image under $f$, and since $f$ is injective, $g(x)\, g(y) = g(xy)$.

The step uses both halves of "isomorphism": that $f$ preserves products (to compute $f(g(x) g(y))$) and that $f$ is injective (to cancel $f$). It does not use that $f$ is surjective, except to have $g$ defined on all of $H$.

**Techniques.** None from the registry. The step compares two elements by their images under an injective map.

**Where else.** The same comparison proves part 1 of [[grp.homs.inverse-of-isomorphism]]. Its failure for ordered sets is [[grp.homs.false-monotone-bijection-inverse-monotone]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.04 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 4.** For $n = 8, 10, 12$, the units modulo $n$, the residues coprime to $n$, form a group of order $4$ under multiplication modulo $n$. Decide in each case whether it is isomorphic to $C_4$ or to $V_4$, and write down an isomorphism.

<details>
<summary>Solution</summary>

**Answer.** Modulo $8$: $V_4$. Modulo $10$: $C_4$. Modulo $12$: $V_4$.

*Modulo $8$.* The units are $1, 3, 5, 7$, and $3^2 = 9$, $5^2 = 25$, $7^2 = 49$ are all $1$ modulo $8$. So every element other than $1$ has order $2$, there is no element of order $4$, and the group is not cyclic. With $V_4 = \lbrace e, a, b, ab \rbrace$, the map $1 \mapsto e$, $3 \mapsto a$, $5 \mapsto b$, $7 \mapsto ab$ is an isomorphism: it is a bijection, and since $3 \cdot 5 = 15 = 7$, $3 \cdot 7 = 21 = 5$ and $5 \cdot 7 = 35 = 3$ modulo $8$, the product of any two distinct elements other than $1$ is the third, as in $V_4$; squares go to $e$ on both sides.

*Modulo $10$.* The units are $1, 3, 7, 9$, and the powers of $3$ are $3, 9, 27 = 7, 81 = 1$. So $3$ has order $4$, the group is $\langle 3 \rangle$, and $k \mapsto 3^k$ is an isomorphism from $\mathbb{Z}/4$, since $3^{k+l} = 3^k 3^l$.

*Modulo $12$.* The units are $1, 5, 7, 11$, and $5^2 = 25$, $7^2 = 49$, $11^2 = 121$ are all $1$ modulo $12$. As modulo $8$, the group is a Klein four-group; $1 \mapsto e$, $5 \mapsto a$, $7 \mapsto b$, $11 \mapsto ab$ is an isomorphism, since $5 \cdot 7 = 35 = 11$.

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.count-elements-by-order]].

**Where else.** When the group of units modulo $n$ is cyclic is settled in [[grp.homs.aut-of-cyclic]]; the data sheet is [[grp.zoo.units-mod-n]]. That every group of order $4$ is $C_4$ or $V_4$ is Exercise 13.

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.05 form=true-false marking=rule level=1 check=attacked -->
**Exercise 5.** True or false? Give a proof or a witness for each.

(a) Any two groups with $5$ elements are isomorphic.
(b) Any two groups with $6$ elements are isomorphic.
(c) Any two non-abelian groups with $8$ elements are isomorphic.
(d) Any two abelian groups with $4$ elements are isomorphic.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) False.

(a) Let $G$ have $5$ elements and let $g \ne e$. The order of $g$ divides $5$ ([[grp.cosets.lagrange]]) and is not $1$, so it is $5$, and $\langle g \rangle$ has $5$ elements, so $G = \langle g \rangle$ is cyclic. Two cyclic groups with the same number of elements are isomorphic ([[grp.foundations.cyclic-classification]]).

(b) $C_6$ is abelian and $S_3$ is not, since $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$. By part 3 of [[grp.homs.isomorphism-invariants]] they are not isomorphic.

(c) $D_4$ and $Q_8$ are both non-abelian with $8$ elements; $D_4$ has five elements of order $2$ and $Q_8$ has one.

(d) $C_4$ and $V_4$ are both abelian; $C_4$ has an element of order $4$ and $V_4$ has none.

**Techniques.** [[tech.distinguish-by-an-invariant]] for (b), (c) and (d).

**Where else.** The full list of groups of each order up to $7$ is [[grp.classification.order-up-to-7]], and part (a) is the case of [[grp.cosets.prime-order-cyclic]]. Part (c) is the last row of [[grp.homs.eg-telling-groups-apart]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.06 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 6.** Let $D_3 = \langle r, s \rangle$ with $r^3 = e$, $s^2 = e$ and $s r s^{-1} = r^{-1}$, and let $\varphi(s^i r^k) = (2\,3)^i (1\,2\,3)^k$. The following argument claims that $\varphi$ is not a homomorphism. Exactly one step is wrong. Which, and why?

1. From $s r s^{-1} = r^{-1}$ we get $r s = s r^{-1} = s r^2$.
2. So $\varphi(r s) = \varphi(s r^2) = (2\,3)(1\,3\,2)$, since $(1\,2\,3)^2 = (1\,3\,2)$.
3. Reading right to left, $(1\,3\,2)$ sends $1$ to $3$ and then $(2\,3)$ sends $3$ to $2$; likewise $2 \mapsto 1 \mapsto 1$ and $3 \mapsto 2 \mapsto 3$. So $\varphi(rs) = (1\,2)$.
4. On the other hand $\varphi(r)\varphi(s) = (1\,2\,3)(2\,3)$. Here $(1\,2\,3)$ sends $1$ to $2$ and then $(2\,3)$ sends $2$ to $3$; likewise $3 \mapsto 1 \mapsto 1$ and $2 \mapsto 3 \mapsto 2$. So $\varphi(r)\varphi(s) = (1\,3)$.
5. Since $(1\,2) \ne (1\,3)$, $\varphi(rs) \ne \varphi(r)\varphi(s)$, and $\varphi$ is not a homomorphism.

<details>
<summary>Solution</summary>

**Answer.** Step 4. It composes left to right: in $(1\,2\,3)(2\,3)$ the permutation $(2\,3)$ acts first. Read correctly, $1 \mapsto 1 \mapsto 2$, $2 \mapsto 3 \mapsto 1$ and $3 \mapsto 2 \mapsto 3$, so $\varphi(r)\varphi(s) = (1\,2) = \varphi(rs)$, and the argument gives no evidence against $\varphi$.

Steps 1, 2 and 3 are correct: step 1 is the relation rearranged, step 2 is the definition of $\varphi$ on the normal form $s r^2$, and step 3 composes right to left. What the wrong step computed, applying $(1\,2\,3)$ first and $(2\,3)$ second, is the product $(2\,3)(1\,2\,3) = (1\,3)$, which is $\varphi(sr)$, the image of the product taken in the other order. The two orders give different answers because $S_3$ is not abelian, which is why the convention matters.

**Techniques.** None from the registry. The flaw is found by recomputing one product with the stated convention.

**Where else.** The convention is fixed in [[grp.permutations.cycle-decomposition]]; the product formula behind $\varphi$ is in [[grp.homs.d3-is-s3.proof-normal-form-and-relation]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** How many isomorphisms are there from $D_3 = \langle r, s \rangle$ to $S_3$? List them by the images of $r$ and $s$.

<details>
<summary>Solution</summary>

**Answer.** Six: $r$ may go to either $3$-cycle and $s$ to any of the three transpositions, and each of the $2 \times 3$ choices gives an isomorphism.

*At most six.* An isomorphism preserves orders ([[grp.homs.isomorphism-invariants]]), so it sends $r$, of order $3$, to $(1\,2\,3)$ or $(1\,3\,2)$, and $s$, of order $2$, to one of $(1\,2)$, $(1\,3)$, $(2\,3)$. A homomorphism is determined by the images of $r$ and $s$, because every element of $D_3$ is $s^i r^k$ and must go to $\varphi(s)^i \varphi(r)^k$. So there are at most $2 \times 3 = 6$.

*All six occur.* Let $\rho$ be a $3$-cycle and $\tau$ a transposition; $\tau$ fixes one point $c$ and swaps the other two, $x$ and $y$. Every $3$-cycle in $S_3$ moves all three points, so $\rho$ can be written $(c\,x\,y)$ or $(c\,y\,x)$; say $\rho = (c\,x\,y)$, the other case being the same with $x$ and $y$ exchanged. Conjugating renames the points of a cycle ([[grp.permutations.conjugacy-is-cycle-type]]): $\tau\rho\tau^{-1} = (\tau(c)\,\tau(x)\,\tau(y)) = (c\,y\,x) = \rho^{-1}$. Then $\tau^2 = e$, $\rho^3 = e$ and $\tau\rho\tau^{-1} = \rho^{-1}$, which are the three equations used in [[grp.homs.d3-is-s3.proof-normal-form-and-relation]]; the same argument shows that $s^i r^k \mapsto \tau^i \rho^k$ is a homomorphism. Its image is a subgroup of $S_3$ ([[grp.homs.inverse-of-isomorphism]], part 2, whose proof that the image is a subgroup does not use injectivity); it contains the three elements of $\langle \rho \rangle$ and also $\tau \notin \langle \rho \rangle$, so it has more than $3$ elements, and its order divides $6$ ([[grp.cosets.lagrange]]), so it has $6$ elements and is all of $S_3$. A surjective map between two sets of $6$ elements is a bijection. So each of the six choices gives an isomorphism.

The six are, writing $(\varphi(r), \varphi(s))$: $((1\,2\,3), (2\,3))$, $((1\,2\,3), (1\,3))$, $((1\,2\,3), (1\,2))$, $((1\,3\,2), (2\,3))$, $((1\,3\,2), (1\,3))$, $((1\,3\,2), (1\,2))$. The first is the corner map of [[grp.homs.d3-is-s3]].

**Techniques.** [[tech.pin-down-a-map-by-generator-images]], [[tech.define-on-generators-and-check-relations]], [[tech.compare-sizes-to-force-equality]].

**Where else.** Composing one fixed isomorphism with each automorphism of $S_3$ gives the six; so this count is the order of the automorphism group of $S_3$, studied in [[grp.homs.automorphism-group]] and [[grp.permutations.aut-of-sn]]. Counting homomorphisms by the images of generators is the subject of [[grp.free.von-dyck]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.08 form=prove marking=judged level=3 check=attacked -->
**Exercise 8.** Let $f \colon G \to H$ be a homomorphism.

(a) Show that if $f$ is surjective then $f(Z(G)) \subseteq Z(H)$, and give an example where $f$ is surjective and $f(Z(G)) \ne Z(H)$.
(b) Show that if $f$ is injective then $Z(H) \cap f(G) \subseteq f(Z(G))$.
(c) Give a homomorphism for which neither $f(Z(G)) \subseteq Z(H)$ nor $Z(H) \subseteq f(Z(G))$ holds.
(d) Deduce from (a) and (b) that an isomorphism carries $Z(G)$ onto $Z(H)$.

<details>
<summary>Solution</summary>

(a) Let $z \in Z(G)$ and $y \in H$. Since $f$ is onto, $y = f(g)$ for some $g \in G$, and $f(z) y = f(zg) = f(gz) = y f(z)$. So $f(z) \in Z(H)$.

*Equality can fail.* Let $f \colon S_3 \to \lbrace 1, -1 \rbrace$ be the sign, a surjective homomorphism onto a group with $2$ elements under multiplication ([[grp.permutations.sign]]). The centre of $S_3$ is $\lbrace e \rbrace$: a transposition does not commute with a transposition that moves a different pair of points, and a $3$-cycle $\rho$ does not commute with any transposition $\tau$, since $\tau\rho\tau^{-1} = \rho^{-1} \ne \rho$. So $f(Z(S_3)) = \lbrace 1 \rbrace$, while $\lbrace 1, -1 \rbrace$ is abelian and is its own centre.

(b) Let $h \in Z(H) \cap f(G)$, say $h = f(g)$. For every $x \in G$, $f(gx) = h f(x) = f(x) h = f(xg)$, and since $f$ is injective, $gx = xg$. So $g \in Z(G)$ and $h = f(g) \in f(Z(G))$.

(c) In $C_2 \times S_3$ pairs are multiplied coordinate by coordinate, $(u, v)(u', v') = (uu', vv')$ ([[grp.products.direct-product]]). Let $f \colon C_2 = \lbrace e, c \rbrace \to C_2 \times S_3$ be given by $f(c) = (e, (1\,2))$; it is an injective homomorphism. The centre of $C_2 \times S_3$ is $C_2 \times \lbrace e \rbrace$: an element $(u, v)$ commutes with every $(u', v')$ exactly when $v$ commutes with every $v' \in S_3$, that is when $v \in Z(S_3) = \lbrace e \rbrace$. Now $f(Z(C_2)) = \lbrace (e, e), (e, (1\,2)) \rbrace$ contains $(e, (1\,2))$, which is not central; and $Z(C_2 \times S_3)$ contains $(c, e)$, which is not in the image of $f$ at all.

(d) If $f$ is an isomorphism, (a) gives $f(Z(G)) \subseteq Z(H)$, and (b) gives $Z(H) = Z(H) \cap f(G) \subseteq f(Z(G))$.

Summary: surjectivity carries the centre into the centre, injectivity catches every central element of the image, and an isomorphism has both.

**Techniques.** [[tech.search-the-small-groups-first]] for the witnesses in (a) and (c).

**Where else.** Part (a) applied to a quotient map $G \to G/N$ says that the image of $Z(G)$ is central in $G/N$; the centre is the kernel of the map onto the inner automorphisms in [[grp.homs.inner-automorphisms]]. The centre of a direct product, used in (c), is computed coordinate by coordinate, with products as in [[grp.products.direct-product]]. That the centre is a characteristic subgroup is the case $G = H$ of (d), in [[grp.homs.characteristic-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.09 form=true-false marking=rule level=2 check=attacked -->
**Exercise 9.** True or false? Give an isomorphism, or a feature that tells the groups apart.

(a) $(\mathbb{R}, +) \cong (\mathbb{R}_{>0}, \times)$, the positive reals under multiplication.
(b) $(\mathbb{R}, +) \cong (\mathbb{R}^{\times}, \times)$, the non-zero reals under multiplication.
(c) $(\mathbb{Q}, +) \cong (\mathbb{Q}_{>0}, \times)$, the positive rationals under multiplication.
(d) $(\mathbb{C}^{\times}, \times) \cong (\mathbb{R}^{\times}, \times)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b), (c), (d) False.

(a) $x \mapsto e^x$ is a homomorphism, since $e^{x + y} = e^x e^y$, and it is a bijection from $\mathbb{R}$ onto $\mathbb{R}_{>0}$ with inverse the natural logarithm.

(b) In $\mathbb{R}^{\times}$ the element $-1$ has order $2$. In $(\mathbb{R}, +)$ no element has order $2$: $x + x = 0$ forces $x = 0$. Part 2 of [[grp.homs.isomorphism-invariants]] rules out an isomorphism.

(c) Every element of $\mathbb{Q}$ is a double: $x = x/2 + x/2$. If $f \colon \mathbb{Q} \to \mathbb{Q}_{>0}$ were an isomorphism, every element $f(x) = f(x/2)^2$ of $\mathbb{Q}_{>0}$ would be the square of a positive rational. But $2$ is not: if $(p/q)^2 = 2$ with $p, q$ positive integers and the fraction in lowest terms, then $p^2 = 2q^2$ makes $p$ even, then $q$ even, a contradiction. This is part 6 of [[grp.homs.isomorphism-invariants]], written additively on one side.

(d) In $\mathbb{C}^{\times}$ the element $i$ has order $4$. In $\mathbb{R}^{\times}$, $x^4 = 1$ forces $x^2 = 1$ (as $x^2 > 0$ and $(x^2)^2 = 1$), so no element has order $4$.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** Part (c) uses "being a double", which is the property of a divisible group, [[grp.abelian.divisible-group]]. The torsion in (b) and (d) is the subgroup of [[grp.abelian.torsion-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find two subgroups of $S_4$ that are isomorphic to each other, one normal in $S_4$ and the other not.

<details>
<summary>Solution</summary>

**Answer.** $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which is normal, and $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$, which is not. Both are Klein four-groups. More than one answer is right, and the marking rule is this: the normal subgroup must be $V$, and the other may be any one of
$$W = W_{12} = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace, \quad W_{13} = \lbrace e, (1\,3), (2\,4), (1\,3)(2\,4) \rbrace, \quad W_{14} = \lbrace e, (1\,4), (2\,3), (1\,4)(2\,3) \rbrace .$$
No other pair is an answer; the last paragraph below shows why.

*Both are subgroups and both are Klein four-groups.* In $V$ each element other than $e$ has order $2$, and the product of two distinct ones is the third: for instance $(1\,2)(3\,4) \cdot (1\,3)(2\,4) = (1\,4)(2\,3)$. In $W$ the same holds: $(1\,2)$ and $(3\,4)$ move disjoint points, so they commute and their product is $(1\,2)(3\,4)$. So each is closed under products and inverses, and in each the map sending the three elements of order $2$ to $a$, $b$, $ab$ of $V_4$ is an isomorphism.

*$V$ is normal.* Conjugating a permutation renames the points in its cycles ([[grp.permutations.conjugacy-is-cycle-type]]), so a conjugate of a product of two disjoint transpositions is again one. $V$ contains $e$ and all three such products, so $g V g^{-1} = V$ for every $g$.

*$W$ is not normal.* $(2\,3)(1\,2)(2\,3)^{-1} = (1\,3)$, which is not in $W$.

*Every answer is one of these.* The normal subgroups of $S_4$ are $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$ ([[grp.permutations.normal-subgroups-of-s4]]). Each of $\lbrace e \rbrace$, $A_4$ and $S_4$ is the only subgroup of $S_4$ with its number of elements: for $\lbrace e \rbrace$ and $S_4$ there is nothing to show, and a subgroup with $12$ elements has index $2$, so it is normal ([[grp.cosets.index-two-normal]]) and by the list it is $A_4$. An isomorphic subgroup has the same number of elements (part 1 of [[grp.homs.isomorphism-invariants]]), so none of these three has a non-normal partner, and the normal subgroup of an answer must be $V$. A subgroup isomorphic to $V$ has $4$ elements, and each of its three elements other than $e$ has order $2$ (part 2) and commutes with the others. The elements of order $2$ in $S_4$ are the six transpositions and the three products of two disjoint transpositions. Two different transpositions commute only when they move disjoint pairs of points, and a transposition $(i\,j)$ commutes with a product of two disjoint transpositions only when $(i\,j)$ is one of its two cycles (conjugating by $(i\,j)$ renames the points $i$ and $j$, and so changes any such product that has $i$ and $j$ in different cycles). So if the subgroup contains a transposition $(i\,j)$, the other points being $k$ and $l$, its other two elements are $(k\,l)$ and $(i\,j)(k\,l)$, and it is $W_{12}$, $W_{13}$ or $W_{14}$. If it contains no transposition, it is $e$ with the three products of two disjoint transpositions, which is $V$, and $V$ is normal. None of $W_{12}$, $W_{13}$, $W_{14}$ is normal: each contains two of the six transpositions, while the conjugates of a transposition are all six transpositions ([[grp.permutations.conjugacy-is-cycle-type]]).

So normality is not a property of a group up to isomorphism: it is a property of how a subgroup sits inside a larger group. Part 5 of [[grp.homs.isomorphism-invariants]] says that an isomorphism *of the larger group* preserves normality, which is different.

**Techniques.** None from the registry. The two subgroups are found by listing small subgroups of $S_4$ and testing each against the definition of a normal subgroup; that every answer is one of them is read off from the list of normal subgroups of $S_4$ and from which elements of order $2$ commute.

**Where else.** The normal subgroups of $S_4$ are found in [[grp.permutations.normal-subgroups-of-s4]], and $W$ is the witness of [[grp.permutations.false-every-klein-four-in-s4-is-normal]]; $V$ is the kernel of a homomorphism from $S_4$ onto $S_3$. The difference between a subgroup's isomorphism type and its position is the theme of [[grp.cosets.false-same-index-isomorphic]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** List the subgroups of $D_4 = \langle r, s \rangle$ (with $r^4 = e$, $s^2 = e$, $s r s^{-1} = r^{-1}$) and of $Q_8$, sorted by their number of elements. Which features, among the number of elements, being abelian and the order of the centre, fail to tell $D_4$ and $Q_8$ apart, and does the count of subgroups succeed?

<details>
<summary>Solution</summary>

**Answer.** $D_4$ has $10$ subgroups: $\lbrace e \rbrace$; five of order $2$, namely $\langle r^2 \rangle$, $\langle s \rangle$, $\langle rs \rangle$, $\langle r^2 s \rangle$, $\langle r^3 s \rangle$; three of order $4$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$; and $D_4$. $Q_8$ has $6$: $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$, and $Q_8$. The number of elements ($8$), being non-abelian, and the order of the centre ($2$) do not tell them apart; the count of subgroups does, by part 5 of [[grp.homs.isomorphism-invariants]].

*Orders of subgroups.* A subgroup has $1$, $2$, $4$ or $8$ elements ([[grp.cosets.lagrange]]). A subgroup of order $2$ is $\lbrace e, x \rbrace$ with $x$ of order $2$, so there is one for each element of order $2$: five in $D_4$, one in $Q_8$ (Exercise 1).

*Order $4$.* A group with $4$ elements either has an element of order $4$, and is generated by it, or all its elements other than $e$ have order $2$. In $D_4$ the elements of order $4$ are $r$ and $r^3$, which generate the same subgroup $\langle r \rangle$. A subgroup of the second kind consists of $e$ and three of the five elements of order $2$, namely $r^2$ and the reflections $r^a s$; at most one of the three is $r^2$, so it contains two reflections $r^a s$ and $r^b s$ with $a \ne b$, and their product $r^a s\, r^b s = r^{a - b}$ must have order at most $2$ and lie in the subgroup, so $a - b \equiv 2 \pmod 4$ and $r^2$ is the third element. That gives exactly $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$, and each is closed under products. In $Q_8$ only $-1$ has order $2$, so a subgroup of order $4$ has an element of order $4$ and is generated by it; $\langle i \rangle = \langle -i \rangle = \lbrace \pm 1, \pm i \rbrace$, and likewise for $j$ and $k$, giving three.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** The subgroup lattices of these two groups are drawn in [[grp.zoo.d4]] and [[grp.zoo.q8]]. That every subgroup of $Q_8$ is normal while $D_4$ has non-normal subgroups of order $2$ is another feature that tells them apart; groups with all subgroups normal are [[grp.cosets.dedekind-group]].

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.12 form=true-false marking=rule level=2 check=attacked -->
**Exercise 12.** For each rule on $\mathbb{R}/\mathbb{Z}$, decide whether it defines a map from $\mathbb{R}/\mathbb{Z}$ to itself, and if it does, whether that map is an isomorphism.

(a) $t + \mathbb{Z} \mapsto 2t + \mathbb{Z}$.
(b) $t + \mathbb{Z} \mapsto t/2 + \mathbb{Z}$.
(c) $t + \mathbb{Z} \mapsto -t + \mathbb{Z}$.
(d) $t + \mathbb{Z} \mapsto t^2 + \mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) A map, a surjective homomorphism, not an isomorphism. (b) Not a map. (c) An isomorphism. (d) Not a map.

(a) If $t' = t + m$ with $m \in \mathbb{Z}$ then $2t' = 2t + 2m$, and $2m \in \mathbb{Z}$, so the value does not depend on $t$. It is a homomorphism since $2(t + u) = 2t + 2u$, and onto since $t/2 + \mathbb{Z} \mapsto t + \mathbb{Z}$. It is not injective: $\tfrac12 + \mathbb{Z} \mapsto 1 + \mathbb{Z} = \mathbb{Z}$, the identity, and $\tfrac12 + \mathbb{Z}$ is not the identity.

(b) $0 + \mathbb{Z} = 1 + \mathbb{Z}$, but the rule gives $0 + \mathbb{Z}$ for the first name and $\tfrac12 + \mathbb{Z}$ for the second, and these differ because $\tfrac12 \notin \mathbb{Z}$. So the rule does not define a map.

(c) If $t' = t + m$ then $-t' = -t - m$, so the value is well defined; it is a homomorphism since $-(t + u) = (-t) + (-u)$; and applying it twice gives the identity map, so it is a bijection.

(d) $\tfrac13 + \mathbb{Z} = \tfrac43 + \mathbb{Z}$, but $\tfrac19$ and $\tfrac{16}9$ differ by $\tfrac{15}{9} = \tfrac53$, which is not an integer. So the rule does not define a map.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** The same check is part 1 of [[grp.homs.circle-models.proof-explicit-maps]], and it is what [[grp.homs.quotient-universal-property]] makes automatic. The map in (a) has kernel with $2$ elements, and the first isomorphism theorem ([[grp.homs.first-isomorphism]]) then says that $\mathbb{R}/\mathbb{Z}$ is isomorphic to a quotient of itself by a subgroup of order $2$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Show that every group with $4$ elements is isomorphic to $C_4$ or to $V_4$, and not to both.

<details>
<summary>Solution</summary>

Let $G$ have $4$ elements. The order of each element divides $4$ ([[grp.cosets.lagrange]]).

*If some element $g$ has order $4$*, then $\langle g \rangle$ has $4$ elements, so $G = \langle g \rangle$ is cyclic and $G \cong C_4$ ([[grp.foundations.cyclic-classification]]).

*Otherwise* every element other than $e$ has order $2$. Write $G = \lbrace e, a, b, c \rbrace$. The product $ab$ is not $e$ (else $b = a^{-1} = a$), not $a$ (else $b = e$) and not $b$ (else $a = e$), so $ab = c$; by the same argument with the roles exchanged, $ba = c$, $ac = ca = b$ and $bc = cb = a$. Together with $x^2 = e$ for all $x$ this fixes the whole multiplication table, and it is the table of $V_4 = \lbrace e, a', b', a'b' \rbrace$ under $a \mapsto a'$, $b \mapsto b'$, $c \mapsto a'b'$. So $G \cong V_4$.

*Not both.* $C_4$ has an element of order $4$ and $V_4$ does not, so they are not isomorphic by [[grp.homs.isomorphism-invariants]].

So the condition "$4$ elements and not cyclic" determines the Klein four-group up to isomorphism.

**Techniques.** [[tech.split-cases-by-largest-element-order]], [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]] in "Not both".

**Where else.** The same split by the largest order of an element classifies the groups of order $8$ ([[grp.classification.order-8]]) and of order $p^2$ ([[grp.pgroups.order-p-squared]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** (a) Show that $t + \mathbb{Z}$ has finite order in $\mathbb{R}/\mathbb{Z}$ if and only if $t$ is rational.
(b) Let $n \ge 1$. Show that exactly $n$ elements $x$ of $\mathbb{R}/\mathbb{Z}$ satisfy $nx = 0$, and list them.
(c) Deduce that $\mathbb{R}/\mathbb{Z}$ is not isomorphic to $(\mathbb{R}, +)$ or to $(\mathbb{R}^{\times}, \times)$, and find the number of matrices $A \in SO_2(\mathbb{R})$ with $A^n = I$.

<details>
<summary>Solution</summary>

(a) For an integer $n \ge 1$, $n(t + \mathbb{Z}) = nt + \mathbb{Z}$, which is the identity $\mathbb{Z}$ exactly when $nt \in \mathbb{Z}$. Some $n \ge 1$ has $nt \in \mathbb{Z}$ exactly when $t = m/n$ for integers $m$, $n$ with $n \ge 1$, that is when $t$ is rational.

(b) $nx = 0$ with $x = t + \mathbb{Z}$ means $nt \in \mathbb{Z}$, that is $t = k/n$ for an integer $k$. Two such cosets $k/n + \mathbb{Z}$ and $k'/n + \mathbb{Z}$ are equal exactly when $(k - k')/n \in \mathbb{Z}$, that is when $k \equiv k' \pmod n$. So the solutions are the $n$ distinct cosets $k/n + \mathbb{Z}$ for $k = 0, 1, \dots, n - 1$.

(c) In $(\mathbb{R}, +)$ only $0$ has finite order, since $nt = 0$ with $n \ge 1$ forces $t = 0$; but $\tfrac12 + \mathbb{Z}$ has order $2$ in $\mathbb{R}/\mathbb{Z}$. In $\mathbb{R}^{\times}$ the elements of finite order satisfy $x^n = 1$ for some $n \ge 1$, so $|x| = 1$ and $x = \pm 1$: only two; but $\mathbb{R}/\mathbb{Z}$ has infinitely many, by (a). By part 2 of [[grp.homs.isomorphism-invariants]], neither group is isomorphic to $\mathbb{R}/\mathbb{Z}$.

By [[grp.homs.circle-models]], $t + \mathbb{Z} \mapsto$ (rotation by $2\pi t$) is an isomorphism from $\mathbb{R}/\mathbb{Z}$ onto $SO_2(\mathbb{R})$, written additively on one side and multiplicatively on the other. An isomorphism carries the solutions of $nx = 0$ onto the solutions of $A^n = I$, because $f(nx) = f(x)^n$ and $f$ is a bijection sending $0$ to $I$. So there are exactly $n$ such matrices, the rotations by $2\pi k/n$ for $k = 0, \dots, n - 1$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in the last paragraph; [[tech.distinguish-by-an-invariant]] in (c).

**Where else.** The elements of finite order form the subgroup $\mathbb{Q}/\mathbb{Z}$, described in [[grp.zoo.q-and-q-mod-z]]; the subgroup of $\mathbb{T}$ they correspond to is the group of all roots of unity. That a finite subgroup of the multiplicative group of a field is cyclic, [[grp.abelian.finite-subgroup-of-field-cyclic]], is the same count of solutions of $x^n = 1$.

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.15 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 15.** The lines below, put in the right order, prove that $(\mathbb{Z}, +)$ and $(\mathbb{Q}, +)$ are not isomorphic. Two of the lines do not belong to the proof. Give the order and name the two lines left out.

- A. Then $q/2 = mq$ for some integer $m$, and dividing by $q$ gives $m = 1/2$.
- B. Suppose $f \colon \mathbb{Z} \to \mathbb{Q}$ is an isomorphism, and put $q = f(1)$.
- C. Both groups are infinite and countable, so they have the same number of elements.
- D. Every integer is $k \cdot 1$, so every element of $\mathbb{Q} = f(\mathbb{Z})$ is $f(k \cdot 1) = kq$ for some integer $k$.
- E. As every rational number is an integer multiple of $q$ and $\mathbb{Q}$ is not $\lbrace 0 \rbrace$, $q \ne 0$.
- F. But $1/2$ is not an integer, a contradiction; so no isomorphism exists.
- G. Since both groups are abelian, the inverse of $f$ is a homomorphism.

<details>
<summary>Solution</summary>

**Answer.** B, D, E, A, F. Lines C and G do not belong.

The order is forced. B introduces $f$ and $q$, which every other line of the proof mentions, so it comes first. D uses that $f$ is onto and preserves multiples, and needs $f$ and $q$ from B. E needs D: it uses that every rational number is a multiple of $q$. A needs D to write $q/2$ as $mq$, and needs $q \ne 0$ from E to divide; so A comes after both D and E. F closes the contradiction from A. Line C is true but does not help: equal size is necessary for an isomorphism, not sufficient. Line G is true for every isomorphism, abelian or not ([[grp.homs.inverse-of-isomorphism]]), and the proof does not use the inverse.

**Techniques.** [[tech.distinguish-by-an-invariant]]: being cyclic.

**Where else.** The group $\mathbb{Q}$ is not even finitely generated; its data sheet is [[grp.zoo.q-and-q-mod-z]]. Exercise 9(c) uses "being a double", another feature of $\mathbb{Q}$ that $\mathbb{Z}$ lacks.

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Consider three groups with $16$ elements:

- $G_1 = C_4 \times C_4$;
- $G_2 = Q_8 \times C_2$, where in $G_1$ and $G_2$ pairs are multiplied coordinate by coordinate ([[grp.products.direct-product]]);
- $G_3$, the set of pairs $(i, j)$ of integers modulo $4$ with the product $(i, j)(k, l) = (i + (-1)^j k,\ j + l)$.

(a) Take as given that $G_3$ is a group. Count the elements of each order in each group.
(b) Which of the three are isomorphic?
(c) What does this say about the false statement that equal counts of elements of each order force an isomorphism, and how small can a witness to it be?

<details>
<summary>Solution</summary>

(a) All three have $1$ element of order $1$, $3$ of order $2$ and $12$ of order $4$.

*$G_1$.* $(x, y)$ has order dividing $2$ exactly when $x, y \in \lbrace 0, 2 \rbrace$: four elements, three of them of order $2$. Every element has order dividing $4$, so the other $12$ have order $4$.

*$G_2$.* $(q, y)$ with $q \in Q_8$, $y \in C_2$ has order the least common multiple of the orders of $q$ and $y$. It has order dividing $2$ exactly when $q = \pm 1$: four elements, three of order $2$; the other twelve, with $q \in \lbrace \pm i, \pm j, \pm k \rbrace$, have order $4$.

*$G_3$.* Squaring, $(i, j)^2 = (i + (-1)^j i,\ 2j)$. If $j$ is even this is $(2i, 0)$, and if $j$ is odd it is $(0, 2)$. So $(i, j)^2 = (0, 0)$ exactly for $(0, 0), (2, 0), (0, 2), (2, 2)$, and three of these have order $2$. Every square is $(0,0)$, $(2, 0)$ or $(0, 2)$, each of which squares to $(0, 0)$; so every element has order dividing $4$, and the remaining $12$ have order $4$.

(b) None. $G_1$ is abelian; $G_2$ is not, as $Q_8$ is not; and $G_3$ is not, as $(1, 0)(0, 1) = (1, 1)$ while $(0, 1)(1, 0) = (-1, 1) = (3, 1)$. So $G_1$ is isomorphic to neither. To separate $G_2$ from $G_3$ look at the set of squares (part 6 of [[grp.homs.isomorphism-invariants]]). In $G_2$ the squares are $(q^2, y^2)$ with $q^2 \in \lbrace 1, -1 \rbrace$ and $y^2 = e$: two elements. In $G_3$ the squares, found in (a), are $(0, 0)$, $(2, 0)$ and $(0, 2)$: three elements. So $G_2 \not\cong G_3$. The order of the centre does not help here: both centres have $4$ elements.

(c) Each pair from the three is a witness to [[grp.homs.false-same-order-profile-isomorphic]], with $16$ elements against $27$ for the witness given there. *What else a reader might find.* No witness has fewer than $16$ elements. Granting the lists of groups of each order up to $15$ ([[grp.classification.order-up-to-15]]), this can be checked order by order: the only orders with more than one group are $4, 6, 8, 9, 10, 12, 14$, and in each the groups have different counts. For order $8$ this is Exercise 1; for order $12$ the five groups $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$ and the dicyclic group have $1, 3, 3, 7, 1$ elements of order $2$, and the two pairs with equal counts are separated by an element of order $12$ in $C_{12}$ and of order $6$ in $C_6 \times C_2$. The group $G_3$ is a semidirect product $C_4 \rtimes C_4$ ([[grp.products.semidirect-product]]), which is where its multiplication rule comes from.

**Techniques.** [[tech.count-elements-by-order]], [[tech.distinguish-by-an-invariant]], [[tech.search-the-small-groups-first]].

**Where else.** The groups of order $16$ are a standard source of such pairs; groups of order $p^3$ give the witness of order $27$ ([[grp.pgroups.order-p-cubed]]).

</details>

<!-- unit: kind=exercise id=x.grp.homs.isomorphisms.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** (a) Show that if $G$ and $H$ are finite and each has an injective homomorphism into the other, then $G \cong H$.
(b) Find two groups $G$ and $H$, each with an injective homomorphism into the other, that are not isomorphic.

<details>
<summary>Solution</summary>

(a) An injective map $G \to H$ gives $|G| \le |H|$ and one $H \to G$ gives $|H| \le |G|$. So $|G| = |H|$, and the injective homomorphism $G \to H$ is a bijection between finite sets of the same size, hence an isomorphism.

(b) Let $H$ be the set of sequences $(y_1, y_2, y_3, \dots)$ of integers modulo $4$ with only finitely many terms non-zero, under termwise addition, and let $G$ be the set of sequences $(x_1, x_2, \dots)$ of the same kind except that $x_1$ is an integer modulo $2$. Both are abelian groups.

*$H$ into $G$.* The shift $(y_1, y_2, \dots) \mapsto (0, y_1, y_2, \dots)$ is an injective homomorphism.

*$G$ into $H$.* Let $d \colon \mathbb{Z}/2 \to \mathbb{Z}/4$ send $0 \mapsto 0$ and $1 \mapsto 2$; it is an injective homomorphism, since $2 + 2 = 0$ in $\mathbb{Z}/4$. Then $(x_1, x_2, x_3, \dots) \mapsto (d(x_1), x_2, x_3, \dots)$ is an injective homomorphism.

*Not isomorphic.* Call an element a *double* if it is $u + u$ for some $u$. Let $f \colon G \to H$ be an isomorphism. By part 6 of [[grp.homs.isomorphism-invariants]], written additively, $f$ maps the set of doubles of $G$ onto the set of doubles of $H$; as $f$ is injective, an element $x$ of $G$ is a double if and only if $f(x)$ is. By part 2, $x$ has order $2$ if and only if $f(x)$ has. So $f$ would carry an element of order $2$ that is not a double to an element of order $2$ that is not a double. In $H$ every element of order $2$ is a double: $2y = 0$ means every term is $0$ or $2$, and then $y = u + u$ where $u$ has a term $1$ wherever $y$ has a $2$. In $G$ the element $(1, 0, 0, \dots)$ has order $2$ but is not a double, since the first term of $u + u$ is $2u_1 = 0$ in $\mathbb{Z}/2$. So $G$ has an element of order $2$ that is not a double and $H$ has none, and $G \not\cong H$.

*What else a reader might find.* Free groups of ranks $2$ and $3$ give another pair: the free group of rank $3$ is a subgroup of the free group of rank $2$ ([[grp.free.schreier-index-formula]]), the other embedding is plain, and the ranks differ ([[grp.free.rank]]).

**Techniques.** [[tech.test-against-infinite-groups]], [[tech.distinguish-by-an-invariant]], [[tech.compare-sizes-to-force-equality]] in (a).

**Where else.** The analogous statement for sets, with injective maps, is true (the Schröder–Bernstein theorem); for groups the hypothesis that $G$ and $H$ are finite cannot be dropped, by part (b). The same contrast between finite and infinite appears in [[grp.foundations.false-not-isomorphic-to-proper-subgroup]].

</details>

## Techniques in this lesson

**[[tech.distinguish-by-an-invariant]]: to show two groups are not isomorphic, find a feature every isomorphism preserves on which they differ.** The theorem [[grp.homs.isomorphism-invariants]] is the list of features. Used here in the example of telling groups apart, the false statements on equal orders and equal order counts, and Exercises 1, 4, 5, 9, 11, 13, 14, 15, 16 and 17, with these features: the number of elements of each order (1, 4, 5, 9, 13, 14), being abelian (5, 16), being cyclic (15), the number of subgroups (11), squares or doubles (9, 16, 17). Where else: [[grp.classification.order-8]], [[grp.classification.order-12]], [[grp.pgroups.order-p-cubed]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a fact across an isomorphism instead of proving it again.** Used in Proof A of the theorem on invariants (each defining equation carried to $H$), in the example of $\mathbb{R}/\mathbb{Z}$ as an interval (the operation carried from cosets to numbers), and in Exercise 14 (rotations of finite order counted through $\mathbb{R}/\mathbb{Z}$). Where else: [[grp.foundations.transport-of-structure]]; [[grp.actions.stabilisers-conjugate]], where conjugation is the isomorphism; [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.count-elements-by-order]]: sort the elements of a finite group by their order.** Used in Exercises 1, 4, 13 and 16. Where else: [[grp.classification.order-8]]; [[grp.foundations.cyclic-by-counting]].

**[[tech.compare-sizes-to-force-equality]]: prove only injectivity (or only surjectivity) and let equal sizes do the rest.** Used in Proof B that $D_3 \cong S_3$ (an injective map between sets of $6$), in Exercise 7 (a surjective one) and in Exercise 17(a). Where else: [[grp.products.internal-direct-product]]; [[grp.products.crt]]; [[grp.free.von-dyck]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed the group in a symmetric group by an action that only the identity fixes, then compare orders.** Used in Proof B of [[grp.homs.d3-is-s3]]: the action on corners, and $6 = 3!$. Where else: the rotations of a cube form a copy of $S_4$, through their action on the four long diagonals ([[grp.zoo.s4]]); [[grp.linear.exceptional-isomorphisms]]; [[grp.linear.finite-subgroups-of-so3]].

**[[tech.rewrite-to-a-normal-form]]: push every word into one shape, such as $a^i b^j$.** Used in Proof A that $D_3 \cong S_3$ (the shape $s^i r^k$) and in the example of conditions that fix $Q_8$ (the shape $a^i b^j$, which also gave the product formula). Where else: [[grp.free.dihedral-presentation]]; [[grp.free.dicyclic-presentation]]; [[grp.classification.order-8]].

**[[tech.define-on-generators-and-check-relations]] and [[tech.pin-down-a-map-by-generator-images]].** Used together in Exercise 7: the images of the generators are listed by their orders, which bounds the number of isomorphisms by six, and each candidate is checked against the relation $s r s^{-1} = r^{-1}$; that each candidate is onto then comes from a count, the image having more than $3$ elements and an order dividing $6$. The first is also the core of Proof A that $D_3 \cong S_3$. Where else: [[grp.free.von-dyck]]; [[grp.homs.aut-of-cyclic]].

**[[tech.check-on-generators]]: to prove something for every element, show that the elements for which it holds form a subgroup containing a generating set.** Used at the end of Proof A that $D_3 \cong S_3$: the elements on which $\varphi$ and $\psi$ agree form a subgroup containing $r$ and $s$, so $\varphi = \psi$. Where else: [[grp.cosets.centraliser]]; showing that a subgroup is normal by conjugating its generators ([[grp.cosets.normal-subgroup]]).

**[[tech.check-well-definedness]]: a rule on cosets must give the same value for two names of one coset.** Used in the proof of [[grp.homs.circle-models]] and in Exercise 12, where two rules fail. Where else: [[grp.cosets.quotient-group]]; [[grp.homs.quotient-universal-property]].

**[[tech.split-cases-by-largest-element-order]].** Used in Exercise 13 (an element of order $4$, or every element of order at most $2$). Where else: [[grp.classification.order-8]]; [[grp.pgroups.order-p-squared]].

**[[tech.search-the-small-groups-first]] and [[tech.drop-a-hypothesis]].** The false statements were found by dropping one hypothesis at a time: $n = 3$ in [[grp.homs.false-dn-is-sn]], bijectivity in [[grp.homs.false-hom-carries-centre]], the group structure in [[grp.homs.false-monotone-bijection-inverse-monotone]]; their witnesses, with those of the false statement on equal orders and of Exercise 8, are small: $C_4$ and $V_4$, $D_4$ inside $S_4$, the subgroup $\lbrace e, (1\,2) \rbrace$ inside $S_3$, an ordered set with two elements, and in Exercise 8 the sign map on $S_3$ and the group $C_2 \times S_3$. Where else: [[grp.cosets.false-same-index-isomorphic]]; [[grp.foundations.false-same-order-isomorphic]].

**[[tech.test-against-infinite-groups]].** Used in Exercise 17, where a fact about finite groups (mutual embeddings force an isomorphism) fails for infinite ones, and in the example of the embedding $n \mapsto 2n$. Where else: [[grp.foundations.false-not-isomorphic-to-proper-subgroup]]; [[grp.zoo.q-and-q-mod-z]].

Exercises 2, 3, 6 and 10 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson uses.** Homomorphisms and their basic properties ([[grp.homs.homomorphism]]); the order of an element ([[grp.foundations.order-of-element]]); the centre and normal subgroups ([[grp.cosets.centre]], [[grp.cosets.normal-subgroup]]); quotient groups, for $\mathbb{R}/\mathbb{Z}$ ([[grp.cosets.quotient-group]]); equivalence relations ([[grp.order.equivalence-and-partition]]); and, as a forward reference used only for concrete groups such as $C_4 \times C_2$ and $Q_8 \times C_2$, direct products ([[grp.products.direct-product]]).
- **Where it was met before.** The definition of an isomorphism and the fact that it preserves orders of elements were first stated in the foundations cluster ([[grp.foundations.isomorphic-groups]], [[grp.foundations.isomorphism-preserves-order]]). The theorem on invariants here generalises the second: it adds the centre, subgroups with their orders, indices and normality, and squares. The false statement that groups of equal order are isomorphic is [[grp.foundations.false-same-order-isomorphic]], with the same witness.
- **What uses it.** Every later statement of the form "$G \cong H$" in the cluster: the first isomorphism theorem ([[grp.homs.first-isomorphism]]), which also gives a second proof that $\mathbb{R}/\mathbb{Z}$ is isomorphic to the circle, without the check that the map is well defined; and automorphisms ([[grp.homs.automorphism-group]]), which are the isomorphisms of a group with itself; by Exercise 7, the isomorphisms from $D_3$ to $S_3$ are as many as the automorphisms of $S_3$.
- **What it contrasts with.** Cayley's theorem ([[grp.permutations.cayley]]) embeds $D_3$ in $S_6$ through its action on itself; the action on corners embeds it in $S_3$, onto. For ordered sets, the inverse of a bijection that preserves the order need not preserve it ([[grp.order.order-isomorphism]]), and so an isomorphism of ordered sets is defined differently from an isomorphism of groups.
- **What it is easily confused with.** Equal order, equal counts of elements by order, and the existence of a bijection fixing $e$ are each weaker than being isomorphic; each is a false statement above with a witness. Being normal is a property of a subgroup's position, not of its isomorphism type (Exercise 10).
- Conditions that determine a group up to isomorphism, as in the example of $Q_8$, are made systematic by presentations ([[grp.free.presentation]]).

## Check record

Written on 2026-12-04 and attacked twice, both times on 2026-12-04. In each round a second agent, given only the text, examined every unit and tried to break it. Round 1 recomputed the group $G_3$ of Exercise 16, the unitriangular group over $\mathbb{Z}/3$ and the permutation products of Case 1 and Exercise 6, checked the rest by hand, found no false mathematics and no wrong answer, and raised 13 objections. Round 2 re-derived every unit added or changed in round 1 and found it sound: the pair with all $36$ table entries, the definition [[grp.homs.isomorphic-groups]] with its remark on classes, both proofs that $D_3 \cong S_3$ and their comparison, [[grp.homs.false-same-order-isomorphic]], [[grp.homs.false-dn-is-sn]], and Exercises 7, 15 and 17; so each of these was attacked in round 2 as well. It also rechecked Exercises 1, 6, 11 and 16, the unitriangular witness, the example on $Q_8$, parts 2 and 5 of Proof A of the theorem on invariants and the models of the circle, found no error and no gap, and raised 4 small objections. All 17 objections are answered below; none is open, so no unit is marked `disputed`. Every unit is marked `attacked`.

**Objections of round 1 and how they were answered.**

1. `x.grp.homs.isomorphisms.15`, gap. The order of the lines was not unique: the line "every rational number is an integer multiple of $q$" only restated the line before it, and the line "$q \ne 0$" followed from either, so two orders were valid and the solution's claim that one needed the other was false. *Fixed:* the restating line was merged into the line it restated, the line "$q \ne 0$" now states that it uses that every rational is a multiple of $q$, and the lines were relettered. The answer is now B, D, E, A, F with C and G left out, and the solution says why each line must follow the ones before it.
2. `x.grp.homs.isomorphisms.17`, gap. Part (b) concluded "not isomorphic" from "an isomorphism carries doubles to doubles", which does not stop a non-double going to a double. *Fixed:* the solution now says that $f$ maps the doubles onto the doubles (part 6) and is injective, so $x$ is a double exactly when $f(x)$ is; with part 2 this carries an element of order $2$ that is not a double to one in $H$, and $H$ has none.
3. `grp.homs.d3-is-s3.proof-faithful-action-and-count`, gap. Titled as a proof of both parts, it did not derive the formula $\varphi(s^i r^k) = (2\,3)^i (1\,2\,3)^k$ of part 1, and the comparison said it did not produce the formula. *Fixed:* the proof now reads off $\varphi(r)$ and $\varphi(s)$ and derives the formula from the normal form and the homomorphism property; [[grp.zoo.dn]] is added to its Uses, and the comparison now says how Proof B gets the formula.
4. `grp.homs.isomorphic-groups`, gap. The remark on why isomorphism classes are not sets claimed this for any group but argued it only for the trivial group. *Fixed:* the remark now shows, by carrying the operation of $G$ along a bijection that puts a given set $x$ in place of $e$, that every set is an element of some group isomorphic to $G$.
5. `x.grp.homs.isomorphisms.07` and the techniques section, unclear. The techniques paragraph said the image is all of $S_3$ because it is a subgroup containing a generating set, while the solution used a count; [[tech.check-on-generators]] was tagged but not used. *Fixed:* the paragraph now describes the count; the tag was removed from Exercise 7, whose solution now cites [[grp.cosets.lagrange]] and the proof that an image is a subgroup. The move of [[tech.check-on-generators]] is now made where it belongs, at the end of Proof A that $D_3 \cong S_3$ (the elements on which $\varphi$ and $\psi$ agree form a subgroup containing $r$ and $s$), and it has its own paragraph in the techniques section.
6. Front matter, nit. Several prerequisites used in the lesson were missing from `assumes`, and the reason for Lagrange's theorem omitted Exercise 7. *Fixed:* added [[grp.cosets.prime-order-cyclic]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.permutations.sign]], [[grp.zoo.v4]], [[grp.zoo.d4]], [[grp.zoo.heisenberg-p]] and [[grp.foundations.transport-of-structure]], each with a reason; Exercise 7 added to the reason for Lagrange's theorem. *Corrected in round 2:* this record first said that each reason lists the units that use the prerequisite. Round 2 showed that several reasons were incomplete and that direct products were used without being assumed (round-2 objection 1).
7. `grp.homs.false-same-order-isomorphic`, nit. "A group of prime order is cyclic" was given as the reason for order $1$, which is not prime. *Fixed:* order $1$ now has its own reason, and the "no smaller witness" sentence says that every order below $4$ is $1$ or a prime.
8. `grp.homs.false-dn-is-sn`, nit. The witness needed the corners labelled in order round the square, and the labelling was not stated. *Fixed:* the labelling, and which corners are neighbours and which opposite, is now stated.
9. Comparison of the two proofs that $D_3 \cong S_3$, nit. The claim that Proof A applies to any group of order $6$ with such generators needed the distinctness of the six products $s^i r^k$, which Proof A took from the data sheet on $D_n$. *Fixed:* the comparison now gives the step: the six products are closed under multiplication, so they are the whole group, and there are $6$ elements.
10. `x.grp.homs.isomorphisms.17`, nit. "For groups it holds only with finiteness" could be read as "never for infinite groups", which is false. *Fixed:* now "the hypothesis that $G$ and $H$ are finite cannot be dropped, by part (b)".
11. `x.grp.homs.isomorphisms.17`, nit. The form was `example-hunt`, but part (a) is a proof. *Fixed:* the form is now `prove`; part (b) also ends in a proof that the two groups found are not isomorphic. The lesson keeps eight forms, with `example-hunt` in Exercise 10.
12. Techniques section, paragraph on searching small groups and dropping a hypothesis, nit. The list of witnesses left out the two-element ordered set and $C_2 \times S_3$. *Fixed:* the list now also names the two-element ordered set and $C_2 \times S_3$. *Corrected in round 2:* this record first said that the list names every witness of the false statements. It does not: it names the witnesses of the three statements with a dropped hypothesis, of the false statement on equal orders and of Exercise 8, and it leaves out the $27$-element witness of [[grp.homs.false-same-order-profile-isomorphic]], which is not small (round-2 objection 4).
13. `grp.homs.pair-triangle-and-powers-of-two`, nit. The prompt asked for the multiplication table of the first group, but Case 1 gave only the correspondence with permutations. *Fixed:* Case 1 now gives the full multiplication table of the six symmetries, the prompt says which tables to use, and the answer says what relabelling the table gives.

**Objections of round 2 and how they were answered.** Round 2 judged round-1 objections 1 to 5 and 7 to 13 properly resolved, and objection 6 only partly; the rest of it is round-2 objection 1.

1. Front matter `assumes`, nit. Several reasons were incomplete: [[grp.zoo.dn]] named only Proof A, though Proof B and Exercises 6, 7 and 11 use the normal form; [[grp.zoo.q8]] left out the example of telling groups apart, Exercise 5(c) and Exercise 16; [[grp.zoo.v4]] left out Exercise 5(d); [[grp.zoo.d4]] left out [[grp.homs.false-dn-is-sn]]. Direct products were used (Exercise 8(c), Exercise 16) but neither assumed nor defined. *Fixed:* the four reasons are completed; [[grp.products.direct-product]] is added to `assumes` as a forward reference used only for concrete groups, with every place that uses it; Exercise 8(c) and the statement of Exercise 16 now say that pairs are multiplied coordinate by coordinate and cite it; the Connections line on what the lesson uses names it.
2. `x.grp.homs.isomorphisms.10`, unclear. More than one answer is right, and the solution gave only one, so a marker following a rule could reject a right answer. *Fixed:* the answer now states the marking rule (the normal subgroup must be $V$; the other may be any of the three Klein four-subgroups $W_{12}$, $W_{13}$, $W_{14}$ that contain a transposition), and a new paragraph proves that no other pair is an answer, from the list of normal subgroups of $S_4$ and from which elements of order $2$ commute. While making this fix, the "Where else" line was found to cite [[grp.permutations.normal-subgroups-of-sn]], which is about $n \ge 5$; it now cites [[grp.permutations.normal-subgroups-of-s4]], and the solution cites the same unit. The script now asserts the full set of answers.
3. Techniques section and `x.grp.homs.isomorphisms.13`, nit. Exercise 13 tells $C_4$ from $V_4$ by an element of order $4$, but neither its Techniques line nor the paragraph on [[tech.distinguish-by-an-invariant]] listed it. *Fixed:* Exercise 13 is added to both.
4. Check record, round-1 item 12, nit. It claimed that the techniques paragraph names every witness of the false statements, which is not so. *Fixed:* item 12 is corrected above to say which witnesses the paragraph names; leaving out the $27$-element witness is right for a list of small witnesses.

**The mark `script` after round 2.** A unit is marked `script` only if the script asserts every concrete claim in it. The answer of a find-flaw or order-lines exercise, and a proof of a general statement, are not things a script asserts; instances of them may be, and are listed below as instances. On this rule `script` was removed from the examples [[grp.homs.eg-telling-groups-apart]] (the row on $\mathbb{Z}$ and $\mathbb{Q}$), [[grp.homs.eg-quaternion-by-conditions]] (a statement about every group with the conditions), [[grp.homs.eg-embedding-onto-image]] (the infinite group $\mathbb{Z}$, and the remark on finite groups) and [[grp.homs.eg-r-mod-z-as-interval]] (real numbers); from [[grp.homs.false-same-order-isomorphic]] (that no witness has fewer than $4$ elements is argued for all groups of those orders) and [[grp.homs.false-dn-is-sn]] ($2n < n!$ for every $n \ge 4$); and from Exercises 5 (part (a) is about every group with $5$ elements), 6 (find-flaw), 8 (proofs), 12 (maps on $\mathbb{R}/\mathbb{Z}$) and 16 (part (c) argues about every group of order below $16$). Proof A that $D_3 \cong S_3$ keeps the mark: it is about two particular groups of six elements, and the script asserts its conclusion and each of its computations.

**Script.** `checks/isomorphisms.py` computes in explicit models (permutations as tuples composed right to left, the symmetries of the triangle and the square as rotation and reflection matrices, $Q_8$ as signed quaternion units, products of cyclic groups as tuples, the unitriangular group over $\mathbb{Z}/3$ as triples). It asserts every concrete claim of the units marked `script`:

- the pair: the six corner permutations, the product $(1\,2\,3)(2\,3) = (1\,2)$ and $rs = sr^2$, every entry of the table of the six symmetries and of its relabelling by permutations, and that $k \mapsto 2^k$ is a bijective homomorphism from $\mathbb{Z}/4$ to the units modulo $5$ with the tables shown;
- Proof A that $D_3 \cong S_3$: $\sigma^2 = \rho^3 = e$ and $\sigma\rho\sigma^{-1} = \rho^{-1}$; the product formula $(\ast)$ in $S_3$ for all $36$ pairs, and in $D_3$ for all $36$ pairs in the matrix model, with $s r^k s^{-1} = r^{-k}$; the six values, distinct; and that $\psi$ agrees with the corner map on all six elements;
- the false statements on equal counts of orders (product rule against matrix multiplication, the power formula for $n \le 30$, which covers every $n \ge 1$ because both sides depend only on $n$ modulo $3$, the order counts, and the non-commuting pair), on bijections of $C_4$ (the failing product, and that exactly two of the six bijections fixing $e$ are automorphisms) and on centres ($Z(S_3) = \lbrace e \rbrace$ and the two products);
- Exercises 1 (the five rows of counts), 4 (the three groups of units and the stated isomorphisms), 7 (by testing all $720$ bijections from $D_3$ to $S_3$), 10 (all $30$ subgroups of $S_4$; the normal ones; that the pairs of isomorphic subgroups, one normal and one not, are exactly $V$ with each of $W_{12}$, $W_{13}$, $W_{14}$) and 11 (all subgroups of $D_4$ and $Q_8$, by testing every subset).

It also asserts instances only, which do not earn the mark: the four rows that tell groups apart, for the finite groups; the three equations in $Q_8$, the product formula against quaternion multiplication, and the $C_2$ witness; the embeddings of $C_2$ in $S_3$ and of $S_3$ in $S_4$, and $n \mapsto 2n$ on a range of integers; the interval model on rationals with denominator at most $12$; the element orders in $C_4$ and $V_4$, and that $2, 3, 5, 7$ are prime; that $(1\,2)$ is not in the image of $D_4$ in $S_4$, and $2n < n!$ and the injectivity of the corner map for $4 \le n \le 12$; the witnesses of Exercise 5; the products in the steps of Exercise 6, and the product that its wrong step computed; the witnesses of Exercise 8; the witness numbers of Exercise 12; and in Exercise 16, that $G_3$ is a group, the order counts, centres and squares of the three groups, and the order counts of models of the groups of each order from $4$ to $14$ that has more than one group.

The general proofs, the circle and its matrices, Proof B that $D_3 \cong S_3$, and Exercises 2, 3, 9, 13, 14, 15 and 17 are not checked by the script.
