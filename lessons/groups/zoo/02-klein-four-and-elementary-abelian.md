---
id: lesson.grp.zoo.klein-four-and-elementary-abelian
title: The Klein four-group and the elementary abelian groups
cluster: grp.zoo
state: draft
assumes:
  - id: grp.foundations.exponent-two-abelian
    reason: Proof B of the characterisation of V_4, the remark after the definition of an elementary abelian group (for p = 2 the word abelian is redundant) and the solution of Exercise 12 use that a group in which every square is the identity is abelian.
  - id: grp.products.direct-product
    reason: V_4 is introduced as C_2 x C_2 and C_p^n as a product of n copies of C_p; the binary words of length n are the product of n copies of the group with two elements.
  - id: grp.products.internal-direct-product
    reason: Proof B of the characterisation of V_4 recognises a group of order 4 as the internal direct product of two subgroups of order 2.
  - id: grp.cosets.lagrange
    reason: Proof A of the characterisation of V_4 and the proof of the subgroup lattice use that the order of an element or a subgroup divides the order of the group; so does the solution of Exercise 2.
  - id: grp.cosets.product-formula
    reason: Proof B of the characterisation of V_4 counts the set HK of products as |H||K|/|H ∩ K|.
  - id: grp.pgroups.elementary-abelian
    reason: The definition of an elementary abelian group quotes that such a group is a vector space over F_p, and every statement about C_p^n here is proved with that structure.
  - id: grp.homs.automorphism-group
    reason: The two theorems on automorphisms and the false statement on abelian automorphism groups need the definition of Aut(G) as a group under composition.
  - id: grp.homs.characteristic-subgroup
    reason: The false statement that every subgroup of an abelian group is characteristic needs the definition of a characteristic subgroup.
  - id: grp.homs.first-isomorphism
    reason: The proof that the even-weight words have index 2, and the solutions of Exercises 14 and 15, identify a quotient or count cosets through the image of a homomorphism.
  - id: grp.linear.order-of-gl
    reason: The order of Aut(C_p^n) is the order of GL_n(F_p); it is quoted from there and derived again here by counting ordered bases.
  - id: grp.permutations.cycle-decomposition
    reason: The model of V_4 inside S_4 is described by double transpositions, and products of permutations are computed from cycles.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The example of V_4 as a normal subgroup of S_4 and the solutions of Exercises 13 and 14 use that conjugacy classes of S_4 are the cycle types.
techniques: [tech.pin-down-a-map-by-generator-images, tech.identify-by-a-faithful-action-and-order, tech.do-linear-algebra-over-fp, tech.partition-and-compare-sizes, tech.count-by-successive-choices, tech.count-two-ways, tech.transport-structure-along-an-isomorphism, tech.distinguish-by-an-invariant, tech.build-normal-subgroups-from-classes, tech.identify-a-quotient-by-a-surjection, tech.tabulate-and-guess]
connections:
  - from: grp.zoo.elementary-abelian
    rel: generalises
    to: grp.zoo.v4
    reason: V_4 is C_2 x C_2, the elementary abelian group with p = 2 and n = 2.
  - from: grp.zoo.v4-automorphisms
    rel: specialises
    to: grp.zoo.elementary-abelian-automorphisms
    reason: For p = 2 and n = 2 the theorem Aut(C_p^n) = GL_n(F_p) reads Aut(V_4) = GL_2(F_2), a group of order 6, and Proof B of the theorem on V_4 is that argument.
  - from: grp.zoo.elementary-abelian-automorphisms
    rel: uses
    to: grp.linear.order-of-gl
    reason: The order of Aut(C_p^n) is the order of GL_n(F_p), counted by ordered bases.
  - from: grp.zoo.elementary-abelian-subgroup-count
    rel: same-idea-as
    to: grp.linear.order-of-gl
    reason: Proof B of the subgroup count counts ordered linearly independent k-tuples by successive choices, which for k = n is the count of ordered bases giving the order of GL_n(F_p).
  - from: grp.zoo.false-abelian-group-has-abelian-automorphism-group
    rel: contrasts-with
    to: grp.homs.aut-of-cyclic
    reason: The automorphism group of a cyclic group is the abelian group of units modulo n, while V_4, abelian but not cyclic, has the non-abelian automorphism group S_3.
  - from: grp.zoo.s4
    rel: uses
    to: grp.zoo.v4
    reason: The copy of V_4 made of the identity and the three double transpositions is a normal subgroup of S_4 with quotient S_3 (Exercise 14).
  - from: grp.zoo.v4-characterisation
    rel: illuminates
    to: grp.classification.order-up-to-7
    reason: The characterisation settles order 4 in the list of groups of small order, since every group of order 4 is C_4 or V_4.
checks:
  scripts: [checks/klein_elementary.py]
  attack: {date: 2026-12-04, objections: 17, open: 0, note: "Two rounds. Round 1, one attacker who read the whole lesson: 1 error (the row sums of Exercise 16 do satisfy a recurrence), 1 gap (no witness for every odd p), 1 unclear (what script means on general exercises), 8 nits; all 11 fixed or answered. Round 2, a second attacker on the units changed in round 1: 1 gap (the row-sum recurrence has a short proof from part (c)), 5 nits; all 6 fixed. None open."}
---

# The Klein four-group and the elementary abelian groups

This lesson is a data sheet for the smallest non-cyclic group, the Klein four-group $V_4$, and for the family it starts, the elementary abelian groups $C_p^n$. $V_4$ is written multiplicatively with identity $e$. The groups $C_p^n$ are written additively, as $\mathbb{F}_p^n$ with identity $0$, because their subgroups and automorphisms are those of a vector space and additive notation makes that visible.

## Two cases first

<!-- unit: kind=pair id=grp.zoo.pair-rectangle-and-units-mod-8 check=attacked,script -->
**Two groups of order four.**

*Case 1: the symmetries of a rectangle that is not a square.* Place the rectangle with its centre at the origin and its sides parallel to the axes, the horizontal sides longer than the vertical ones. It has four symmetries: the identity $e$; the reflection $h$ in the horizontal axis, $(x, y) \mapsto (x, -y)$; the reflection $v$ in the vertical axis, $(x, y) \mapsto (-x, y)$; and the half turn $t$, $(x, y) \mapsto (-x, -y)$. There are no others: a symmetry is fixed by where it sends the top right corner, because the long side and the short side at that corner must go to a long side and a short side at the image corner, and there are only four corners. Composing the maps gives the table (row first, then column; all these maps commute, so the order does not matter):

| $\circ$ | $e$ | $h$ | $v$ | $t$ |
|---|---|---|---|---|
| $e$ | $e$ | $h$ | $v$ | $t$ |
| $h$ | $h$ | $e$ | $t$ | $v$ |
| $v$ | $v$ | $t$ | $e$ | $h$ |
| $t$ | $t$ | $v$ | $h$ | $e$ |

For instance $h \circ v$ sends $(x, y)$ first to $(-x, y)$ and then to $(-x, -y)$, so $h \circ v = t$.

*Case 2: the units modulo $8$.* The odd residues $1, 3, 5, 7$ modulo $8$ form a group under multiplication, the units modulo $8$. Its table:

| $\times$ | $1$ | $3$ | $5$ | $7$ |
|---|---|---|---|---|
| $1$ | $1$ | $3$ | $5$ | $7$ |
| $3$ | $3$ | $1$ | $7$ | $5$ |
| $5$ | $5$ | $7$ | $1$ | $3$ |
| $7$ | $7$ | $5$ | $3$ | $1$ |

For instance $3 \times 5 = 15 = 8 + 7$ and $5 \times 7 = 35 = 32 + 3$; and $3^2 = 9$, $5^2 = 25$, $7^2 = 49$ all leave remainder $1$.

**Prompt.** In each table, what is the square of each element? What is the product of two different elements, neither of them the identity? Is either group cyclic? Rename the elements of one table so that it becomes the other.

<details>
<summary>What the two cases share</summary>

In both groups every element squares to the identity, and the product of two different non-identity elements is the third non-identity element. So neither group is cyclic: a cyclic group of order $4$ has an element of order $4$, and here every element has order $1$ or $2$. Renaming $h \mapsto 3$, $v \mapsto 5$, $t \mapsto 7$ (and $e \mapsto 1$) turns the first table into the second, so the two groups are isomorphic. Any of the six ways of matching $h, v, t$ with $3, 5, 7$ works, because the rule "the product of two different non-identity elements is the third" does not care which is which. That last remark is the theorem [[grp.zoo.v4-automorphisms]] below; the shared pattern is the group [[grp.zoo.v4]].

</details>

## Statements

<!-- unit: kind=definition id=grp.zoo.v4 check=attacked,script -->
**Definition and data sheet (the Klein four-group).** Let $\lbrace 1, a \rbrace$ and $\lbrace 1, b \rbrace$ be two cyclic groups of order $2$, each with identity $1$. Their direct product $C_2 \times C_2$ has the four elements

$$(1, 1), \quad (a, 1), \quad (1, b), \quad (a, b),$$

multiplied coordinate by coordinate. Write $e = (1, 1)$ and, abusing notation, $a = (a, 1)$ and $b = (1, b)$; then $(a, b) = (a, 1)(1, b) = ab$. The **Klein four-group** is this group,

$$V_4 = \lbrace e, a, b, ab \rbrace, \qquad a^2 = b^2 = e, \quad ab = ba,$$

or any group isomorphic to it. Its table is

| $\cdot$ | $e$ | $a$ | $b$ | $ab$ |
|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $ab$ |
| $a$ | $a$ | $e$ | $ab$ | $b$ |
| $b$ | $b$ | $ab$ | $e$ | $a$ |
| $ab$ | $ab$ | $b$ | $a$ | $e$ |

The data sheet:

1. $V_4$ has order $4$ and is abelian.
2. Every element other than $e$ has order $2$: one element of order $1$, three of order $2$, none of order $4$. So $V_4$ is not cyclic.
3. The product of two different elements of $\lbrace a, b, ab \rbrace$ is the third.
4. The centre is $Z(V_4) = V_4$; there are four conjugacy classes, each with one element.
5. Any two different elements of $\lbrace a, b, ab \rbrace$ generate $V_4$.
6. Subgroups: five, all normal ([[grp.zoo.v4-subgroup-lattice]]). Automorphisms: six, forming a group isomorphic to $S_3$ ([[grp.zoo.v4-automorphisms]]).
7. $V_4$ is the elementary abelian group $C_2^2$ ([[grp.zoo.elementary-abelian]]); with $a \mapsto (1, 0)$ and $b \mapsto (0, 1)$ it is the additive group $\mathbb{F}_2^2$. In the notation where $D_n$ has order $2n$, it is also $D_2$.

<!-- unit: kind=definition id=grp.zoo.elementary-abelian check=attacked -->
**Definition (elementary abelian group).** Let $p$ be a prime. An **elementary abelian $p$-group** is an abelian group in which every element other than the identity has order $p$. The standard one of order $p^n$ is

$$C_p^n = C_p \times \cdots \times C_p \quad (n \text{ factors}),$$

written additively as $\mathbb{F}_p^n$, the $n$-tuples of residues modulo $p$ added coordinate by coordinate; $C_p^0$ is the trivial group.

Facts quoted from [[grp.pgroups.elementary-abelian]]: an elementary abelian $p$-group $E$, written additively, is a vector space over $\mathbb{F}_p$, where the residue class of an integer $m \ge 0$ acts by $m \cdot v = v + \cdots + v$ ($m$ terms); this is well defined because $p \cdot v = 0$. If $E$ is finite it has a basis of some $n$ vectors, so $|E| = p^n$ and $E \cong \mathbb{F}_p^n = C_p^n$, by taking coordinates. The number $n$ is the **rank** of $E$.

For $p = 2$ the word "abelian" in the definition may be dropped, because a group in which every square is the identity is abelian ([[grp.foundations.exponent-two-abelian]]). For odd $p$ it may not: see [[grp.zoo.false-exponent-p-implies-abelian]].

<!-- unit: kind=theorem id=grp.zoo.v4-realisations check=attacked,script -->
**Theorem (models of $V_4$).** Each of the following groups is isomorphic to $V_4$:

1. the direct product $C_2 \times C_2$, and the additive group $\mathbb{F}_2^2$;
2. the subgroup $K = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace$ of $S_4$, made of the identity and the three double transpositions;
3. the units $\lbrace 1, 3, 5, 7 \rbrace$ modulo $8$ under multiplication;
4. the units $\lbrace 1, 5, 7, 11 \rbrace$ modulo $12$ under multiplication;
5. the group of the four symmetries of a rectangle that is not a square.

<!-- unit: kind=theorem id=grp.zoo.v4-characterisation check=attacked -->
**Theorem (characterisation of $V_4$).** A group of order $4$ with no element of order $4$ is isomorphic to $V_4$. Consequently every group of order $4$ is isomorphic to exactly one of $C_4$ and $V_4$.

<!-- unit: kind=theorem id=grp.zoo.v4-subgroup-lattice check=attacked,script -->
**Theorem (subgroups of $V_4$).** The subgroups of $V_4 = \lbrace e, a, b, ab \rbrace$ are exactly the five

$$\lbrace e \rbrace, \quad \langle a \rangle = \lbrace e, a \rbrace, \quad \langle b \rangle = \lbrace e, b \rbrace, \quad \langle ab \rangle = \lbrace e, ab \rbrace, \quad V_4 .$$

Every one is normal. Any two of the three subgroups of order $2$ meet in $\lbrace e \rbrace$ and together generate $V_4$, and $V_4$ is the union of these three proper subgroups. The quotient of $V_4$ by any subgroup of order $2$ is cyclic of order $2$. The Hasse diagram (a line joins $H$ below to $K$ above when $H < K$ with no subgroup strictly between) is

```
             V4
          /  |   \
       <a>  <b>  <ab>
          \  |   /
             {e}
```

<!-- unit: kind=theorem id=grp.zoo.v4-automorphisms check=attacked,script -->
**Theorem (automorphisms of $V_4$).** Every automorphism of $V_4$ fixes $e$ and permutes the set $X = \lbrace a, b, ab \rbrace$, and every one of the six permutations of $X$, extended by $e \mapsto e$, is an automorphism. So restriction to $X$ is an isomorphism

$$\operatorname{Aut}(V_4) \cong \operatorname{Sym}(X) \cong S_3 .$$

Equivalently, identifying $V_4$ with $\mathbb{F}_2^2$, $\operatorname{Aut}(V_4) = GL_2(\mathbb{F}_2)$, a group of order $6$.

<!-- unit: kind=theorem id=grp.zoo.elementary-abelian-subgroups-are-subspaces check=attacked -->
**Lemma (subgroups are subspaces).** Let $p$ be a prime and $E$ an elementary abelian $p$-group, viewed as a vector space over $\mathbb{F}_p$. A subset of $E$ is a subgroup if and only if it is a subspace. If $E = \mathbb{F}_p^n$, a subgroup of order $p^k$ is the same thing as a subspace of dimension $k$, and every subgroup has order $p^k$ for some $0 \le k \le n$.

<!-- unit: kind=theorem id=grp.zoo.elementary-abelian-subgroup-count check=attacked -->
**Theorem (counting the subgroups of $C_p^n$).** Let $p$ be a prime and $0 \le k \le n$. The number of subgroups of order $p^k$ in $C_p^n$ is the Gaussian binomial coefficient

$$\binom{n}{k}_p = \prod_{i=0}^{k-1} \frac{p^n - p^i}{p^k - p^i} = \frac{(p^n - 1)(p^{n-1} - 1) \cdots (p^{n-k+1} - 1)}{(p^k - 1)(p^{k-1} - 1) \cdots (p - 1)},$$

an empty product being $1$. In particular there are $(p^n - 1)/(p - 1)$ subgroups of order $p$, and $C_p \times C_p$ has exactly one subgroup of order $1$, $p + 1$ of order $p$, and one of order $p^2$.

<!-- unit: kind=theorem id=grp.zoo.elementary-abelian-automorphisms check=attacked -->
**Theorem (automorphisms of $C_p^n$).** Let $p$ be a prime and $n \ge 1$. The automorphisms of $C_p^n = \mathbb{F}_p^n$ are exactly the invertible $\mathbb{F}_p$-linear maps, so $\operatorname{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$, of order

$$(p^n - 1)(p^n - p)(p^n - p^2) \cdots (p^n - p^{n-1}) .$$

<!-- unit: kind=theorem id=grp.zoo.binary-words-hamming-weight check=attacked -->
**Theorem (binary words).** Let $n \ge 1$ and let $B_n$ be the set of words $u = u_1 u_2 \dots u_n$ with each letter $u_i \in \lbrace 0, 1 \rbrace$. Define, letter by letter,

- $u \oplus v$ (exclusive or): its $i$-th letter is $1$ when $u_i \ne v_i$ and $0$ when $u_i = v_i$;
- $u \wedge v$ (and): its $i$-th letter is $1$ when $u_i = v_i = 1$ and $0$ otherwise;
- the **weight** $\operatorname{wt}(u)$: the number of letters of $u$ equal to $1$.

Then:

1. $(B_n, \oplus)$ is a group, with identity the word $0 0 \dots 0$, in which every element is its own inverse. It is the direct product of $n$ copies of $C_2$, an elementary abelian $2$-group of order $2^n$.
2. The word $u \oplus v$ has a $1$ exactly in the positions where $u$ and $v$ differ. So $\operatorname{wt}(u \oplus v)$ is the number $d(u, v)$ of positions where $u$ and $v$ differ: if $u$ is sent and $v$ is received, it is the number of letters changed in transmission.
3. $\operatorname{wt}(u \oplus v) = \operatorname{wt}(u) + \operatorname{wt}(v) - 2 \operatorname{wt}(u \wedge v)$.
4. The parity map $\pi(u) = \operatorname{wt}(u) \bmod 2$ is a surjective homomorphism from $B_n$ onto the additive group $\mathbb{Z}/2$. Its kernel, the set of words of even weight, is a subgroup of index $2$, of order $2^{n-1}$.
5. $d(u, w) \le d(u, v) + d(v, w)$ for all words $u, v, w$.

## Proofs

<!-- unit: kind=proof id=grp.zoo.v4.proof-read-the-table of=grp.zoo.v4 check=attacked -->
**Proof of the data sheet.**

*Idea.* Every item is read off the direct product structure or the table.

$V_4$ is a direct product of two groups, so it is a group ([[grp.products.direct-product]]), of order $2 \times 2 = 4$. Multiplication is coordinate by coordinate and each factor is abelian, so $V_4$ is abelian (item 1). Squaring is coordinate by coordinate and $a^2 = 1$, $b^2 = 1$ in the factors, so every element of $V_4$ squares to $e$; the elements other than $e$ therefore have order $2$, and none has order $4$, so $V_4$ has no generator and is not cyclic (item 2). From the table, $a \cdot b = ab$, $a \cdot ab = a^2 b = b$ and $b \cdot ab = a b^2 = a$, using that $V_4$ is abelian; with commutativity this covers every product of two different elements of $\lbrace a, b, ab \rbrace$ (item 3). In an abelian group every element commutes with everything, so the centre is the whole group and the conjugacy class of $x$ is $\lbrace g x g^{-1} : g \in V_4 \rbrace = \lbrace x \rbrace$ (item 4). If $x, y$ are two different elements of $\lbrace a, b, ab \rbrace$, then $\langle x, y \rangle$ contains $e$, $x$, $y$ and, by item 3, the third; so it is $V_4$ (item 5). Item 6 is proved below. For item 7, the map $a^i b^j \mapsto (i, j)$ with $i, j \in \lbrace 0, 1 \rbrace$ is a bijection onto $\mathbb{F}_2^2$, and it carries the coordinatewise product to coordinatewise addition modulo $2$ because $a^i a^{i'} = a^{i + i' \bmod 2}$, and likewise for $b$. The dihedral group $D_2$ is generated by a rotation $r$ of order $2$ and a reflection $s$ with $s r s^{-1} = r^{-1} = r$, so it is abelian with $r^2 = s^2 = e$, and it has order $4$ by the convention that $D_n$ has order $2n$. Every element of $D_2$ is a product of $r$s and $s$s, so, because $r$ and $s$ commute and square to $e$, it is $r^i s^j$ with $i, j \in \lbrace 0, 1 \rbrace$; there are at most four such products and $|D_2| = 4$, so the four are distinct. The map $r^i s^j \mapsto a^i b^j$ is therefore a bijection $D_2 \to V_4$, and it preserves products because $(r^i s^j)(r^k s^l) = r^{i+k} s^{j+l}$ and $(a^i b^j)(a^k b^l) = a^{i+k} b^{j+l}$, the exponents read modulo $2$ in both. So $r \mapsto a$, $s \mapsto b$ extends to an isomorphism $D_2 \cong V_4$. $\blacksquare$

*Uses.* [[grp.products.direct-product]].
*Packaging.* Direct; a list of checks.

<!-- unit: kind=proof id=grp.zoo.v4-characterisation.proof-fill-the-table of=grp.zoo.v4-characterisation check=attacked -->
**Proof A of the characterisation: the table is forced.**

*Idea.* Once every non-identity element has order $2$, the cancellation laws leave exactly one possible value for each product.

Let $G$ be a group of order $4$ with no element of order $4$, and write its elements as $e, x, y, z$. By Lagrange's theorem ([[grp.cosets.lagrange]]) the order of each element divides $4$, so it is $1$, $2$ or $4$. Only $e$ has order $1$, and no element has order $4$ by hypothesis, so $x^2 = y^2 = z^2 = e$.

Now find $xy$. It is not $e$, because $xy = e$ would give $y = x^{-1} = x$. It is not $x$, because $xy = x$ would give $y = e$ on cancelling $x$ on the left. It is not $y$, because $xy = y$ would give $x = e$ on cancelling $y$ on the right. So $xy = z$. The same three exclusions give $yx = z$, $xz = zx = y$ and $yz = zy = x$. Together with the squares and the products with $e$, this fixes the whole table of $G$.

The bijection $e \mapsto e$, $x \mapsto a$, $y \mapsto b$, $z \mapsto ab$ carries this table to the table of $V_4$ in [[grp.zoo.v4]], entry by entry: both say that each element squares to the identity and that the product of two different non-identity elements is the third. A bijection that preserves every product is an isomorphism, so $G \cong V_4$.

For the consequence: a group of order $4$ either has an element $g$ of order $4$, and then $G = \langle g \rangle \cong C_4$, or it has none, and then $G \cong V_4$. The groups $C_4$ and $V_4$ are not isomorphic, because an isomorphism preserves the order of each element and $C_4$ has an element of order $4$ while $V_4$ has none ([[grp.zoo.v4]], item 2). $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.v4]].
*Packaging.* Direct; an exhaustion of the possible values of each product.

<!-- unit: kind=proof id=grp.zoo.v4-characterisation.proof-internal-direct-product of=grp.zoo.v4-characterisation check=attacked -->
**Proof B of the characterisation: split $G$ as a product of two subgroups of order $2$.**

*Idea.* A group of exponent $2$ is abelian, and two different subgroups of order $2$ of an abelian group of order $4$ are the factors of an internal direct product.

Let $G$ have order $4$ and no element of order $4$. As in Proof A, Lagrange's theorem gives $g^2 = e$ for every $g \in G$, and then $G$ is abelian by [[grp.foundations.exponent-two-abelian]]. Choose $x \ne e$ and $y \notin \lbrace e, x \rbrace$, and put $H = \langle x \rangle = \lbrace e, x \rbrace$ and $L = \langle y \rangle = \lbrace e, y \rbrace$. Both are normal, since $G$ is abelian. Their intersection is $\lbrace e \rbrace$, since $y \ne x$. By the product formula ([[grp.cosets.product-formula]]) the set $HL$ has $|H||L| / |H \cap L| = 4$ elements, so $HL = G$. By [[grp.products.internal-direct-product]], $G \cong H \times L \cong C_2 \times C_2 = V_4$. The consequence follows as at the end of Proof A. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.foundations.exponent-two-abelian]], [[grp.cosets.product-formula]], [[grp.products.internal-direct-product]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A uses nothing but cancellation and Lagrange's theorem, and it shows more than an isomorphism: the whole table of a group of order $4$ and exponent $2$ is determined. It does not generalise well; filling tables by hand stops being practical at order $8$. Proof B uses heavier results (exponent two implies abelian, the recognition of internal direct products), but its shape carries over: a finite group in which every non-identity element has order $2$ is a product of copies of $C_2$, by splitting off one subgroup of order $2$ at a time or by choosing a basis over $\mathbb{F}_2$ (Exercise 12).

<!-- unit: kind=proof id=grp.zoo.v4-realisations.proof-check-the-characterisation of=grp.zoo.v4-realisations check=attacked -->
**Proof of the models of $V_4$.**

*Idea.* Each model is a group of order $4$ in which every element squares to the identity; the characterisation then names it.

By [[grp.zoo.v4-characterisation]] it is enough to show that each set is a group of order $4$ with no element of order $4$, and the last part holds as soon as every element squares to the identity.

1. $C_2 \times C_2$ is $V_4$ by definition, and $\mathbb{F}_2^2$ is $V_4$ by item 7 of [[grp.zoo.v4]].
2. Each double transposition is a product of two disjoint transpositions, which commute, so its square is the product of the squares of the two transpositions, which is $e$. Composing right to left, $(1\,2)(3\,4) \cdot (1\,3)(2\,4)$ sends $1 \mapsto 3 \mapsto 4$, $4 \mapsto 2 \mapsto 1$, $2 \mapsto 4 \mapsto 3$ and $3 \mapsto 1 \mapsto 2$, so it is $(1\,4)(2\,3)$. The other five ordered products are found point by point in the same way:

$$\begin{aligned} (1\,3)(2\,4) \cdot (1\,2)(3\,4) &= (1\,4)(2\,3), \\ (1\,2)(3\,4) \cdot (1\,4)(2\,3) &= (1\,4)(2\,3) \cdot (1\,2)(3\,4) = (1\,3)(2\,4), \\ (1\,3)(2\,4) \cdot (1\,4)(2\,3) &= (1\,4)(2\,3) \cdot (1\,3)(2\,4) = (1\,2)(3\,4). \end{aligned}$$

For instance $(1\,2)(3\,4) \cdot (1\,4)(2\,3)$ sends $1 \mapsto 4 \mapsto 3$, $3 \mapsto 2 \mapsto 1$, $2 \mapsto 3 \mapsto 4$ and $4 \mapsto 1 \mapsto 2$. So the product of two different double transpositions, in either order, is the third. So $K$ is closed under products; it contains $e$ and each element is its own inverse, so $K$ is a subgroup of $S_4$ of order $4$, and every element squares to $e$.
3. The units modulo $n$ form a group under multiplication. Modulo $8$ they are the odd residues $1, 3, 5, 7$, and $3^2 = 9$, $5^2 = 25$, $7^2 = 49$ all leave remainder $1$ on division by $8$.
4. Modulo $12$ the units are the residues prime to $12$: $1, 5, 7, 11$. And $5^2 = 25 = 24 + 1$, $7^2 = 49 = 48 + 1$, $11^2 = 121 = 120 + 1$.
5. The four symmetries $e, h, v, t$ of the rectangle in [[grp.zoo.pair-rectangle-and-units-mod-8]] form a group under composition (a composite or inverse of symmetries is a symmetry), and each of the two reflections $h$, $v$ and the half turn $t$, applied twice, is the identity.

In each case the group has order $4$ and exponent $2$, so it is isomorphic to $V_4$. More is true: by Proof A of [[grp.zoo.v4-characterisation]] the table of a group of order $4$ and exponent $2$ is forced (the product of two different non-identity elements is the third), so any bijection from $V_4$ that sends $e$ to the identity is an isomorphism. For instance, modulo $12$ one has $5 \cdot 7 = 35 \equiv 11$, $5 \cdot 11 = 55 \equiv 7$ and $7 \cdot 11 = 77 \equiv 5$. In particular the following bijections are isomorphisms; they send $a, b, ab$ respectively to $(1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3)$; to $3, 5, 7$; to $5, 7, 11$; and to $h, v, t$. $\blacksquare$

*Uses.* [[grp.zoo.v4-characterisation]], [[grp.zoo.v4]], [[grp.permutations.cycle-decomposition]].
*Packaging.* Direct; one criterion applied to five cases.

Everything in the data sheet of [[grp.zoo.v4]] is defined from the group operation alone, so it holds in each model without being checked again: for example, the three subgroups of order $2$ of $K$ are $\lbrace e, (1\,2)(3\,4) \rbrace$ and the two like it.

<!-- unit: kind=proof id=grp.zoo.v4-subgroup-lattice.proof-sort-by-order of=grp.zoo.v4-subgroup-lattice check=attacked -->
**Proof of the subgroup lattice: sort the subgroups by their order.**

*Idea.* Lagrange's theorem allows only orders $1$, $2$ and $4$, and each order leaves no choice.

Let $H \le V_4$. By [[grp.cosets.lagrange]], $|H|$ is $1$, $2$ or $4$. If $|H| = 1$ then $H = \lbrace e \rbrace$; if $|H| = 4$ then $H = V_4$. If $|H| = 2$ then $H = \lbrace e, x \rbrace$ for some $x \ne e$, and $x \in \lbrace a, b, ab \rbrace$. Conversely each $\lbrace e, x \rbrace$ with $x \in \lbrace a, b, ab \rbrace$ is a subgroup, being closed under products because $x^2 = e$, and it is $\langle x \rangle$. So the five listed sets are exactly the subgroups.

Every subgroup of an abelian group is normal, because $g h g^{-1} = h g g^{-1} = h$. Two different subgroups of order $2$ meet in a subgroup of order dividing $2$ that is not of order $2$, so in $\lbrace e \rbrace$; the subgroup they generate contains two different non-identity elements and so is $V_4$ by item 5 of [[grp.zoo.v4]]. Each element of $V_4$ is $e$ or lies in one of $\langle a \rangle, \langle b \rangle, \langle ab \rangle$, so $V_4$ is their union. The quotient by a subgroup of order $2$ has order $4/2 = 2$ and is therefore cyclic. Finally the Hasse diagram: $\lbrace e \rbrace$ lies in every subgroup, each subgroup of order $2$ lies in $V_4$, no subgroup of order $2$ lies in another, and nothing lies strictly between subgroups whose orders are $1$ and $2$, or $2$ and $4$, because no subgroup has an order strictly between. The one comparable pair not joined by a line is $\lbrace e \rbrace < V_4$, and it is not a covering relation, since $\langle a \rangle$ lies strictly between. $\blacksquare$

*Uses.* [[grp.cosets.lagrange]], [[grp.zoo.v4]].
*Packaging.* Direct; case analysis on the order.

Exercise 3 asks for a proof of the same list that does not use Lagrange's theorem; it is a second idea (closure forces the whole group) rather than a second packaging.

<!-- unit: kind=proof id=grp.zoo.v4-automorphisms.proof-permute-the-involutions of=grp.zoo.v4-automorphisms check=attacked -->
**Proof A of $\operatorname{Aut}(V_4) \cong S_3$: permute the three involutions.**

*Idea.* The multiplication of $V_4$ can be described without naming any of $a, b, ab$, so any relabelling of them preserves it.

Write $X = \lbrace a, b, ab \rbrace$. The multiplication of $V_4$ is the following rule, by [[grp.zoo.v4]]: $e u = u e = u$ for every $u$; $u u = e$ for every $u \in X$; and for $u \ne w$ in $X$, $u w$ is the element of $X$ other than $u$ and $w$.

*Restriction is an injective homomorphism.* An automorphism $\varphi$ sends $e$ to $e$, and it is a bijection, so it permutes $X = V_4 \setminus \lbrace e \rbrace$. Write $\rho(\varphi)$ for this permutation. Then $\rho(\varphi \circ \psi) = \rho(\varphi) \circ \rho(\psi)$, since both sides are the restriction of $\varphi \circ \psi$ to $X$. If $\rho(\varphi)$ is the identity then $\varphi$ fixes $e$ and every element of $X$, so $\varphi$ is the identity map. So $\rho : \operatorname{Aut}(V_4) \to \operatorname{Sym}(X)$ is an injective homomorphism. (Counted another way: $V_4 = \langle a, b \rangle$, so $\varphi$ is pinned down by $\varphi(a)$ and $\varphi(b)$, which must be two different elements of order $2$; there are $3 \times 2 = 6$ candidates.)

*Restriction is surjective.* Let $\sigma$ be a permutation of $X$, and define $\varphi$ by $\varphi(e) = e$ and $\varphi(u) = \sigma(u)$ for $u \in X$. It is a bijection of $V_4$. Check $\varphi(uw) = \varphi(u) \varphi(w)$ in each case of the rule. If $u = e$ or $w = e$, both sides equal $\varphi$ of the other factor. If $u = w \in X$, then $\varphi(uu) = \varphi(e) = e$ and $\varphi(u)\varphi(u) = \sigma(u)^2 = e$ because $\sigma(u) \in X$. If $u \ne w$ are in $X$ and $z$ is the third element of $X$, then $uw = z$, so $\varphi(uw) = \sigma(z)$; on the other side $\sigma(u) \ne \sigma(w)$ are in $X$, so $\sigma(u)\sigma(w)$ is the element of $X$ other than $\sigma(u)$ and $\sigma(w)$, and that is $\sigma(z)$ because $\sigma$ is a bijection of $X$. So $\varphi$ is an automorphism with $\rho(\varphi) = \sigma$.

So $\rho$ is an isomorphism and $\operatorname{Aut}(V_4) \cong \operatorname{Sym}(X) \cong S_3$. $\blacksquare$

*Uses.* [[grp.zoo.v4]], [[grp.homs.automorphism-group]].
*Packaging.* Direct: an explicit isomorphism, injective and surjective checked separately.

<!-- unit: kind=proof id=grp.zoo.v4-automorphisms.proof-change-of-basis-over-f2 of=grp.zoo.v4-automorphisms check=attacked -->
**Proof B of $\operatorname{Aut}(V_4) \cong S_3$: automorphisms are changes of basis over $\mathbb{F}_2$.**

*Idea.* $V_4$ is the plane $\mathbb{F}_2^2$, its automorphisms are the invertible $2 \times 2$ matrices over $\mathbb{F}_2$, and these act faithfully on the three non-zero vectors.

Identify $V_4$ with $\mathbb{F}_2^2$ (item 7 of [[grp.zoo.v4]]). By [[grp.zoo.elementary-abelian-automorphisms]] with $p = n = 2$ (or directly: an additive map $f$ satisfies $f(0 \cdot v) = f(0) = 0 = 0 \cdot f(v)$ and $f(1 \cdot v) = 1 \cdot f(v)$, so it is linear), the automorphisms of $\mathbb{F}_2^2$ are the elements of $GL_2(\mathbb{F}_2)$. An invertible matrix has columns forming an ordered basis: the first column is any of the $3$ non-zero vectors, the second any of the $2$ non-zero vectors other than the first. So $|GL_2(\mathbb{F}_2)| = 3 \times 2 = 6$.

$GL_2(\mathbb{F}_2)$ permutes the set of the three non-zero vectors $(1,0)$, $(0,1)$, $(1,1)$, which gives a homomorphism to the symmetric group on that set. Its kernel is trivial: a linear map fixing $(1,0)$ and $(0,1)$ fixes a basis and is the identity. So $GL_2(\mathbb{F}_2)$ embeds in a group of order $6$; having order $6$ itself, it is isomorphic to it, that is to $S_3$. $\blacksquare$

*Uses.* [[grp.zoo.v4]], [[grp.zoo.elementary-abelian-automorphisms]].
*Packaging.* Direct; an injective homomorphism between groups of the same finite order.

**Comparing the two proofs.** Proof A works with the multiplication of $V_4$ itself and shows why every permutation works: the multiplication rule is symmetric in the three involutions. Proof B hides that symmetry behind linear algebra but generalises at once: $\operatorname{Aut}(C_p^n) = GL_n(\mathbb{F}_p)$ for every prime $p$ and every $n$. Proof A does not generalise to $C_2^3$, whose seven non-zero elements cannot all be permuted freely: the $7! = 5040$ permutations far exceed the $168$ automorphisms (Exercise 9).

<!-- unit: kind=proof id=grp.zoo.elementary-abelian-subgroups-are-subspaces.proof-multiples-are-sums of=grp.zoo.elementary-abelian-subgroups-are-subspaces check=attacked -->
**Proof that subgroups are subspaces.**

*Idea.* Scalar multiplication over $\mathbb{F}_p$ is repeated addition, so anything closed under addition is closed under scalars.

A subspace contains $0$ and is closed under addition and under multiplication by $-1 = p - 1$, which gives negatives; so it is a subgroup. Conversely let $H$ be a subgroup and $v \in H$. Every scalar is the class of some integer $m$ with $0 \le m \le p - 1$, and $m \cdot v = v + \cdots + v$ ($m$ terms, $0$ when $m = 0$) lies in $H$ because $H$ contains $0$ and is closed under addition. So $H$ is closed under scalars and is a subspace.

In $E = \mathbb{F}_p^n$ a subspace of dimension $k$ has a basis of $k$ vectors, and each of its elements is a unique combination of them with $p$ choices of each coefficient, so it has $p^k$ elements; and $0 \le k \le n$. So the subgroups of order $p^k$ are exactly the subspaces of dimension $k$, and no subgroup has an order that is not of this form. $\blacksquare$

*Uses.* [[grp.zoo.elementary-abelian]], [[grp.pgroups.elementary-abelian]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.zoo.elementary-abelian-subgroup-count.proof-count-lines-by-nonzero-vectors of=grp.zoo.elementary-abelian-subgroup-count check=attacked -->
**Proof A of the subgroup count, for order $p$: share out the non-zero vectors.**

*Idea.* Every non-zero vector lies in exactly one subgroup of order $p$, and each such subgroup holds $p - 1$ non-zero vectors.

Let $E = \mathbb{F}_p^n$. A subgroup of order $p$ is cyclic, since $p$ is prime, and it is generated by each of its $p - 1$ non-zero elements, because each has order $p$. Let $L, L'$ be two different subgroups of order $p$. Their intersection is a subgroup of $L$, of order $1$ or $p$ by [[grp.cosets.lagrange]], and not of order $p$ since $L \ne L'$; so $L \cap L' = \lbrace 0 \rbrace$. A non-zero vector $v$ lies in the subgroup $\langle v \rangle$, which has order $p$, and by what was just shown in no other. So the $p^n - 1$ non-zero vectors are split into disjoint pieces of $p - 1$, one piece for each subgroup of order $p$, and the number of those subgroups is

$$\frac{p^n - 1}{p - 1} = \binom{n}{1}_p .$$

For $n = 2$ this gives $p + 1$ subgroups of order $p$. The only subgroup of order $1$ is $\lbrace 0 \rbrace$, and the only subgroup of order $p^n$ is $E$; so for $n = 2$ the count $1, p + 1, 1$ is complete. $\blacksquare$

This proof covers order $p$ only; for $k \ge 2$ two different subgroups of order $p^k$ can share non-zero vectors, and the sharing-out breaks down.

*Uses.* [[grp.cosets.lagrange]].
*Packaging.* Direct; a count of a set split into equal pieces.

<!-- unit: kind=proof id=grp.zoo.elementary-abelian-subgroup-count.proof-count-ordered-bases of=grp.zoo.elementary-abelian-subgroup-count check=attacked -->
**Proof B of the subgroup count, for every order: count bases two ways.**

*Idea.* Count the pairs (subspace of dimension $k$, ordered basis of it) once by choosing the basis vectors in $E$ one at a time, and once subspace by subspace.

Let $E = \mathbb{F}_p^n$ and $0 \le k \le n$. By [[grp.zoo.elementary-abelian-subgroups-are-subspaces]], the subgroups of order $p^k$ are the subspaces of dimension $k$; let $N$ be their number. Let $T$ be the set of ordered $k$-tuples $(v_1, \dots, v_k)$ of linearly independent vectors of $E$.

*First count.* Choose $v_1, v_2, \dots$ in turn. The tuple stays linearly independent exactly when each $v_{i+1}$ lies outside the span of $v_1, \dots, v_i$, a subspace of dimension $i$ with $p^i$ elements. So there are $p^n - p^i$ choices for $v_{i+1}$, whatever the earlier choices, and

$$|T| = (p^n - 1)(p^n - p) \cdots (p^n - p^{k-1}) .$$

*Second count.* Each tuple in $T$ spans exactly one subspace of dimension $k$, of which it is an ordered basis. A subspace $U$ of dimension $k$ is isomorphic to $\mathbb{F}_p^k$, so by the first count with $n$ replaced by $k$ it has $(p^k - 1)(p^k - p) \cdots (p^k - p^{k-1})$ ordered bases, the same number for every $U$. So

$$|T| = N \cdot (p^k - 1)(p^k - p) \cdots (p^k - p^{k-1}) .$$

Setting the two counts equal and dividing gives $N = \prod_{i=0}^{k-1} (p^n - p^i)/(p^k - p^i)$. Dividing the $i$-th factor above and below by $p^i$ gives the second form, $\prod_{i=0}^{k-1} (p^{n-i} - 1)/(p^{k-i} - 1)$. $\blacksquare$

*Uses.* [[grp.zoo.elementary-abelian-subgroups-are-subspaces]], [[grp.zoo.elementary-abelian]].
*Packaging.* Direct; one set counted two ways, the first count by successive choices.

**Comparing the two proofs.** Proof A uses only Lagrange's theorem and the fact that distinct subgroups of prime order meet only in the identity; no linear algebra. It reaches order $p$ and therefore settles $C_p \times C_p$ entirely. Proof B needs bases and dimension, but it gives every $k$ at once, and with $k = n$ its first count is the order of $GL_n(\mathbb{F}_p)$. Proof A is the case $k = 1$ of Proof B: a subspace of dimension $1$ has $p - 1$ ordered bases, one for each non-zero vector in it.

<!-- unit: kind=proof id=grp.zoo.elementary-abelian-automorphisms.proof-additive-maps-are-linear of=grp.zoo.elementary-abelian-automorphisms check=attacked -->
**Proof that $\operatorname{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$.**

*Idea.* A map that respects addition respects repeated addition, which is all that scalar multiplication over $\mathbb{F}_p$ is.

Let $E = \mathbb{F}_p^n$ and let $f : E \to E$ be an automorphism of the group. Then $f(0) = 0$. For an integer $m \ge 0$, $f(m \cdot v) = m \cdot f(v)$, by induction on $m$: for $m = 0$ both sides are $0$, and $f((m+1) \cdot v) = f(m \cdot v + v) = f(m \cdot v) + f(v) = m \cdot f(v) + f(v) = (m + 1) \cdot f(v)$. Every scalar is the class of such an $m$, so $f$ is linear; it is bijective, so it is an invertible linear map. Conversely an invertible linear map is a bijection that respects addition, that is an automorphism. So $\operatorname{Aut}(E)$ is the group of invertible linear maps of $E$, under composition, and writing maps as matrices in the standard basis identifies it with $GL_n(\mathbb{F}_p)$.

For the order: a matrix is invertible exactly when its columns $c_1, \dots, c_n$ form an ordered basis of $E$, and by the first count in [[grp.zoo.elementary-abelian-subgroup-count.proof-count-ordered-bases]] with $k = n$ there are $\prod_{i=0}^{n-1} (p^n - p^i)$ of them; this agrees with [[grp.linear.order-of-gl]]. $\blacksquare$

*Uses.* [[grp.homs.automorphism-group]], [[grp.zoo.elementary-abelian]], [[grp.linear.order-of-gl]].
*Packaging.* Direct; induction on $m$ inside.

<!-- unit: kind=proof id=grp.zoo.binary-words-hamming-weight.proof-count-overlapping-ones of=grp.zoo.binary-words-hamming-weight check=attacked -->
**Proof A of the theorem on binary words: sort the positions into four kinds.**

*Idea.* Check the group axioms letter by letter; then count the $1$s of $u \oplus v$ by sorting the positions according to the letters of $u$ and $v$ there.

*1. The group axioms.* For each position $i$, the letter $(u \oplus v)_i$ is in $\lbrace 0, 1 \rbrace$, so $u \oplus v \in B_n$: the operation is closed.

Associativity. The letter $((u \oplus v) \oplus w)_i$ is $1$ exactly when an odd number of the three letters $u_i, v_i, w_i$ equal $1$. Indeed $(u \oplus v)_i = 1$ exactly when exactly one of $u_i, v_i$ is $1$, and then $((u \oplus v) \oplus w)_i = 1$ exactly when $w_i = 0$; while $(u \oplus v)_i = 0$ exactly when none or both of $u_i, v_i$ are $1$, and then $((u \oplus v) \oplus w)_i = 1$ exactly when $w_i = 1$. In both cases the number of $1$s among $u_i, v_i, w_i$ is odd exactly when the letter is $1$. The same argument applied to $(u \oplus (v \oplus w))_i$, with the roles of $u$ and $w$ exchanged, gives the same description. The description is the same for both brackets, so $(u \oplus v) \oplus w = u \oplus (v \oplus w)$.

Identity. Let $0$ be the word with every letter $0$. Then $(0 \oplus u)_i = 1$ exactly when $u_i \ne 0$, that is when $u_i = 1$; so $0 \oplus u = u$, and likewise $u \oplus 0 = u$.

Inverses. $(u \oplus u)_i = 0$ for every $i$, since $u_i = u_i$; so $u \oplus u = 0$ and $u$ is its own inverse.

Commutativity. The condition $u_i \ne v_i$ is symmetric in $u$ and $v$, so $u \oplus v = v \oplus u$.

So $(B_n, \oplus)$ is an abelian group in which every element other than $0$ has order $2$, an elementary abelian $2$-group, with $2^n$ elements since each of the $n$ letters has two values. The operation is letter by letter, and on one letter it is the group $\lbrace 0, 1 \rbrace$ with $1 \oplus 1 = 0$, which is $C_2$; so $B_n$ is the direct product of $n$ copies of $C_2$.

*2. Differences.* By the definition of $\oplus$, $(u \oplus v)_i = 1$ exactly when $u_i \ne v_i$. So the $1$s of $u \oplus v$ mark the positions where $u$ and $v$ differ, and $\operatorname{wt}(u \oplus v) = d(u, v)$.

*3. The weight formula.* Sort the $n$ positions into four kinds: $u_i = v_i = 1$; $u_i = 1, v_i = 0$; $u_i = 0, v_i = 1$; $u_i = v_i = 0$. Let $c = \operatorname{wt}(u \wedge v)$, the number of positions of the first kind. The $1$s of $u$ are at positions of the first two kinds, so there are $\operatorname{wt}(u) - c$ of the second kind; likewise $\operatorname{wt}(v) - c$ of the third. The word $u \oplus v$ has its $1$s exactly at the positions of the second and third kinds, so

$$\operatorname{wt}(u \oplus v) = (\operatorname{wt}(u) - c) + (\operatorname{wt}(v) - c) = \operatorname{wt}(u) + \operatorname{wt}(v) - 2 \operatorname{wt}(u \wedge v) .$$

*4. Parity.* Reducing the formula modulo $2$ removes the term $2c$, so $\pi(u \oplus v) = \pi(u) + \pi(v)$ in $\mathbb{Z}/2$: $\pi$ is a homomorphism. It is surjective because $n \ge 1$ and the word $1 0 \dots 0$ has weight $1$. Its kernel is the set of words of even weight, a subgroup. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]) the quotient of $B_n$ by the kernel is isomorphic to $\mathbb{Z}/2$, so the kernel has index $2$ and order $2^n / 2 = 2^{n-1}$.

*5. The triangle inequality.* By the group laws, $(u \oplus v) \oplus (v \oplus w) = u \oplus (v \oplus v) \oplus w = u \oplus w$. Applying part 3 to the words $u \oplus v$ and $v \oplus w$, and using that a weight is never negative,

$$d(u, w) = \operatorname{wt}(u \oplus w) \le \operatorname{wt}(u \oplus v) + \operatorname{wt}(v \oplus w) = d(u, v) + d(v, w) . \qquad \blacksquare$$

*Uses.* [[grp.products.direct-product]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct; parts 4 and 5 are corollaries of part 3.

<!-- unit: kind=proof id=grp.zoo.binary-words-hamming-weight.proof-sum-of-coordinates-is-linear of=grp.zoo.binary-words-hamming-weight check=attacked -->
**Proof B of part 4: parity is the sum of the coordinates.**

*Idea.* Over $\mathbb{F}_2$ the parity of the weight is the sum of the letters, and summing coordinates is a linear map.

By part 1 of Proof A, identify $B_n$ with $\mathbb{F}_2^n$, the letter $u_i$ becoming the $i$-th coordinate; $\oplus$ becomes coordinatewise addition modulo $2$, because $0 + 0 = 0$, $0 + 1 = 1 + 0 = 1$ and $1 + 1 = 0$ modulo $2$ agree with the definition of $\oplus$. The weight of $u$ is the number of coordinates equal to $1$, so $\operatorname{wt}(u) \bmod 2 = u_1 + \cdots + u_n$ computed in $\mathbb{F}_2$. The map $u \mapsto u_1 + \cdots + u_n$ is linear, so additive: $\pi(u \oplus v) = \sum_i (u_i + v_i) = \pi(u) + \pi(v)$. Surjectivity and the index follow as in Proof A. $\blacksquare$

*Uses.* [[grp.zoo.elementary-abelian]], [[grp.homs.first-isomorphism]].
*Packaging.* Direct.

**Comparing the two proofs of part 4.** Proof A derives parity from the exact weight formula, so it also gives parts 3 and 5, which are about the integer weight and are not visible modulo $2$. Proof B is shorter and generalises to every prime: on $\mathbb{F}_p^n$ the sum of the coordinates is a surjective homomorphism onto $\mathbb{F}_p$ whose kernel has index $p$. It says nothing about the integer weight.

## Examples and false neighbours

<!-- unit: kind=example id=grp.zoo.eg-binary-words-errors check=attacked,script -->
**Example (counting transmission errors).** The word $u = 1011001$ is sent and $v = 1101011$ is received. Letter by letter, $u \oplus v = 0110010$: the letters differ at positions $2$, $3$ and $6$, so three letters were changed. Check with the weight formula of [[grp.zoo.binary-words-hamming-weight]]: $\operatorname{wt}(u) = 4$, $\operatorname{wt}(v) = 5$, $u \wedge v = 1001001$ has weight $3$, and $4 + 5 - 2 \times 3 = 3$.

*A parity check.* Suppose the sender only ever sends words of even weight, for instance by adding one letter at the end chosen to make the weight even. If $u$ is sent and $v$ received, the error word $u \oplus v$ satisfies $v = u \oplus (u \oplus v)$, so, because parity is a homomorphism, $\pi(v) = \pi(u) + \pi(u \oplus v) = \pi(u \oplus v)$. The received word has odd weight exactly when an odd number of letters were changed. In the example above $v$ has weight $5$, odd, and indeed $3$ letters were changed; but $u$ had weight $4$, so this $u$ was a legal word and the receiver detects the error. Two changed letters would go unnoticed.

<!-- unit: kind=example id=grp.zoo.eg-subsets-under-symmetric-difference check=attacked,script -->
**Example (subsets under symmetric difference).** The subsets of a set $S = \lbrace 1, \dots, n \rbrace$ form a group under symmetric difference, $A \mathbin{\triangle} B = (A \cup B) \setminus (A \cap B)$, with identity the empty set and each subset its own inverse. It is isomorphic to $B_n$: send $A$ to the word with a $1$ in position $i$ exactly when $i \in A$. An element $i$ lies in $A \mathbin{\triangle} B$ exactly when it lies in one of $A, B$ but not both, which is the definition of $\oplus$ in position $i$. The weight becomes the number of elements, and the theorem says $|A \mathbin{\triangle} B| = |A| + |B| - 2|A \cap B|$. For $n = 2$ the four subsets $\varnothing, \lbrace 1 \rbrace, \lbrace 2 \rbrace, \lbrace 1, 2 \rbrace$ form a copy of $V_4$.

<!-- unit: kind=example id=grp.zoo.eg-subgroups-of-c2-cubed check=attacked,script -->
**Example (the subgroups of $C_2^3$).** In $E = \mathbb{F}_2^3$ the theorem [[grp.zoo.elementary-abelian-subgroup-count]] gives $\binom{3}{1}_2 = 7/1 = 7$ subgroups of order $2$, one for each non-zero vector, and $\binom{3}{2}_2 = (7 \times 6)/(3 \times 2) = 7$ subgroups of order $4$, each a copy of $V_4$ of the form $\lbrace 0, x, y, x + y \rbrace$. With $\lbrace 0 \rbrace$ and $E$ that makes $16$ subgroups. Each subgroup of order $4$ contains three of order $2$, and each subgroup of order $2$ lies in three of order $4$: if the seven non-zero vectors are drawn as points and each subgroup of order $4$ as a line through its three non-zero vectors, the picture has seven points and seven lines, three points on each line and three lines through each point (the Fano plane).

<!-- unit: kind=example id=grp.zoo.eg-v4-normal-in-s4 check=attacked,script -->
**Example ($V_4$ as a normal subgroup of $S_4$).** The copy $K = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ of [[grp.zoo.v4-realisations]] is normal in $S_4$: two permutations are conjugate in $S_4$ exactly when they have the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), so a conjugate of a double transposition is a double transposition, and $K$ contains all three of them. All elements of $K$ are even, so $K$ is also a normal subgroup of $A_4$ ([[grp.zoo.a4]]). Inside $K$ every subgroup is normal, because $K$ is abelian; but a subgroup of order $2$ of $K$, such as $\lbrace e, (1\,2)(3\,4) \rbrace$, is not normal in $S_4$, since conjugating by $(2\,3)$ sends $(1\,2)(3\,4)$ to $(1\,3)(2\,4)$. So $\lbrace e, (1\,2)(3\,4) \rbrace \trianglelefteq K \trianglelefteq S_4$ while $\lbrace e, (1\,2)(3\,4) \rbrace$ is not normal in $S_4$: normality is not transitive.

<!-- unit: kind=false-statement id=grp.zoo.false-abelian-group-has-abelian-automorphism-group check=attacked,script -->
**False: "the automorphism group of an abelian group is abelian."**

*Why it is tempting.* For cyclic groups it is true: $\operatorname{Aut}(C_n)$ is the group of units modulo $n$, which is abelian ([[grp.homs.aut-of-cyclic]]). And one may think that if the elements commute, maps built from them should commute too.

*Witness.* $V_4$ is abelian and $\operatorname{Aut}(V_4) \cong S_3$ is not ([[grp.zoo.v4-automorphisms]]). Concretely, let $\alpha$ swap $a$ and $b$ and fix $ab$, and let $\beta$ swap $b$ and $ab$ and fix $a$. Then $(\alpha \circ \beta)(a) = \alpha(a) = b$ while $(\beta \circ \alpha)(a) = \beta(b) = ab$. So $\alpha \circ \beta \ne \beta \circ \alpha$.

*Where the argument fails.* Commutativity of $G$ is about products $gh$ of elements; commutativity of $\operatorname{Aut}(G)$ is about composites of maps $G \to G$, which is a different operation. For cyclic $G$ an automorphism is a power map $g \mapsto g^k$, and power maps commute; that is the special feature of cyclic groups, not of abelian ones. The step "abelian, so automorphisms commute" has no warrant.

<!-- unit: kind=false-statement id=grp.zoo.false-no-group-is-a-union-of-proper-subgroups check=attacked,script -->
**False: "a group is never the union of finitely many proper subgroups."**

*Why it is tempting.* It is true for two subgroups: if $G = H \cup L$ with $H, L$ subgroups, then $H = G$ or $L = G$ (Exercise 7). One expects the argument to extend.

*Witness.* $V_4 = \langle a \rangle \cup \langle b \rangle \cup \langle ab \rangle$, a union of three subgroups of order $2$ ([[grp.zoo.v4-subgroup-lattice]]).

*Where the argument fails.* For two subgroups, pick $h \in H \setminus L$ and $l \in L \setminus H$; then $hl$ lies in neither $H$ nor $L$, because $hl \in H$ would give $l \in H$ and $hl \in L$ would give $h \in L$. With three subgroups the product $hl$ may lie in the third: in $V_4$, with $h = a$ and $l = b$, the product $ab$ lies in $\langle ab \rangle$.

<!-- unit: kind=false-statement id=grp.zoo.false-all-proper-subgroups-cyclic-means-cyclic check=attacked,script -->
**False: "if every proper subgroup of a group is cyclic, the group is cyclic."**

*Why it is tempting.* A group is built from its subgroups, and every element $g$ lies in the cyclic subgroup $\langle g \rangle$; it seems the group should inherit cyclicity.

*Witness.* Every proper subgroup of $V_4$ has order $1$ or $2$, so is cyclic; $V_4$ is not cyclic.

*Where the argument fails.* $G$ is cyclic exactly when some $\langle g \rangle$ is all of $G$, that is when $G$ is not the union of its proper cyclic subgroups. Knowing that each $\langle g \rangle$ is cyclic says nothing about whether one of them is everything; in $V_4$ the three subgroups $\langle g \rangle$ with $g \ne e$ are proper and cover the group. (By the same remark, a group that is not the union of its proper subgroups is cyclic.)

<!-- unit: kind=false-statement id=grp.zoo.false-subgroups-of-abelian-groups-are-characteristic check=attacked,script -->
**False: "every subgroup of an abelian group is characteristic."**

*Why it is tempting.* Every subgroup of an abelian group is normal, that is, sent to itself by every inner automorphism. In a finite cyclic group every subgroup is even characteristic, because there is only one subgroup of each order.

*Witness.* In $V_4$ the automorphism $\alpha$ swapping $a$ and $b$ and fixing $ab$ ([[grp.zoo.v4-automorphisms]]) sends $\langle a \rangle$ to $\langle b \rangle$. So $\langle a \rangle$ is normal but not characteristic ([[grp.homs.characteristic-subgroup]]). The same holds for $\langle b \rangle$ (moved by $\alpha$) and for $\langle ab \rangle$ (moved by the automorphism swapping $a$ and $ab$ and fixing $b$); the only characteristic subgroups of $V_4$ are $\lbrace e \rbrace$ and $V_4$.

*Where the argument fails.* In an abelian group the inner automorphisms are all the identity, so normality asks nothing; being characteristic asks for invariance under all automorphisms, and an abelian group can have many. The finite cyclic case works only because a subgroup there is determined by its order and automorphisms preserve order; $V_4$ has three subgroups of order $2$.

<!-- unit: kind=false-statement id=grp.zoo.false-hamming-weight-is-a-homomorphism check=attacked,script -->
**False: "the weight is additive: $\operatorname{wt}(u \oplus v) = \operatorname{wt}(u) + \operatorname{wt}(v)$."**

*Why it is tempting.* Weight counts $1$s, and $u \oplus v$ is built from the $1$s of $u$ and of $v$.

*Witness.* Words of length $1$: $1 \oplus 1 = 0$, of weight $0$, while $\operatorname{wt}(1) + \operatorname{wt}(1) = 2$. In fact no homomorphism from $B_n$ to the integers under addition is non-zero: $u \oplus u = 0$ would force $2 f(u) = 0$, so $f(u) = 0$.

*Where the argument fails.* Positions where both $u$ and $v$ have a $1$ contribute $2$ to $\operatorname{wt}(u) + \operatorname{wt}(v)$ and $0$ to $\operatorname{wt}(u \oplus v)$; the correct statement is part 3 of [[grp.zoo.binary-words-hamming-weight]], with the correction $-2\operatorname{wt}(u \wedge v)$. The weight is additive exactly when $u$ and $v$ have no $1$ in a common position, and its parity is always additive.

<!-- unit: kind=false-statement id=grp.zoo.false-exponent-p-implies-abelian check=attacked,script -->
**False: "a group in which every non-identity element has order $p$ is abelian" (the word "abelian" dropped from the definition of an elementary abelian group).**

*Why it is tempting.* For $p = 2$ it is true ([[grp.foundations.exponent-two-abelian]]).

*Witness.* Let $p = 3$ and let $G$ be the group of $3 \times 3$ upper triangular matrices over $\mathbb{F}_3$ with $1$s on the diagonal ([[grp.zoo.heisenberg-p]]); it has $3^3 = 27$ elements. Each element is $I + N$ with $N$ strictly upper triangular, so $N^3 = 0$, and by the binomial theorem (valid since $I$ and $N$ commute) $(I + N)^3 = I + 3N + 3N^2 + N^3 = I$ over $\mathbb{F}_3$. So every non-identity element has order $3$. But with $x = I + E_{12}$ and $y = I + E_{23}$, where $E_{ij}$ has a single $1$ in row $i$, column $j$, one gets $xy = I + E_{12} + E_{23} + E_{13}$ and $yx = I + E_{12} + E_{23}$, so $xy \ne yx$.

The same group works for every odd prime $p$, with $\mathbb{F}_p$ in place of $\mathbb{F}_3$; it has $p^3$ elements. Since $N^3 = 0$, the binomial theorem gives $(I + N)^p = I + pN + \binom{p}{2} N^2$, and for odd $p$ both $p$ and $\binom{p}{2} = p \cdot \frac{p - 1}{2}$ are multiples of $p$, so $(I + N)^p = I$. A non-identity element therefore has order dividing $p$ and not $1$, that is order $p$. The products $xy$ and $yx$ are computed as above, with entries in $\mathbb{F}_p$, and still differ in the entry $(1, 3)$. (For $p = 2$ the argument stops: $\binom{2}{2} = 1$, and indeed $(I + E_{12} + E_{23})^2 = I + E_{13} \ne I$.)

*Where the argument fails.* The proof for $p = 2$ writes $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$, using that every element is its own inverse. For odd $p$ an element of order $p$ is not its own inverse, and there is no replacement for that step.

## Exercises

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Each of the following groups has order $4$. Say which are isomorphic to $V_4$ and which to $C_4$.

(a) The units modulo $5$. (b) The units modulo $10$. (c) The units modulo $12$. (d) The complex numbers $1, -1, i, -i$ under multiplication. (e) The four rotations of a square. (f) The four symmetries of a rhombus that is not a square: the identity, the reflections in its two diagonals and the half turn.

<details>
<summary>Solution</summary>

**Answer.** $V_4$: (c), (f). $C_4$: (a), (b), (d), (e).

By [[grp.zoo.v4-characterisation]], a group of order $4$ is $C_4$ if it has an element of order $4$ and $V_4$ if it has none; so it is enough to look for an element of order $4$, or to check that every element squares to the identity.

(a) The units modulo $5$ are $1, 2, 3, 4$, and $2^2 = 4 \ne 1$, so $2$ has order $4$: $C_4$.
(b) The units modulo $10$ are $1, 3, 7, 9$, and $3^2 = 9 \ne 1$, so $3$ has order $4$: $C_4$.
(c) The units modulo $12$ are $1, 5, 7, 11$, and $25$, $49$, $121$ each leave remainder $1$ on division by $12$: $V_4$.
(d) $i^2 = -1 \ne 1$, so $i$ has order $4$: $C_4$.
(e) The quarter turn has order $4$: $C_4$.
(f) Each reflection, done twice, is the identity, and so is the half turn: $V_4$.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** The number of elements of each order separates the groups of order $8$ in [[grp.classification.order-8]]; it separates $Q_8$ from $D_4$ in [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $p$ be a prime. What are the possible orders of subgroups of $\mathbb{Z}/p \times \mathbb{Z}/p$, and how many subgroups are there of each order? List the subgroups of order $3$ when $p = 3$.

<details>
<summary>Solution</summary>

**Answer.** Orders $1$, $p$ and $p^2$, with $1$, $p + 1$ and $1$ subgroups respectively. For $p = 3$ the subgroups of order $3$ are the four generated by $(1, 0)$, $(1, 1)$, $(1, 2)$ and $(0, 1)$.

By [[grp.cosets.lagrange]] the order of a subgroup divides $p^2$, so it is $1$, $p$ or $p^2$. There is one subgroup of order $1$, namely $\lbrace (0,0) \rbrace$, and one of order $p^2$, the whole group.

A subgroup of order $p$ is cyclic, because $p$ is prime, and each of its $p - 1$ non-zero elements generates it. Two different subgroups of order $p$ meet in a subgroup whose order divides $p$ and is not $p$, so they share only $(0, 0)$. Every non-zero element $x$ lies in the subgroup $\langle x \rangle$; every non-zero element has order $p$ because $p x = (0, 0)$ and $x \ne (0,0)$. So the $p^2 - 1$ non-zero elements are shared out among the subgroups of order $p$, $p - 1$ to each, and there are $(p^2 - 1)/(p - 1) = p + 1$ of them.

They can be listed: a non-zero $(x, y)$ with $x \ne 0$ generates the same subgroup as $x^{-1}(x, y) = (1, x^{-1} y)$, giving the $p$ subgroups $\langle (1, m) \rangle$ for $m = 0, \dots, p-1$; with $x = 0$ one gets $\langle (0, 1) \rangle$. That is $p + 1$, as counted. For $p = 2$ these are the three subgroups of order $2$ of $V_4$.

**Techniques.** [[tech.partition-and-compare-sizes]].

**Where else.** The same sharing-out of non-zero vectors is Proof A of [[grp.zoo.elementary-abelian-subgroup-count]]; it counts the points of a projective line in [[tech.act-on-lines]]; sharing out elements of order $p$ among subgroups of order $p$ is how [[grp.sylow.counting]] is used to count elements.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.03 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 3.** Let $V = \lbrace e, a, b, ab \rbrace$ be the Klein four-group. Prove that the diagram below is the Hasse diagram of its subgroup lattice: the five sets shown are subgroups, there are no others, and a line joins $H$ (below) to $L$ (above) exactly when $H < L$ and no subgroup lies strictly between them. Do it without using that the order of a subgroup divides the order of the group.

```
             V
          /  |   \
       <a>  <b>  <ab>
          \  |   /
             {e}
```

<details>
<summary>Solution</summary>

*The five sets are subgroups.* $\lbrace e \rbrace$ and $V$ are. For $x \in \lbrace a, b, ab \rbrace$ the set $\lbrace e, x \rbrace$ contains $e$, is closed under products because $x^2 = e$, and contains inverses because $x^{-1} = x$; it is $\langle x \rangle$.

*There are no others.* Let $H$ be a subgroup. If $H$ contains two different elements $x, y$ of $\lbrace a, b, ab \rbrace$, it contains $xy$, which is the third element of that set by [[grp.zoo.v4]], item 3; then $H$ contains all four elements and $H = V$. Otherwise $H$ contains at most one element other than $e$, so $H = \lbrace e \rbrace$ or $H = \lbrace e, x \rbrace$ for some $x$. So $H$ is one of the five.

*The lines.* The inclusions among the five are: $\lbrace e \rbrace$ in all of them, and each $\langle x \rangle$ in $V$; no $\langle x \rangle$ contains a different $\langle y \rangle$, since both have two elements. Now the covering relations. Between $\lbrace e \rbrace$ and $\langle x \rangle$ nothing lies strictly, because a set strictly between would have more than one and fewer than two elements. Between $\langle x \rangle$ and $V$ nothing lies strictly, because a subgroup strictly containing $\langle x \rangle$ contains a second element of $\lbrace a, b, ab \rbrace$ and so, by the argument above, is $V$. And $\lbrace e \rbrace < V$ is not a covering relation, because $\langle a \rangle$ lies strictly between. So the lines are exactly the six drawn. $\blacksquare$

**Techniques.** None from the registry. The solution uses closure under products: a subgroup containing two involutions contains their product.

**Where else.** The same closure argument shows that a subgroup of $S_3$ containing two different transpositions is all of $S_3$ ([[grp.zoo.s3]]); the subgroup lattices of $D_4$ and $Q_8$ are drawn in [[grp.zoo.d4]] and [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each.

(a) Every group of order $4$ is abelian.
(b) $C_2 \times C_2 \times C_2$ has a subgroup isomorphic to $C_4$.
(c) $C_2 \times C_4$ is an elementary abelian group.
(d) Every quotient of $V_4$ by a subgroup is elementary abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True.

(a) By [[grp.zoo.v4-characterisation]] a group of order $4$ is isomorphic to $C_4$, which is cyclic and so abelian, or to $V_4$, which is abelian.

(b) Every element of $C_2^3$ satisfies $x + x = 0$, so no element has order $4$, and a subgroup isomorphic to $C_4$ would contain one.

(c) In $C_2 \times C_4$, written additively, the element $(0, 1)$ has order $4$, not $2$.

(d) By [[grp.zoo.v4-subgroup-lattice]] the quotients are by $\lbrace e \rbrace$ (giving $V_4$), by a subgroup of order $2$ (giving $C_2$) and by $V_4$ (giving the trivial group); each is abelian with every non-identity element of order $2$. More generally a quotient $E/N$ of an elementary abelian $p$-group is abelian and $p(x + N) = px + N = N$.

**Techniques.** None from the registry. Each part is settled from the classification of groups of order $4$ or by reading off element orders.

**Where else.** That quotients and subgroups of elementary abelian groups are elementary abelian is used in [[grp.pgroups.burnside-basis]] and [[grp.solvable.minimal-normal-elementary-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find a non-abelian group that is the union of three of its proper subgroups. Then find a group of order $8$ that is not the union of any three of its proper subgroups.

<details>
<summary>Solution</summary>

**Answer.** $D_4$, the symmetries of a square, with $r$ the quarter turn and $s$ a reflection:

$$D_4 = \lbrace e, r, r^2, r^3 \rbrace \cup \lbrace e, r^2, s, r^2 s \rbrace \cup \lbrace e, r^2, rs, r^3 s \rbrace .$$

$Q_8 = \langle i \rangle \cup \langle j \rangle \cup \langle k \rangle$ works too. $C_8$ is not such a union.

*The union for $D_4$.* The first set is the cyclic group of rotations. The second is closed under products: $r^2$ is central in $D_4$, $s^2 = e$, $(r^2)^2 = e$, $(r^2 s)^2 = r^2 s r^2 s = r^4 s^2 = e$, and $s \cdot r^2 s = r^2$; so it is a subgroup of order $4$, and likewise the third (with $rs$ in place of $s$, using $(rs)^2 = e$). The three sets together contain the four rotations and the four reflections $s, rs, r^2 s, r^3 s$, so their union is $D_4$, and each is proper.

*Why $C_8$ is not.* A generator $g$ of $C_8$ lies in no proper subgroup, since a subgroup containing $g$ contains $\langle g \rangle = C_8$. So the union of any proper subgroups misses $g$.

The pattern: $D_4$ and $Q_8$ each have a normal subgroup of order $2$ with quotient $V_4$ (generated by $r^2$, respectively $-1$), and the three subgroups above are the preimages of the three subgroups of order $2$ of that quotient.

**Techniques.** None from the registry. The union is found by pulling back the cover of $V_4$ by its three subgroups of order $2$ along the quotient map.

**Where else.** The data sheets of these groups are [[grp.zoo.d4]] and [[grp.zoo.q8]]; that no group is a union of two proper subgroups is Exercise 7; a cyclic group is never a union of proper subgroups, which is [[grp.zoo.false-all-proper-subgroups-cyclic-means-cyclic]] read the other way.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** Find the wrong step in the following argument, and give the correct number.

*Claim.* $C_2^3$ has exactly three subgroups of order $4$.

*Argument.* Write $C_2^3$ as $\mathbb{F}_2^3$ with standard basis vectors $e_1, e_2, e_3$.
(1) A subgroup of $\mathbb{F}_2^3$ is a subspace, and one of order $4$ is a subspace of dimension $2$.
(2) A subspace of dimension $2$ has a basis of two vectors.
(3) These two vectors can be taken from $e_1, e_2, e_3$, because every subspace has a basis made of standard basis vectors.
(4) Two of $e_1, e_2, e_3$ can be chosen in $3$ ways, and different choices span different subspaces.
(5) So there are exactly $3$ subgroups of order $4$.

<details>
<summary>Solution</summary>

**Answer.** Step (3) is wrong. There are $7$ subgroups of order $4$.

Step (3) is false: the subspace $\lbrace 0, e_1 + e_2, e_2 + e_3, e_1 + e_3 \rbrace$ has dimension $2$ (it is closed under addition, since the sum of any two of its non-zero vectors is the third) and contains none of $e_1, e_2, e_3$. Only the three subspaces spanned by two standard vectors have such a basis. Steps (1), (2) and (4) are true: (1) is [[grp.zoo.elementary-abelian-subgroups-are-subspaces]].

The correct count is $\binom{3}{2}_2 = (2^3 - 1)(2^3 - 2)/((2^2 - 1)(2^2 - 2)) = 42/6 = 7$, by [[grp.zoo.elementary-abelian-subgroup-count]]; see [[grp.zoo.eg-subgroups-of-c2-cubed]].

**Techniques.** None from the registry. The flaw is found by exhibiting one subspace with no basis of standard vectors.

**Where else.** The correct count is Proof B of [[grp.zoo.elementary-abelian-subgroup-count]]. The same mistake, keeping only the subspaces spanned by standard basis vectors, would give $n$ subgroups of index $2$ in $C_2^n$ instead of $2^n - 1$ (Exercise 15).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** The lines below, put in the right order, prove: *if a group $G$ is the union of two subgroups $H$ and $L$, then $H = G$ or $L = G$.* Two lines do not belong. Give the order of the lines that do. Where the proof treats two cases, take first the case named first in the line before.

(a) The product $hl$ lies in $G = H \cup L$, so $hl \in H$ or $hl \in L$.
(b) Suppose, for a contradiction, that $H \ne G$ and $L \ne G$.
(c) If $hl \in L$, then $h = (hl) l^{-1} \in L$, because $L$ is closed under products and inverses; this contradicts the choice of $h$.
(d) Since $hl$ lies in neither $H$ nor $L$, it lies in $H \cap L$.
(e) If $H \subseteq L$ then $G = H \cup L = L$, a contradiction; so there is some $h \in H$ with $h \notin L$.
(f) Both cases are impossible, so the supposition was false: $H = G$ or $L = G$.
(g) If $hl \in H$, then $l = h^{-1} (hl) \in H$, because $H$ is closed under products and inverses; this contradicts the choice of $l$.
(h) In the same way, $L \not\subseteq H$, so there is some $l \in L$ with $l \notin H$.
(i) Since $G$ is abelian, $hl = lh$.

<details>
<summary>Solution</summary>

**Answer.** (b), (e), (h), (a), (g), (c), (f). Lines (d) and (i) do not belong.

(b) sets up the contradiction. (e) and (h) produce $h$ and $l$, in that order because (h) says "in the same way". (a) splits into two cases, $hl \in H$ first; (g) treats that case and (c) the other. (f) concludes.

Line (d) is false reasoning: an element of $G = H \cup L$ cannot lie in neither, and if it lay in neither it would not lie in $H \cap L$ either. Line (i) assumes $G$ abelian, which is not a hypothesis and is not needed.

**Techniques.** None from the registry. The proof takes one element from each subgroup outside the other and shows their product has nowhere to go.

**Where else.** The statement fails for three subgroups: [[grp.zoo.false-no-group-is-a-union-of-proper-subgroups]]. Taking an element outside a subgroup and multiplying is also the move of [[grp.cosets.index-two-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** Supply the missing step (3).

*Claim.* Let $p$ be a prime and $E = \mathbb{F}_p^n$. Every automorphism of the group $(E, +)$ is a linear map over $\mathbb{F}_p$.

(1) Let $f$ be an automorphism of $E$. Scalar multiplication by the class of an integer $m \ge 0$ is $m \cdot v = v + \cdots + v$ ($m$ terms), and $0 \cdot v = 0$.
(2) $f(0) = 0$, because a homomorphism sends the identity to the identity.
(3) ...
(4) Every element of $\mathbb{F}_p$ is the class of an integer $m$ with $0 \le m \le p - 1$, so by (3), $f(\lambda v) = \lambda f(v)$ for all $\lambda \in \mathbb{F}_p$ and $v \in E$.
(5) $f$ respects addition by hypothesis, so with (4) it is linear.

<details>
<summary>Solution</summary>

**Answer.** (3) For every integer $m \ge 0$ and every $v \in E$, $f(m \cdot v) = m \cdot f(v)$. Proof by induction on $m$: for $m = 0$ both sides are $0$, by (1) and (2); if it holds for $m$, then $f((m + 1) \cdot v) = f(m \cdot v + v) = f(m \cdot v) + f(v) = m \cdot f(v) + f(v) = (m + 1) \cdot f(v)$, using that $f$ respects addition.

**Techniques.** None from the registry. The step is an induction on the number of terms in a repeated sum.

**Where else.** The same induction shows that a homomorphism $f$ satisfies $f(g^m) = f(g)^m$, which underlies [[grp.homs.aut-of-cyclic]]; the result is [[grp.zoo.elementary-abelian-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** Find the number of automorphisms of (a) $C_3 \times C_3$, (b) $C_2^3$, (c) $C_5 \times C_5$.

<details>
<summary>Solution</summary>

**Answer.** (a) $48$. (b) $168$. (c) $480$.

By [[grp.zoo.elementary-abelian-automorphisms]] the automorphisms of $\mathbb{F}_p^n$ are the invertible matrices, and an invertible matrix is a choice of columns $c_1, \dots, c_n$ with each $c_{i+1}$ outside the span of the earlier ones, a set of $p^i$ vectors.

(a) $p = 3$, $n = 2$: $(9 - 1)(9 - 3) = 8 \times 6 = 48$.
(b) $p = 2$, $n = 3$: $(8 - 1)(8 - 2)(8 - 4) = 7 \times 6 \times 4 = 168$.
(c) $p = 5$, $n = 2$: $(25 - 1)(25 - 5) = 24 \times 20 = 480$.

In (b) an automorphism permutes the $7$ non-zero vectors, but only $168$ of the $7! = 5040$ permutations arise: a permutation must send each triple $\lbrace x, y, x + y \rbrace$ to another such triple.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** [[grp.linear.order-of-gl]]; the Sylow subgroups of $GL_n(\mathbb{F}_p)$ in [[grp.sylow.sylow-of-gl]]; the group of order $168$ reappears as [[grp.zoo.psl2-f7]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** How many subgroups isomorphic to $V_4$ does each of these groups have: (a) $C_2 \times C_4$; (b) $C_2^3$; (c) $C_4 \times C_4$?

<details>
<summary>Solution</summary>

**Answer.** (a) $1$. (b) $7$. (c) $1$.

A subgroup isomorphic to $V_4$ consists of four elements $x$ with $x + x = 0$, and in an abelian group the elements with $x + x = 0$ form a subgroup (if $2x = 0$ and $2y = 0$ then $2(x + y) = 0$). So if a group has exactly four such elements, they form its only subgroup isomorphic to $V_4$.

(a) In $C_2 \times C_4$, $2(x, y) = (0, 2y)$, which is $0$ exactly when $y \in \lbrace 0, 2 \rbrace$. That gives four elements: $(0,0), (1,0), (0,2), (1,2)$. They form a subgroup of exponent $2$ and order $4$, so one copy of $V_4$.
(b) Every subgroup of order $4$ of $C_2^3$ is elementary abelian of rank $2$, a copy of $V_4$, and there are $\binom{3}{2}_2 = 7$ of them ([[grp.zoo.eg-subgroups-of-c2-cubed]]).
(c) In $C_4 \times C_4$, $2(x, y) = 0$ exactly when $x, y \in \lbrace 0, 2 \rbrace$: four elements, so one copy.

**Techniques.** None from the registry. The count uses that the elements of order dividing $2$ in an abelian group form a subgroup.

**Where else.** That subgroup of elements of order dividing $p$ is how the number of factors of a finite abelian $p$-group is read off in [[grp.abelian.finite-structure]]; [[grp.pgroups.unique-subgroup-of-order-p]] uses the case where it has order $p$.

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.11 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 11.** (a) True or false: for every $n \ge 1$, the binary words of length $n$ whose weight is a multiple of $4$ form a subgroup of $(B_n, \oplus)$. (b) For which $n$ do they?

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) Exactly for $n \le 4$.

*Witness for $n = 5$.* $u = 11110$ and $v = 11101$ have weight $4$, and $u \oplus v = 00011$ has weight $2$. By the weight formula of [[grp.zoo.binary-words-hamming-weight]], $\operatorname{wt}(u \oplus v) = 4 + 4 - 2 \times 3 = 2$, since $u \wedge v = 11100$ has weight $3$. For any $n \ge 5$, pad both words with $n - 5$ zeros at the end.

*For $n \le 4$.* If $n \le 3$ the only word with weight a multiple of $4$ is $0 \dots 0$, which forms the trivial subgroup. If $n = 4$ the words are $0000$ and $1111$, and $1111 \oplus 1111 = 0000$, so they form a subgroup of order $2$.

**Techniques.** None from the registry. The witness is built so that two words of weight $4$ overlap in three positions, using the weight formula.

**Where else.** Words of even weight do form a subgroup, part 4 of [[grp.zoo.binary-words-hamming-weight]]; the overlap correction $-2\operatorname{wt}(u \wedge v)$ is [[grp.zoo.false-hamming-weight-is-a-homomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group in which every element other than the identity has order $2$. Prove that $G \cong C_2^n$ for some $n \ge 0$; in particular $|G|$ is a power of $2$.

<details>
<summary>Solution</summary>

Every element satisfies $g^2 = e$, so $G$ is abelian by [[grp.foundations.exponent-two-abelian]]. Write it additively. Define scalar multiplication by $\mathbb{F}_2$ by $0 \cdot g = 0$ and $1 \cdot g = g$. The vector space axioms hold: $(\lambda \mu) g = \lambda (\mu g)$ and $\lambda (g + h) = \lambda g + \lambda h$ are checked by trying $\lambda, \mu \in \lbrace 0, 1 \rbrace$; and $(\lambda + \mu) g = \lambda g + \mu g$ holds for $\lambda = \mu = 1$ because $1 + 1 = 0$ in $\mathbb{F}_2$ and $g + g = 0$ in $G$, and for the other choices directly. So $G$ is a vector space over $\mathbb{F}_2$, finite and therefore of finite dimension $n$. Choose a basis $g_1, \dots, g_n$. The map $\mathbb{F}_2^n \to G$, $(\lambda_1, \dots, \lambda_n) \mapsto \lambda_1 g_1 + \cdots + \lambda_n g_n$, is a bijection because the $g_i$ form a basis, and it respects addition. So $G \cong \mathbb{F}_2^n = C_2^n$ and $|G| = 2^n$. $\blacksquare$

**Techniques.** [[tech.do-linear-algebra-over-fp]].

**Where else.** The same argument for any prime $p$ is [[grp.pgroups.elementary-abelian]]; it is used in [[grp.solvable.minimal-normal-elementary-abelian]] and [[grp.pgroups.burnside-basis]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.13 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 13.** Find a subgroup of $S_4$ that is isomorphic to $V_4$ and is not normal in $S_4$. How many subgroups of $S_4$ are isomorphic to $V_4$ altogether?

<details>
<summary>Solution</summary>

**Answer.** $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$. There are $4$ in all: the normal subgroup $K$ of the three double transpositions and the identity, and three not normal, one for each way of splitting $1, 2, 3, 4$ into two pairs.

*The example.* The transpositions $(1\,2)$ and $(3\,4)$ are disjoint, so they commute, each has order $2$, and their product $(1\,2)(3\,4)$ has order $2$. So the set is a group of order $4$ in which every element squares to $e$, a copy of $V_4$ by [[grp.zoo.v4-characterisation]]. Conjugating by $(2\,3)$ relabels $2$ as $3$ and $3$ as $2$, sending $(1\,2)$ to $(1\,3)$, which is not in the set; so the subgroup is not normal.

*The count.* A copy of $V_4$ consists of $e$ and three commuting elements of order $2$. The elements of order $2$ in $S_4$ are the six transpositions and the three double transpositions. If the copy contains no transposition, it is $K$. If it contains a transposition $(i\,j)$, let $k, l$ be the other two points; its other two elements commute with $(i\,j)$ and have order $2$. A permutation commuting with $(i\,j)$ maps the set $\lbrace i, j \rbrace$ to itself, so it also maps $\lbrace k, l \rbrace$ to itself, and the elements of order $2$ of that kind are $(i\,j)$, $(k\,l)$ and $(i\,j)(k\,l)$. So the copy is $\lbrace e, (i\,j), (k\,l), (i\,j)(k\,l) \rbrace$, determined by the splitting of the four points into the pairs $\lbrace i, j \rbrace$ and $\lbrace k, l \rbrace$. There are three splittings. Together with $K$: four copies.

**Techniques.** None from the registry. The count sorts the copies by whether they contain a transposition, and uses that conjugation by a permutation relabels the points in cycles.

**Where else.** Conjugation as relabelling is [[grp.permutations.conjugacy-is-cycle-type]]. Each of the three Sylow $2$-subgroups of $S_4$, a copy of $D_4$, contains exactly two copies of $V_4$: $K$ and one of the three non-normal copies ([[grp.zoo.s4]], [[grp.sylow.sylow-of-sn]]).

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $K = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace \le S_4$. Prove that $K$ is the only normal subgroup of $S_4$ of order $4$, and that $S_4 / K \cong S_3$.

<details>
<summary>Solution</summary>

*Only one normal subgroup of order $4$.* The conjugacy classes of $S_4$ are the cycle types ([[grp.permutations.conjugacy-is-cycle-type]]): the identity ($1$ element), transpositions ($6$), double transpositions ($3$), $3$-cycles ($8$) and $4$-cycles ($6$). A normal subgroup is a union of classes and contains the identity. A union of classes of total size $4$ containing the class of size $1$ needs the other classes to add to $3$, and the only class of size at most $3$ is the class of double transpositions. So a normal subgroup of order $4$ is $K$. And $K$ is a subgroup ([[grp.zoo.v4-realisations]]), normal because it is a union of classes.

*The quotient.* Let $P_1, P_2, P_3$ be the three ways of splitting $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs: $P_1 = 12 \mid 34$, $P_2 = 13 \mid 24$, $P_3 = 14 \mid 23$. A permutation $\sigma$ sends a splitting to a splitting (apply $\sigma$ to each point), and this is an action of $S_4$ on $\lbrace P_1, P_2, P_3 \rbrace$, so it gives a homomorphism $\theta : S_4 \to S_3$.

$\theta$ is surjective. The transposition $(1\,2)$ fixes $P_1$ and sends $P_2 = 13 \mid 24$ to $23 \mid 14 = P_3$, so $\theta((1\,2))$ is a transposition. The $3$-cycle $(1\,2\,3)$ sends $P_1 = 12 \mid 34$ to $23 \mid 14 = P_3$, $P_3 = 14 \mid 23$ to $24 \mid 31 = P_2$, and $P_2$ to $21 \mid 34 = P_1$, so $\theta((1\,2\,3))$ is a $3$-cycle. The image is a subgroup of $S_3$ whose order is divisible by $2$ and by $3$, so it is $S_3$.

The kernel has order $24/6 = 4$ by [[grp.homs.first-isomorphism]], and it is normal. By the first part it is $K$. (Directly: $(1\,2)(3\,4)$ sends $13 \mid 24$ to $24 \mid 13$, the same splitting, and fixes $P_1$ and $P_3$ likewise.) So $S_4 / K \cong S_3$. $\blacksquare$

**Techniques.** [[tech.build-normal-subgroups-from-classes]], [[tech.identify-a-quotient-by-a-surjection]].

**Where else.** The same class-size count finds the normal subgroups of $A_4$ in [[grp.zoo.a4]]; the action on three objects is the start of [[grp.zoo.s4]]; the surjection $S_4 \to S_3$ reappears in [[grp.permutations.normal-subgroups-of-sn]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $p$ be a prime and $n \ge 1$. Prove that $C_p^n$ has exactly $(p^n - 1)/(p - 1)$ subgroups of index $p$, as many as it has subgroups of order $p$.

<details>
<summary>Solution</summary>

Write $E = \mathbb{F}_p^n$.

*Subgroups of index $p$ are kernels.* Let $H$ have index $p$. Then $E/H$ has order $p$, so it is cyclic of order $p$ and there is an isomorphism $\iota : E/H \to \mathbb{F}_p$. The composite $\varphi$ of the quotient map with $\iota$ is a surjective homomorphism $E \to \mathbb{F}_p$ with kernel $H$. Conversely the kernel of a surjective homomorphism $E \to \mathbb{F}_p$ has index $p$, by [[grp.homs.first-isomorphism]].

*Counting the homomorphisms.* A homomorphism $E \to \mathbb{F}_p$ is linear, by the argument of [[grp.zoo.elementary-abelian-automorphisms]] (only additivity was used there). A linear map is fixed by its values on the $n$ standard basis vectors, and every choice of values gives one, so there are $p^n$ homomorphisms. A non-zero one has a non-zero image, a subgroup of $\mathbb{F}_p$ of order dividing $p$ and greater than $1$, so it is surjective. There are $p^n - 1$ of them.

*How many give the same kernel.* If $\varphi$ is surjective and $\lambda \in \mathbb{F}_p$ is non-zero, $\lambda \varphi$ is surjective with the same kernel. Conversely let $\varphi, \psi$ be surjective with the same kernel $H$. Pick $v_0$ with $\varphi(v_0) = 1$ and put $\lambda = \psi(v_0) \ne 0$ (non-zero because $v_0 \notin H$). For any $v$, the vector $v - \varphi(v) v_0$ lies in $H$, since $\varphi$ of it is $\varphi(v) - \varphi(v) \cdot 1 = 0$ (both maps are linear); so $\psi$ of it is $0$ too, and $\psi(v) = \varphi(v) \psi(v_0) = \lambda \varphi(v)$. The $p - 1$ maps $\lambda \varphi$ are different from one another, since $(\lambda \varphi)(v_0) = \lambda$. So each subgroup of index $p$ is the kernel of exactly $p - 1$ surjective homomorphisms.

Sharing out the $p^n - 1$ surjective homomorphisms by their kernels, $p - 1$ to each, gives $(p^n - 1)/(p - 1)$ subgroups of index $p$. By [[grp.zoo.elementary-abelian-subgroup-count]] this is also the number of subgroups of order $p$. $\blacksquare$

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.partition-and-compare-sizes]].

**Where else.** The equality of the two counts is the case $k = 1$ of the symmetry in Exercise 16; maximal subgroups of a $p$-group are counted this way in [[grp.pgroups.maximal-subgroups]] and [[grp.pgroups.burnside-basis]].

</details>

<!-- unit: kind=exercise id=x.grp.zoo.klein-four-and-elementary-abelian.16 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 16.** Let $s_n$ be the total number of subgroups of $C_2^n$.

(a) Compute the number of subgroups of each order in $C_2^n$ for $n = 0, 1, 2, 3, 4, 5$, and $s_n$.
(b) Look for patterns in the table and state them as conjectures, for a general prime $p$ in place of $2$.
(c) Prove or refute your conjectures.

<details>
<summary>Solution</summary>

(a) By [[grp.zoo.elementary-abelian-subgroup-count]] the number of subgroups of order $2^k$ is $\binom{n}{k}_2$. The table, row $n$ listing $k = 0, 1, \dots, n$:

| $n$ | subgroups of order $2^0, 2^1, \dots, 2^n$ | $s_n$ |
|---|---|---|
| $0$ | $1$ | $1$ |
| $1$ | $1, 1$ | $2$ |
| $2$ | $1, 3, 1$ | $5$ |
| $3$ | $1, 7, 7, 1$ | $16$ |
| $4$ | $1, 15, 35, 15, 1$ | $67$ |
| $5$ | $1, 31, 155, 155, 31, 1$ | $374$ |

For instance $\binom{4}{2}_2 = (15 \times 14)/(3 \times 2) = 35$ and $\binom{5}{2}_2 = (31 \times 30)/(3 \times 2) = 155$.

(b) Two patterns stand out. *Symmetry*: each row reads the same backwards, $\binom{n}{k}_p = \binom{n}{n-k}_p$. *A Pascal rule*: each entry is built from two in the row above, as in $35 = 7 + 4 \times 7$ and $155 = 35 + 8 \times 15$; the guess is $\binom{n}{k}_p = \binom{n-1}{k}_p + p^{n-k} \binom{n-1}{k-1}_p$ for $1 \le k \le n - 1$.

(c) *Symmetry, proved.* Write $[m]! = (p - 1)(p^2 - 1) \cdots (p^m - 1)$, with $[0]! = 1$. The second form of the count is

$$\binom{n}{k}_p = \frac{(p^n - 1) \cdots (p^{n-k+1} - 1)}{(p^k - 1) \cdots (p - 1)} = \frac{[n]!}{[k]!\,[n-k]!},$$

since the numerator is $[n]!$ with the factors of $[n-k]!$ removed. The last expression is unchanged when $k$ is replaced by $n - k$.

*The Pascal rule, proved.* Let $W$ be the subspace of $\mathbb{F}_p^n$ of vectors with last coordinate $0$, of dimension $n - 1$. A $k$-dimensional subspace $U$ either lies in $W$, and there are $\binom{n-1}{k}_p$ of those, or does not. If $U \not\subseteq W$, then $U + W$ is the whole space, so $U \cap W$ has dimension $k - 1$ (by $\dim(U + W) + \dim(U \cap W) = \dim U + \dim W$). Fix a $(k-1)$-dimensional $D \subseteq W$. Every vector $x \notin W$ lies in exactly one $k$-dimensional $U$ with $U \cap W = D$, namely $D + \langle x \rangle$: this has dimension $k$ because $x \notin D$, it is not contained in $W$, so its intersection with $W$ has dimension $k - 1$ and contains $D$, hence equals $D$; and any such $U$ containing $x$ contains $D + \langle x \rangle$, which has the same dimension, so equals it. So the $p^n - p^{n-1}$ vectors outside $W$ are shared out among these subspaces, and each $U$ receives $p^k - p^{k-1}$ of them (its vectors outside $U \cap W = D$). So each $D$ gives $(p^n - p^{n-1})/(p^k - p^{k-1}) = p^{n-k}$ subspaces, and summing over the $\binom{n-1}{k-1}_p$ choices of $D$ gives the rule.

*What else one might find.* The row sums $s_n$ ($1, 2, 5, 16, 67, 374$) satisfy a three-term recurrence, $s_{n+1} = 2 s_n + (2^n - 1) s_{n-1}$: $5 = 2 \times 2 + 1 \times 1$, $16 = 2 \times 5 + 3 \times 2$, $67 = 2 \times 16 + 7 \times 5$ and $374 = 2 \times 67 + 15 \times 16$. For a general prime the conjecture is $s_{n+1} = 2 s_n + (p^n - 1) s_{n-1}$ for $n \ge 1$, where $s_n$ now counts the subgroups of $C_p^n$. It follows from what is proved above, together with one more identity read off the factorial form: for $k \ge 1$,

$$\binom{n}{k}_p (p^k - 1) = \frac{[n]!}{[k-1]!\,[n-k]!} = (p^n - 1) \binom{n-1}{k-1}_p \qquad \text{(absorption)},$$

since $[k]! = [k-1]!\,(p^k - 1)$ and $[n]! = (p^n - 1)\,[n-1]!$. Now let $n \ge 1$ and put $\binom{n}{-1}_p = \binom{n}{n+1}_p = 0$.

1. The Pascal rule $\binom{n+1}{k}_p = \binom{n}{k}_p + p^{n+1-k} \binom{n}{k-1}_p$ holds for $1 \le k \le n$ by the proof above, and also for $k = 0$ and $k = n + 1$, where both sides are $1$.
2. Summing over $0 \le k \le n + 1$ and writing $j = k - 1$ gives $s_{n+1} = s_n + \sum_{j=0}^{n} p^{n-j} \binom{n}{j}_p$. Replacing $j$ by $n - j$ and using the symmetry, the sum is $\sum_{j=0}^{n} p^j \binom{n}{j}_p$.
3. That sum is $s_n + \sum_{j=1}^{n} (p^j - 1) \binom{n}{j}_p$ (the term $j = 0$ of the second sum would be $0$), and by absorption this is $s_n + (p^n - 1) \sum_{j=1}^{n} \binom{n-1}{j-1}_p = s_n + (p^n - 1) s_{n-1}$.
4. So $s_{n+1} = 2 s_n + (p^n - 1) s_{n-1}$. $\blacksquare$

Replace $p$ by a variable $q$: the expression for $\binom{n}{k}_p$ becomes a polynomial in $q$, and at $q = 1$ it is the ordinary binomial coefficient $\binom{n}{k}$, so the symmetry becomes that of Pascal's triangle; the symmetry also follows from the bijection $U \mapsto U^\perp$ for the dot product, which sends dimension $k$ to dimension $n - k$ even though $U$ and $U^\perp$ may meet.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.partition-and-compare-sizes]].

**Where else.** Counting subgroups of $p$-groups in [[grp.pgroups.counting-subgroups]]; the action on subspaces in [[tech.act-on-lines]]; Exercise 15 is the case $k = 1$ of the symmetry.

</details>

## Techniques in this lesson

**[[tech.pin-down-a-map-by-generator-images]]: a homomorphism is fixed by where it sends generators.** Used in Proof A of [[grp.zoo.v4-automorphisms]], to bound $|\operatorname{Aut}(V_4)|$ by $3 \times 2 = 6$ from the images of $a$ and $b$. Where else: [[grp.homs.aut-of-cyclic]], [[grp.zoo.d4]], [[grp.zoo.q8]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed in a symmetric group by a faithful action and compare orders.** Used in Proof B of [[grp.zoo.v4-automorphisms]], where $GL_2(\mathbb{F}_2)$ acts faithfully on three non-zero vectors and has order $6$. Where else: [[grp.zoo.s4]], [[grp.zoo.a4]], [[grp.sylow.simple-of-order-60]].

**[[tech.do-linear-algebra-over-fp]]: treat an elementary abelian $p$-group as a vector space.** Used in Proof B of [[grp.zoo.v4-automorphisms]], in the proofs on subgroups and automorphisms of $C_p^n$, in Proof B of part 4 of [[grp.zoo.binary-words-hamming-weight]], and in Exercises 12 and 15. Where else: [[grp.pgroups.burnside-basis]], [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.abelian.rank-well-defined]].

**[[tech.partition-and-compare-sizes]]: split a set into pieces of equal size.** Used in Proof A of [[grp.zoo.elementary-abelian-subgroup-count]] and Exercise 2 (non-zero vectors shared out among subgroups of order $p$), in Exercise 15 (surjections shared out by kernel) and in Exercise 16 (the vectors outside a hyperplane shared out among subspaces). Where else: [[grp.cosets.lagrange]], [[grp.actions.orbit-stabiliser]].

**[[tech.count-by-successive-choices]]: build an object step by step and multiply the options.** Used in the first count of Proof B of [[grp.zoo.elementary-abelian-subgroup-count]], in [[grp.zoo.elementary-abelian-automorphisms]], in Proof B of [[grp.zoo.v4-automorphisms]] and in Exercise 9. Where else: [[grp.linear.order-of-gl]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.sylow.sylow-of-gl]].

**[[tech.count-two-ways]]: count one set twice.** Used in Proof B of [[grp.zoo.elementary-abelian-subgroup-count]] (pairs of a subspace and an ordered basis). Where else: [[grp.actions.orbit-counting]], [[grp.cosets.product-formula]], [[grp.pgroups.counting-subgroups]].

**[[tech.transport-structure-along-an-isomorphism]]: carry facts across an isomorphism.** Used after the proof of [[grp.zoo.v4-realisations]]: the data sheet of $V_4$ holds in each model without being checked again. Where else: [[grp.actions.stabilisers-conjugate]], [[grp.homs.characteristic-subgroup]], [[grp.sylow.conjugacy]].

**[[tech.distinguish-by-an-invariant]]: tell groups apart by something isomorphisms preserve.** Used at the end of Proof A of [[grp.zoo.v4-characterisation]] ($C_4$ has an element of order $4$, $V_4$ none) and in Exercise 1. Where else: [[grp.classification.order-8]], [[grp.classification.order-up-to-15]], [[grp.abelian.finite-structure]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes.** Used in Exercise 14 to show that $K$ is the only normal subgroup of order $4$ in $S_4$. Where else: [[grp.zoo.a4]], [[grp.permutations.a5-simple]], [[grp.permutations.normal-subgroups-of-sn]].

**[[tech.identify-a-quotient-by-a-surjection]]: name a quotient by a surjective homomorphism with the right kernel.** Used in Exercise 14 for $S_4/K \cong S_3$, and in part 4 of [[grp.zoo.binary-words-hamming-weight]], where the even-weight words are the kernel of parity. Where else: [[grp.homs.first-isomorphism]], [[grp.zoo.s4]].

**[[tech.tabulate-and-guess]]: compute small cases, tabulate, conjecture.** Used in Exercise 16. Where else: [[grp.foundations.totient-sum]], [[grp.classification.order-up-to-15]].

Exercises 3, 4, 5, 6, 7, 8, 10, 11 and 13 use no registered technique; each says what it uses instead.

## Connections

- **What this lesson uses.** The direct product ([[grp.products.direct-product]]) to build $V_4$ and $C_p^n$; Lagrange's theorem ([[grp.cosets.lagrange]]) for the characterisation and the subgroup list; the vector space structure on an elementary abelian group ([[grp.pgroups.elementary-abelian]]) for everything about $C_p^n$; and the definition of $\operatorname{Aut}(G)$ ([[grp.homs.automorphism-group]]).
- **What uses it.** The classification of groups of small order begins with the characterisation: every group of order $4$ is $C_4$ or $V_4$ ([[grp.classification.order-up-to-7]]). The copy $K$ of $V_4$ in $S_4$ is normal with quotient $S_3$, and it is the start of the data sheets of [[grp.zoo.a4]] and [[grp.zoo.s4]]. Elementary abelian groups are where linear algebra enters group theory: Frattini quotients of $p$-groups ([[grp.pgroups.burnside-basis]]) and minimal normal subgroups of solvable groups ([[grp.solvable.minimal-normal-elementary-abelian]]).
- **What it generalises or specialises.** $V_4 = C_2^2$ is the smallest elementary abelian group that is not cyclic, and $\operatorname{Aut}(V_4) = GL_2(\mathbb{F}_2) \cong S_3$ is the smallest case of $\operatorname{Aut}(C_p^n) = GL_n(\mathbb{F}_p)$ ([[grp.zoo.elementary-abelian-automorphisms]]). The count of ordered bases behind the subgroup count is the same count as for the order of $GL_n(\mathbb{F}_p)$ ([[grp.linear.order-of-gl]]).
- **What it contrasts with.** $\operatorname{Aut}(C_n)$ is abelian ([[grp.homs.aut-of-cyclic]]) while $\operatorname{Aut}(V_4)$ is not; in a cyclic group every subgroup is characteristic, in $V_4$ only $\lbrace e \rbrace$ and $V_4$ are. $V_4$ is the smallest witness for several false statements: a group that is a union of three proper subgroups, a non-cyclic group all of whose proper subgroups are cyclic, a subgroup chain $H \trianglelefteq K \trianglelefteq G$ with $H$ not normal in $G$ ([[grp.zoo.eg-v4-normal-in-s4]]). The collection of such witnesses is [[grp.zoo.counterexamples]].
- **Outside group theory.** Binary words under $\oplus$ are the setting of error-detecting and error-correcting codes: the weight of $u \oplus v$ is the Hamming distance, and a linear code is a subgroup of $B_n$. No connection was looked for beyond that.

## Check record

### Round 1 (4 December 2026)

**Attack.** One attacker read the whole lesson, so every unit is marked `attacked`. The attacker recomputed the Gaussian binomials for $p = 2$ and $n \le 5$, the row sums, brute-force subgroup counts of $\mathbb{F}_2^3$, $\mathbb{F}_2^4$, $\mathbb{F}_3^2$ and $\mathbb{F}_3^3$, the automorphism counts $48$, $168$ and $480$, Exercise 11 for $n \le 10$, the four copies of $V_4$ in $S_4$ and the Sylow $2$-subgroups that hold them, and the exponent of the Heisenberg group over $\mathbb{F}_p$ for $p = 3, 5, 7$. By hand the attacker checked the tables of the pair and the renaming, the products of double transpositions, the witnesses of the false statements, the transmission-error example, the action in Exercise 14, the Pascal rule and its proof, and the answer to Exercise 7. No mathematical statement was found false. Eleven objections were raised; all are resolved.

1. **x.grp.zoo.klein-four-and-elementary-abelian.16**, `error`. Part (c) said the row sums $s_n$ satisfy "no equally simple rule"; they satisfy $s_{n+1} = 2 s_n + (p^n - 1) s_{n-1}$. *Fixed:* the remark now states this recurrence as a further conjecture, shows it on the table for $p = 2$, says it is a known theorem whose proof is not given here, and tells the reader who finds it that the pattern is true. The script asserts it for $p = 2, 3, 5$ and $n \le 7$.
2. **x.…02, x.…03, x.…11, x.…15, x.…16**, `unclear`. Some exercises with general content carried `script` though the script tests only instances. *Fixed and answered.* The rule used in this lesson is now stated below under **Script**: `script` covers concrete claims (numbers, lists, witnesses, finite tables); a claim about every $p$ or every $n$, and any proof, is never covered by it, only tested at the instances named. Exercise 15 has no concrete claim of its own (it is a proof of a general count), so like the general theorems it is no longer marked `script`. Exercises 2, 3, 11 and 16 keep the mark for their concrete answers (the list for $p = 3$; the five subgroups and six lines of $V_4$; the witness for $n = 5$ and the cases $n \le 4$; the table for $n \le 5$); their general parts are tested only at the instances listed below, and the constraint "without Lagrange" in Exercise 3 is not something a script can check.
3. **grp.zoo.elementary-abelian**, **grp.zoo.false-exponent-p-implies-abelian**, `gap`. The definition says "for odd $p$" the word abelian may not be dropped, but the witness covered only $p = 3$. *Fixed:* the false statement now shows that the unitriangular group over $\mathbb{F}_p$ works for every odd prime, since $(I + N)^p = I + pN + \binom{p}{2} N^2 = I$, and notes why the argument stops at $p = 2$. The script asserts exponent $p$ and $xy \ne yx$ for $p = 3, 5, 7$ and the failure at $p = 2$.
4. **grp.zoo.v4.proof-read-the-table**, `nit`. The isomorphism $D_2 \cong V_4$ was asserted without saying why the four elements $r^i s^j$ are distinct or why products are preserved. *Fixed:* both are now argued. The script asserts that the map $r^i s^j \mapsto a^i b^j$ is a bijection preserving products.
5. **grp.zoo.v4-realisations.proof-check-the-characterisation**, item 2, `nit`. Only one of the six products of different double transpositions was computed. *Fixed:* all six are now listed, with a second one worked point by point. The script asserts all six.
6. **grp.zoo.v4-realisations.proof-check-the-characterisation**, item 5, `nit`. "the three reflections or half turns" miscounted. *Fixed:* "the two reflections $h$, $v$ and the half turn $t$".
7. **grp.zoo.v4-subgroup-lattice.proof-sort-by-order**, `nit`. The proof did not say that $\lbrace e \rbrace < V_4$ is not a covering relation. *Fixed:* one sentence added. The script asserts it.
8. **grp.zoo.false-subgroups-of-abelian-groups-are-characteristic**, `nit`. "Only one subgroup of each order" holds for finite cyclic groups only. *Fixed:* both sentences now say "finite cyclic".
9. **Connections section**, `nit`. "only the trivial subgroups" included $V_4$ among the trivial ones. *Fixed:* "only $\lbrace e \rbrace$ and $V_4$ are".
10. **grp.zoo.binary-words-hamming-weight.proof-count-overlapping-ones**, `nit`. "exactly when one of $u_i, v_i$ is $1$" could be read as "at least one". *Fixed:* "exactly when exactly one".
11. **x.grp.zoo.klein-four-and-elementary-abelian.16**, Pascal-rule proof, `nit`. A sentence about when two vectors give the same $U$ was unused and unproved. *Fixed:* replaced by the statement the count does use, with its proof: each vector outside $W$ lies in exactly one $k$-dimensional $U$ with $U \cap W = D$, namely $D + \langle x \rangle$. The script asserts this for $(p, n) = (2, 3), (2, 4), (3, 3)$.

**Script.** `checks/klein_elementary.py` asserts, with permutations composed right to left as in the lesson: the two tables of the pair and the renaming between them; the data sheet of $V_4$ (order, element orders, centre, classes, generation by two involutions, the map to $\mathbb{F}_2^2$, the isomorphism $D_2 \cong V_4$); the five models of $V_4$, each of order $4$ and exponent $2$, with all six products of different double transpositions and the listed isomorphisms preserving products; the five subgroups of $V_4$, their normality, intersections, union, quotients and covering relations; that the six permutations of $\lbrace a, b, ab \rbrace$ are exactly the automorphisms of $V_4$ and form a non-abelian group, and that $|GL_2(\mathbb{F}_2)| = 6$; the examples on transmission errors, symmetric differences, the subgroups of $C_2^3$ and $V_4$ in $S_4$; every witness of the false statements (including the unitriangular groups over $\mathbb{F}_p$ for $p = 3, 5, 7$); and the concrete answers to Exercises 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14 and 16.

What `script` covers here: concrete claims only. A claim about every prime $p$ or every $n$, and every proof, is never covered by the mark; the script only tests it at instances. Those instances are: Exercise 2 for $p = 2, 3, 5, 7$; Exercise 11 for $n \le 8$; Exercise 15 for $p^n \le 27$; Exercise 16's symmetry and Pascal rule for $p = 2, 3, 5$ and $n \le 7$, its partition step for $(p, n) = (2, 3), (2, 4), (3, 3)$, and the row-sum recurrence with each step of its proof (the absorption identity, the Pascal rule with its two end values, the two rewritings of the sum) for $p = 2, 3, 5, 7$ and $n \le 8$; the general formulas of [[grp.zoo.elementary-abelian-subgroup-count]], [[grp.zoo.elementary-abelian-automorphisms]] and [[grp.zoo.binary-words-hamming-weight]] on small cases. For that reason the general theorems and Exercise 15, which have no concrete claim of their own, are not marked `script`.

### Round 2 (4 December 2026)

**Attack.** A second attacker read the units changed in round 1 and recomputed the six products of double transpositions, the isomorphisms to the units modulo $8$ and $12$, the Gaussian binomials for $p = 2$ and $n \le 5$ with their row sums, the Pascal rule, symmetry, absorption identity and row-sum recurrence for $p = 2, 3, 5, 7, 11$ and $n \le 10$, the unitriangular groups over $\mathbb{F}_p$, the weight formula and even-weight count for $n \le 6$, and the subgroups of index $p$ in $\mathbb{F}_p^n$ by brute force. Every number was right and the round-1 objections were found resolved. Six objections were raised; all are fixed.

1. **x.grp.zoo.klein-four-and-elementary-abelian.16**, `gap`. The row-sum recurrence was left unproved with the words "its proof needs more than the Pascal rule", though it follows quickly from part (c), and the range $n \ge 1$ was missing. *Fixed:* the recurrence is now stated for $n \ge 1$ and proved from the Pascal rule (extended to $k = 0$ and $k = n + 1$), the symmetry and the absorption identity $\binom{n}{k}_p (p^k - 1) = (p^n - 1) \binom{n-1}{k-1}_p$, which is read off the factorial form. The script asserts each step for $p = 2, 3, 5, 7$ and $n \le 8$.
2. **x.grp.zoo.klein-four-and-elementary-abelian.16**, `nit`. "As $p$ tends to $1$" made no sense for a prime. *Fixed:* $p$ is replaced by a variable $q$, and the remark is about the value at $q = 1$.
3. **grp.zoo.false-subgroups-of-abelian-groups-are-characteristic**, `nit`. No blank line between "*Why it is tempting.*" and "*Witness.*". *Fixed.*
4. **grp.zoo.false-subgroups-of-abelian-groups-are-characteristic**, `nit`. The automorphism $\alpha$ fixes $ab$, so it does not move $\langle ab \rangle$. *Fixed:* $\langle b \rangle$ is moved by $\alpha$, and $\langle ab \rangle$ by the automorphism swapping $a$ and $ab$ and fixing $b$. The script asserts both.
5. **grp.zoo.v4-realisations.proof-check-the-characterisation**, `nit`. The explicit isomorphisms were named without saying why they preserve products; for the units modulo $12$ no product of two different non-identity elements was computed. *Fixed:* the proof now says that by Proof A of [[grp.zoo.v4-characterisation]] the table is forced, so any bijection from $V_4$ sending $e$ to the identity is an isomorphism, and gives the three products modulo $12$. The script asserts them.
6. **x.grp.zoo.klein-four-and-elementary-abelian.15**, `nit`. The count "exactly $p - 1$" needed the maps $\lambda \varphi$ to be different. *Fixed:* they differ at $v_0$, since $(\lambda \varphi)(v_0) = \lambda$. The script asserts this at the instances of Exercise 15.

**Found sound in round 2.** grp.zoo.v4.proof-read-the-table; grp.zoo.v4-realisations.proof-check-the-characterisation (apart from objection 5); grp.zoo.v4-subgroup-lattice.proof-sort-by-order; grp.zoo.false-subgroups-of-abelian-groups-are-characteristic (apart from objections 3 and 4); grp.zoo.false-exponent-p-implies-abelian; grp.zoo.binary-words-hamming-weight.proof-count-overlapping-ones; x.grp.zoo.klein-four-and-elementary-abelian.16 (table, symmetry and Pascal-rule proof; apart from objections 1 and 2); x.grp.zoo.klein-four-and-elementary-abelian.15 (apart from objection 6); grp.zoo.elementary-abelian. The attacker also found the Connections sentence on characteristic subgroups of $V_4$ correct.
