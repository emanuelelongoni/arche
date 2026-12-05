---
id: lesson.grp.pgroups.elementary-abelian
title: Elementary abelian groups are vector spaces
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.zoo.elementary-abelian
    reason: Every statement is about an elementary abelian p-group, an abelian group in which every element other than the identity has order p, and about the standard one, C_p^n, written additively as F_p^n.
  - id: grp.foundations.laws-of-exponents
    reason: The proof that an elementary abelian group is a vector space reads the vector space axioms off the laws for integer multiples, (k + l)x = kx + lx and (kl)x = k(lx).
  - id: grp.foundations.subgroup
    reason: The proof that subgroups are subspaces checks the conditions of the subgroup test.
  - id: grp.foundations.exponent-two-abelian
    reason: The false statement on groups of exponent p and Exercise 4 use that a group in which every square is the identity is abelian.
  - id: grp.pgroups.order-p-squared
    reason: The false statement on groups of exponent p uses that groups of order 9 are abelian, to show that 27 is the least order of a witness.
  - id: grp.products.direct-product
    reason: C_p^n is the direct product of n copies of C_p; the false statements on automorphisms and subgroups of C_p x C_p, the theorem on Omega_1, and Exercises 6 and 12 work in direct products.
  - id: grp.products.internal-direct-product
    reason: Proof B of the classification and both proofs of the theorem on complements recognise a group as the internal direct product of two subgroups with trivial intersection and product the whole group.
  - id: grp.homs.homomorphism
    reason: The theorem that homomorphisms are linear maps, the p-th power map in the theorem on Omega_1, and the syndrome map of a Hamming code are homomorphisms; their kernels and images are subgroups.
  - id: grp.homs.automorphism-group
    reason: The theorem on automorphisms identifies Aut(C_p^n), under composition, with GL_n(F_p).
  - id: grp.homs.first-isomorphism
    reason: The theorem on Omega_1 gets |A^p| = |A|/|Omega_1(A)| from A/Omega_1(A) = A^p; the theorem on Hamming codes gets the number of codewords from the image of the syndrome map; Proof C of the subgroup count and Exercise 7 count a kernel the same way.
  - id: grp.homs.characteristic-subgroup
    reason: The theorem on complements, the theorem on Omega_1, the example of C_4 x C_2, the false statement on characteristic lines and Exercises 9 and 14 use characteristic subgroups.
  - id: grp.cosets.lagrange
    reason: Proof A of the subgroup count uses it to see that every subgroup of C_p^n has order p^k with 0 <= k <= n.
  - id: grp.homs.correspondence
    reason: The example of the subgroups of C_2^3 and the solution of Exercise 8 count the subgroups containing a given subgroup L as the subgroups of the quotient by L.
  - id: grp.cosets.quotient-group
    reason: The theorem on Omega_1 forms the quotient A/A^p and computes p-th powers of cosets in it.
  - id: grp.actions.orbit-stabiliser
    reason: Proof B of the subgroup count divides the order of GL_n(F_p) by the order of the stabiliser of one subspace.
  - id: grp.actions.cauchy
    reason: The false statement on exponent p and the solutions of Exercises 13 and 14 use that a prime dividing the order of a finite group is the order of some element.
  - id: grp.linear.order-of-gl
    reason: The theorem on automorphisms gives the order of GL_n(F_p) and derives it again by counting ordered bases; Proof B of the subgroup count uses it.
  - id: grp.linear.regular-action-on-bases
    reason: Part 2 of the theorem on automorphisms is this theorem for the field F_p, proved again here.
  - id: grp.linear.counting-subspaces
    reason: The theorem on the number of subgroups of C_p^n is this count for the field with p elements; the lesson proves it again in three ways.
  - id: grp.linear.centre-of-gl
    reason: The solution of Exercise 2 finds the centre of GL_n(F_p) as the group of non-zero scalar matrices and compares it with this theorem.
  - id: grp.zoo.binary-words-hamming-weight
    reason: The definitions of a code use binary words under exclusive or, their weight, and the distance d(u, v) = wt(u + v), with its triangle inequality.
  - id: grp.zoo.heisenberg-p
    reason: The witness of the false statement on groups of exponent p is the Heisenberg group of order 27.
  - id: grp.zoo.q-and-q-mod-z
    reason: The false statement on infinite abelian p-groups uses the group of complex roots of unity of p-power order.
  - id: grp.pgroups.centre-nontrivial
    reason: The solution of Exercise 13 uses that a non-trivial finite p-group has non-trivial centre.
  - id: grp.pgroups.minimal-normal-order-p
    reason: Exercise 14 compares the minimal normal subgroup V_4 of A_4 with the minimal normal subgroups of a p-group, which have order p.
  - id: grp.abelian.primary-decomposition
    reason: The solution of Exercise 12 splits a finite abelian group into its primary components.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The solution of Exercise 14 conjugates double transpositions in A_4 by relabelling the points of their cycles.
techniques: [tech.do-linear-algebra-over-fp, tech.count-two-ways, tech.count-by-successive-choices, tech.let-the-group-act, tech.stabilise-a-flag, tech.choose-an-extremal-object, tech.recognise-a-product-from-inside, tech.induct-on-the-order, tech.fibres-are-cosets, tech.compare-sizes-to-force-equality, tech.act-on-lines, tech.identify-by-a-faithful-action-and-order, tech.pin-down-a-map-by-generator-images, tech.dualise-the-statement, tech.pass-through-a-characteristic-subgroup, tech.argue-one-prime-at-a-time, tech.search-the-small-groups-first, tech.tabulate-and-guess]
connections:
  - from: grp.pgroups.elementary-abelian-subgroup-count
    rel: specialises
    to: grp.linear.counting-subspaces
    reason: Subgroups of C_p^n are the subspaces of F_p^n, so the count is the count of k-dimensional subspaces over the field with q = p elements.
  - from: grp.pgroups.elementary-abelian-subgroup-count
    rel: specialises
    to: grp.pgroups.counting-subgroups
    reason: The congruence to 1 modulo p holds for the subgroups of order p^k of every finite p-group; for C_p^n it is part of this theorem, proved by Proof C.
  - from: grp.pgroups.elementary-abelian-automorphisms
    rel: equivalent-to
    to: grp.linear.aut-of-elementary-abelian
    reason: Both say that Aut(C_p^n) is GL_n(F_p); this lesson proves it from the theorem that homomorphisms of elementary abelian groups are linear maps.
  - from: grp.pgroups.elementary-abelian-automorphisms
    rel: equivalent-to
    to: grp.zoo.elementary-abelian-automorphisms
    reason: The zoo's data sheet states the same theorem and quotes the vector space structure from this lesson.
  - from: grp.pgroups.elementary-abelian-classification
    rel: same-idea-as
    to: grp.abelian.cyclic-of-maximal-order-is-direct-factor
    reason: Proof B of the classification splits off <x> by a subgroup H chosen largest among those meeting <x> only in e. In a general finite abelian p-group the same extremal choice works when x has largest order, but the contradiction step must be redone (y is taken outside <x>H with y^p in <x>H and corrected by a power of x, using that the order of x is largest); in an elementary abelian group every x other than e has largest order and y^p = e, so no correction is needed.
  - from: grp.pgroups.elementary-abelian-complements
    rel: contrasts-with
    to: grp.abelian.false-every-cyclic-subgroup-is-a-factor
    reason: In an elementary abelian group every subgroup is a direct factor; in C_4 x C_2 the subgroup generated by (2, 0) is not, as the example of this lesson shows.
  - from: grp.pgroups.omega-and-p-th-powers
    rel: illuminates
    to: grp.pgroups.frattini-of-p-group
    reason: For a finite abelian p-group A the subgroup generated by p-th powers and commutators is A^p, and A/A^p is the elementary abelian quotient that the Burnside basis theorem reads as a vector space.
  - from: grp.pgroups.elementary-abelian
    rel: illuminates
    to: grp.pgroups.burnside-basis
    reason: The Frattini quotient of a p-group is elementary abelian, so it is a vector space over F_p; the basis theorem is linear algebra in that space.
  - from: grp.pgroups.hamming-code
    rel: uses
    to: grp.homs.first-isomorphism
    reason: The Hamming code is the kernel of the syndrome map, which is onto F_2^r, so it has 2^n / 2^r elements.
  - from: grp.pgroups.false-exponent-p-abelian
    rel: same-idea-as
    to: grp.zoo.false-exponent-p-implies-abelian
    reason: The zoo states the same false statement with the same witness for every odd p; this lesson adds that 27 is the least order of a witness.
checks:
  scripts: [checks/elementary_abelian.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 14 units round 1 changed or questioned, the front matter, Techniques and the Check record"}
---

# Elementary abelian groups are vector spaces

Throughout, $p$ is a prime and $\mathbb{F}_p$ is the field of residues modulo $p$. An *elementary abelian $p$-group* is an abelian group in which every element other than the identity has order $p$; equivalently, an abelian group in which $x^p = e$ for every $x$ ([[grp.zoo.elementary-abelian]]). The standard one of order $p^n$ is $C_p^n = C_p \times \cdots \times C_p$ with $n$ factors. Since $C_p$ is the additive group of $\mathbb{F}_p$, the group $C_p^n$ is the additive group of the vector space $\mathbb{F}_p^n$ of $n$-tuples, added coordinate by coordinate.

When an elementary abelian group is treated as a vector space it is written additively: identity $0$, operation $+$, and $kx = x + \cdots + x$ ($k$ terms) for an integer $k \ge 1$, $0x = 0$, $kx = -((-k)x)$ for $k < 0$. The condition $x^p = e$ reads $px = 0$. The standard basis vectors of $\mathbb{F}_p^n$ are $e_1, \dots, e_n$, where $e_j$ has a $1$ in place $j$ and $0$ elsewhere. A *line* is a subspace of dimension $1$, the set of multiples of one non-zero vector, and a *plane* is a subspace of dimension $2$.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-planes-over-f2-and-f3 check=attacked,script -->
**$V_4$ and $C_3 \times C_3$, drawn as planes.**

*Case 1: $V_4 = C_2 \times C_2$.* Write it as $\mathbb{F}_2^2$: the four pairs $(a, b)$ with $a, b \in \lbrace 0, 1 \rbrace$, added modulo $2$. Each non-zero vector $v$ has order $2$, and $\langle v \rangle = \lbrace 0, v \rbrace$ is the line through $v$. There are three non-zero vectors, $(1,0)$, $(0,1)$, $(1,1)$, so three subgroups of order $2$, and they are the three lines through $0$ in this plane.

An automorphism $\alpha$ of $V_4$ is fixed by $u = \alpha(1,0)$ and $w = \alpha(0,1)$, because $\alpha(a, b) = a u + b w$. For $\alpha$ to be injective, $u$ and $w$ must be non-zero and different: if $u = w$ then $\alpha(1,1) = u + u = 0$. Conversely, for any two different non-zero $u, w$ the rule $(a, b) \mapsto a u + b w$ is a homomorphism, and it sends $(1,0), (0,1), (1,1)$ to $u, w, u + w$, which are the three non-zero vectors, so it is a bijection. That gives $3 \cdot 2 = 6$ automorphisms. Writing $u$ and $w$ as the columns of a matrix, they are the six invertible $2 \times 2$ matrices over $\mathbb{F}_2$. For example the matrix with columns $(1,0)$ and $(1,1)$ fixes $(1,0)$ and swaps $(0,1)$ with $(1,1)$. The six automorphisms permute the three lines in all six possible ways.

*Case 2: $C_3 \times C_3$.* Write it as $\mathbb{F}_3^2$, pairs of residues modulo $3$. Each non-zero vector $v$ has order $3$, and $\langle v \rangle = \lbrace 0, v, 2v \rbrace$ is the line through $v$. Each line holds two non-zero vectors, and there are $8$ non-zero vectors, so there are $4$ lines and $4$ subgroups of order $3$:

$$\langle (1,0) \rangle, \quad \langle (0,1) \rangle, \quad \langle (1,1) \rangle, \quad \langle (1,2) \rangle .$$

An automorphism is again $(a, b) \mapsto a u + b w$ with $u = \alpha(1,0)$ and $w = \alpha(0,1)$, and any choice of $u, w$ gives a homomorphism. It is injective exactly when $w$ is not on the line through $u$ (and $u \ne 0$): if $a u + b w = 0$ with $(a, b) \ne (0,0)$, then $b \ne 0$ (as $u \ne 0$ has order $3$) and $w = -b^{-1} a u$ lies on the line of $u$. So $u$ is any of $8$ non-zero vectors and $w$ any of the $9 - 3 = 6$ vectors off its line: $48$ automorphisms, the invertible $2 \times 2$ matrices over $\mathbb{F}_3$. They permute the four lines. A matrix that fixes every line sends $(1,0) \mapsto a(1,0)$, $(0,1) \mapsto b(0,1)$ and $(1,1) \mapsto c(1,1)$, and $(1,1) = (1,0) + (0,1)$ forces $a = b = c$; so only $I$ and $2I$ fix every line. By the first isomorphism theorem the image in the group of permutations of the four lines has $48/2 = 24$ elements: every permutation of the lines comes from an automorphism.

**Prompt.** What do the two cases share? What would the same pictures say about $C_p \times C_p$ for any prime $p$?

<details>
<summary>What the two cases share</summary>

In both, the group is a plane over $\mathbb{F}_p$; its subgroups of order $p$ are the lines through $0$; and its automorphisms are the invertible $2 \times 2$ matrices over $\mathbb{F}_p$, acting on the lines. The counts follow the same pattern: there are $p^2 - 1$ non-zero vectors and $p - 1$ on each line, so $(p^2 - 1)/(p - 1) = p + 1$ lines; and $(p^2 - 1)(p^2 - p)$ automorphisms, giving $6$ for $p = 2$ and $48$ for $p = 3$.

The point of the lesson is that this is not a coincidence of small cases. An elementary abelian $p$-group *is* a vector space over $\mathbb{F}_p$, in exactly one way ([[grp.pgroups.elementary-abelian]]), and questions about its subgroups, homomorphisms and automorphisms are questions of linear algebra: [[grp.pgroups.elementary-abelian-subgroup-count]], [[grp.pgroups.elementary-abelian-automorphisms]].

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.elementary-abelian check=attacked -->
**Theorem (elementary abelian groups are vector spaces).** Let $E$ be an abelian group, written additively, with $px = 0$ for every $x \in E$.

1. For $k \in \mathbb{Z}$, the rule $(k \bmod p) \cdot x = kx$ is well defined, and with it $E$ is a vector space over $\mathbb{F}_p$ whose addition is the group operation. It is the only such structure: in any vector space structure over $\mathbb{F}_p$ on $E$ whose addition is the group operation, $(k \bmod p) \cdot x = kx$.
2. A subset of $E$ is a subgroup if and only if it is a subspace.
3. If $E'$ is another abelian group with $px = 0$ for all $x$ (for the same $p$), a map $f : E \to E'$ is a homomorphism if and only if it is $\mathbb{F}_p$-linear. In particular the automorphisms of $E$ are exactly the invertible linear maps from $E$ to itself.

Conversely, the additive group of any vector space over $\mathbb{F}_p$ is elementary abelian (Exercise 5). The hypothesis $px = 0$ makes the rule in part 1 well defined; commutativity is needed for the axiom $k(x + y) = kx + ky$.

<!-- unit: kind=theorem id=grp.pgroups.elementary-abelian-classification check=attacked -->
**Theorem (classification).** Let $E$ be a finite elementary abelian $p$-group. Then $|E| = p^n$ for some $n \ge 0$ and $E \cong C_p^n$. The number $n$, the dimension of $E$ over $\mathbb{F}_p$, is determined by $E$; it is the **rank** of $E$. Two finite elementary abelian $p$-groups are isomorphic if and only if they have the same order.

<!-- unit: kind=theorem id=grp.pgroups.elementary-abelian-automorphisms check=attacked -->
**Theorem (automorphisms of $C_p^n$).** Let $n \ge 1$. Sending an automorphism $\alpha$ of $C_p^n = \mathbb{F}_p^n$ to the matrix whose $j$-th column is $\alpha(e_j)$ is an isomorphism $\operatorname{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$. Moreover:

1. $|\operatorname{Aut}(C_p^n)| = (p^n - 1)(p^n - p)(p^n - p^2) \cdots (p^n - p^{n-1})$.
2. For any two ordered bases $(u_1, \dots, u_n)$ and $(w_1, \dots, w_n)$ of $\mathbb{F}_p^n$ there is exactly one automorphism $\alpha$ with $\alpha(u_j) = w_j$ for all $j$.
3. $\operatorname{Aut}(C_p^n)$ acts transitively on the non-zero elements, and, for each $k$, on the subgroups of order $p^k$.

An automorphism need not be a product of automorphisms of the $n$ factors ([[grp.pgroups.false-automorphisms-preserve-factors]]).

<!-- unit: kind=theorem id=grp.pgroups.elementary-abelian-subgroup-count check=attacked -->
**Theorem (the number of subgroups of $C_p^n$).** Every subgroup of $C_p^n$ has order $p^k$ for some $0 \le k \le n$, and for each such $k$ the number of subgroups of order $p^k$ is the Gaussian binomial coefficient

$$\binom{n}{k}_p = \prod_{i=0}^{k-1} \frac{p^{n-i} - 1}{p^{k-i} - 1} = \frac{(p^n - 1)(p^{n-1} - 1) \cdots (p^{n-k+1} - 1)}{(p^k - 1)(p^{k-1} - 1) \cdots (p - 1)} ,$$

an empty product being $1$. This number is congruent to $1$ modulo $p$. In particular $C_p^n$ has $(p^n - 1)/(p - 1)$ subgroups of order $p$.

<!-- unit: kind=theorem id=grp.pgroups.elementary-abelian-complements check=attacked -->
**Theorem (complements, and no characteristic subgroups).** Let $E$ be a finite elementary abelian $p$-group and $W$ a subgroup.

1. $W$ has a **complement**: a subgroup $U$ with $W \cap U = \lbrace 0 \rbrace$ and $W + U = E$. Then $E$ is the internal direct product of $W$ and $U$, so $E \cong W \times U$, and every subgroup of $E$ is a direct factor.
2. If $W \ne \lbrace 0 \rbrace$ and $W \ne E$, some automorphism of $E$ moves $W$. So the only characteristic subgroups of $E$ are $\lbrace 0 \rbrace$ and $E$.

Both parts fail for abelian $p$-groups that are not elementary abelian: in $C_4 \times C_2$ one subgroup of order $2$ has no complement and is characteristic ([[grp.pgroups.eg-c4-times-c2-not-elementary]]). A complement is not unique: Exercise 8 counts them.

<!-- unit: kind=theorem id=grp.pgroups.omega-and-p-th-powers check=attacked -->
**Theorem ($\Omega_1$ and $p$-th powers).** Let $A$ be a finite abelian $p$-group, written multiplicatively, and put

$$\Omega_1(A) = \lbrace x \in A : x^p = e \rbrace, \qquad A^p = \lbrace x^p : x \in A \rbrace .$$

1. $\Omega_1(A)$ and $A^p$ are characteristic subgroups of $A$.
2. $\Omega_1(A)$ and $A/A^p$ are elementary abelian.
3. $|\Omega_1(A)| = |A/A^p|$; that is, $|\Omega_1(A)| \cdot |A^p| = |A|$.
4. If $A = C_{p^{a_1}} \times \cdots \times C_{p^{a_d}}$ with every $a_i \ge 1$, then $|\Omega_1(A)| = p^d$.
5. $A$ is elementary abelian if and only if $\Omega_1(A) = A$, if and only if $A^p = \lbrace e \rbrace$.

In additive notation $A^p$ is written $pA$. Both hypotheses are needed. Without commutativity the elements with $x^p = e$ need not form a subgroup ([[grp.pgroups.false-elements-of-order-p-form-subgroup]]; in $D_4$ the reflections have order $2$ and the product of two of them can be a rotation of order $4$). Without finiteness part 3 fails ([[grp.pgroups.false-omega-and-quotient-same-order-infinite]]).

The groups $\mathbb{F}_2^n$ of binary words carry the first application of this lesson outside group theory. The words, their weight $\operatorname{wt}(v)$ (the number of letters $1$) and the distance $d(u, v) = \operatorname{wt}(u + v)$ (the number of places where $u$ and $v$ differ) are as in [[grp.zoo.binary-words-hamming-weight]]; there the sum is letterwise exclusive or, which is addition in $\mathbb{F}_2^n$.

<!-- unit: kind=definition id=grp.pgroups.linear-code check=attacked -->
**Definition (binary linear codes; the Hamming codes).** Let $n \ge 1$.

- A **binary code** of length $n$ is a subset $C$ of $\mathbb{F}_2^n$ with at least two elements, its **codewords**. Its **minimum distance** $d(C)$ is the least distance $d(u, v)$ between two different codewords. An **$(n, M, d)$-code** is a code of length $n$ with $M$ codewords and minimum distance $d$.
- A **linear code** is a binary code that is a subgroup of $\mathbb{F}_2^n$. By [[grp.pgroups.elementary-abelian]] this is the same as a subspace, so a linear code has $2^k$ codewords, $k$ its dimension.
- A code $C$ is **perfect** (here always with radius $1$) if every word of $\mathbb{F}_2^n$ is at distance at most $1$ from exactly one codeword; that is, the balls $B(c) = \lbrace v : d(v, c) \le 1 \rbrace$, $c \in C$, partition $\mathbb{F}_2^n$.
- Let $r \ge 2$ and $n = 2^r - 1$. The **check matrix** $M_r$ is the $r \times n$ matrix over $\mathbb{F}_2$ whose $k$-th column is the number $k$ written in binary with $r$ digits, the most significant digit at the top. The **syndrome** of a word $v$ is $s(v) = M_r v \in \mathbb{F}_2^r$, with $v$ written as a column. The **Hamming code** is $H_r = \lbrace v \in \mathbb{F}_2^n : s(v) = 0 \rbrace$.

Write $\varepsilon_i$ for the word with a single letter $1$, in position $i$. Since $M_r v$ is the sum of the columns of $M_r$ in the positions where $v$ has a $1$, the syndrome of $v$ is the sum, in $\mathbb{F}_2^r$, of the binary expansions of the positions of the letters $1$ of $v$. For $r = 3$:

$$M_3 = \begin{pmatrix} 0 & 0 & 0 & 1 & 1 & 1 & 1 \\ 0 & 1 & 1 & 0 & 0 & 1 & 1 \\ 1 & 0 & 1 & 0 & 1 & 0 & 1 \end{pmatrix} .$$

<!-- unit: kind=theorem id=grp.pgroups.linear-code-distance-is-weight check=attacked -->
**Theorem (distance in a linear code).** For a linear code $C$, the minimum distance is the least weight of a non-zero codeword:

$$d(C) = \min \lbrace \operatorname{wt}(c) : c \in C,\ c \ne 0 \rbrace .$$

<!-- unit: kind=theorem id=grp.pgroups.hamming-code check=attacked,script -->
**Theorem (the Hamming codes).** Let $r \ge 2$ and $n = 2^r - 1$.

1. The syndrome map $s : \mathbb{F}_2^n \to \mathbb{F}_2^r$ is a surjective homomorphism, and its kernel $H_r$ is a linear code with $2^{n - r} = 2^{2^r - r - 1}$ codewords.
2. $d(H_r) = 3$. So $H_r$ is a $(2^r - 1,\ 2^{2^r - r - 1},\ 3)$-code.
3. (*Decoding.*) A word $v$ is a codeword exactly when $s(v) = 0$. If $c \in H_r$ and $v$ differs from $c$ in exactly one letter, at position $i$, then $s(v)$ is $i$ written in binary. So changing the letter of $v$ at the position that $s(v)$ names returns $c$.

For $r = 2, 3, 4, 5$ the parameters are $(3, 2, 3)$, $(7, 16, 3)$, $(15, 2048, 3)$ and $(31, 2^{26}, 3)$; $H_2 = \lbrace 000, 111 \rbrace$ is the code that repeats one letter three times. Every $H_r$ is perfect (Exercise 17), and $H_3$ does not correct two errors ([[grp.pgroups.false-hamming-corrects-two-errors]]).

## Proofs

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian.proof-integers-act-through-f-p of=grp.pgroups.elementary-abelian check=attacked -->
**Proof: the integers act through $\mathbb{F}_p$.**

*Idea.* Every abelian group is acted on by the integers, through multiples. When $px = 0$ for all $x$, the multiple $kx$ depends only on $k$ modulo $p$, and the vector space axioms are the laws of multiples.

*Part 1.* For integers $k, l$ and $x, y \in E$, the laws of exponents ([[grp.foundations.laws-of-exponents]]), written additively, give

$$(k + l)x = kx + lx, \qquad (kl)x = k(lx), \qquad 1x = x ,$$

and since $E$ is abelian also $k(x + y) = kx + ky$: for $k \ge 0$ rearrange the $2k$ terms of $(x + y) + \cdots + (x + y)$, and for $k < 0$ use in addition $-(x + y) = (-x) + (-y)$. If $k \equiv k' \pmod p$, write $k - k' = pm$; then $kx - k'x = (k - k')x = m(px) = m \cdot 0 = 0$. So $(k \bmod p) \cdot x = kx$ does not depend on the integer chosen to represent the residue. Each vector space axiom is now one of the four laws read modulo $p$: with $\bar a = a \bmod p$,

$$(\bar a + \bar b) \cdot x = (a + b)x = ax + bx, \quad (\bar a \bar b) \cdot x = (ab)x = a(bx), \quad \bar a \cdot (x + y) = ax + ay, \quad \bar 1 \cdot x = x ,$$

and $(E, +)$ is an abelian group by hypothesis. So $E$ is a vector space over $\mathbb{F}_p$.

For uniqueness, let $\ast$ be any scalar multiplication making $(E, +)$ a vector space over $\mathbb{F}_p$. Then $\bar 1 \ast x = x$, and for $k \ge 1$, distributivity over the sum of scalars gives $\bar k \ast x = (\bar 1 + \cdots + \bar 1) \ast x = x + \cdots + x = kx$. Also $\bar 0 \ast x = 0$, since $\bar 0 \ast x = (\bar 0 + \bar 0) \ast x = \bar 0 \ast x + \bar 0 \ast x$. Every residue is $\bar k$ for some $0 \le k < p$, so $\ast$ is the rule above.

*Part 2.* A subspace contains $0$, is closed under addition, and is closed under multiplication by $\overline{-1}$, which is negation; so it is a subgroup ([[grp.foundations.subgroup]]). A subgroup $S$ contains $0$ and is closed under addition and negation, so it contains $kx$ for every $x \in S$ and every integer $k$; that is, it is closed under scalar multiplication, and it is a subspace.

*Part 3.* A linear map is additive, so it is a homomorphism. A homomorphism $f$ satisfies $f(kx) = k f(x)$ for $k \ge 0$ by induction on $k$, and $f(-x) = -f(x)$; so $f(\bar k \cdot x) = \bar k \cdot f(x)$ for every residue, and $f$ is linear. An automorphism is a bijective homomorphism, that is, a bijective linear map, which is an invertible linear map. $\blacksquare$

*Uses.* [[grp.zoo.elementary-abelian]], [[grp.foundations.laws-of-exponents]], [[grp.foundations.subgroup]], [[grp.homs.homomorphism]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-classification.proof-choose-a-basis of=grp.pgroups.elementary-abelian-classification check=attacked -->
**Proof A of the classification: choose a basis.**

*Idea.* A basis of $n$ vectors gives coordinates, and taking coordinates is an isomorphism with $\mathbb{F}_p^n$; the order $p^n$ then fixes $n$.

By [[grp.pgroups.elementary-abelian]], $E$ is a vector space over $\mathbb{F}_p$. It is spanned by a finite set (all of $E$), so it has a spanning set $v_1, \dots, v_n$ of smallest size. That set is linearly independent: if $\sum a_i v_i = 0$ with some $a_j \ne 0$, then $v_j = -a_j^{-1} \sum_{i \ne j} a_i v_i$, and dropping $v_j$ leaves a smaller spanning set. So $v_1, \dots, v_n$ is a basis. The map

$$\varphi : \mathbb{F}_p^n \to E, \qquad (a_1, \dots, a_n) \mapsto a_1 v_1 + \cdots + a_n v_n$$

is linear; it is onto because the $v_i$ span, and one-to-one because they are independent. By part 3 of [[grp.pgroups.elementary-abelian]] it is a group isomorphism, so $E \cong \mathbb{F}_p^n = C_p^n$ and $|E| = p^n$. If also $E \cong C_p^m$, then $p^m = |E| = p^n$ and $m = n$. Finally two elementary abelian $p$-groups of the same order $p^n$ are both isomorphic to $C_p^n$. $\blacksquare$

*Uses.* [[grp.pgroups.elementary-abelian]], [[grp.zoo.elementary-abelian]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-classification.proof-split-off-a-cyclic-factor of=grp.pgroups.elementary-abelian-classification check=attacked -->
**Proof B of the classification: split off a cyclic factor.**

*Idea.* No linear algebra. Take $x \ne e$ and, among the subgroups that meet $\langle x \rangle$ only in $e$, one $H$ of largest order. Then $\langle x \rangle H$ is all of $E$, so $E = \langle x \rangle \times H$, and induction finishes.

Write $E$ multiplicatively and use strong induction on $|E|$. If $E = \lbrace e \rbrace$, then $E \cong C_p^0$. Otherwise choose $x \ne e$. Since $x^p = e$ and $p$ is prime, $x$ has order $p$ and $\langle x \rangle \cong C_p$. Among the subgroups $H$ of $E$ with $H \cap \langle x \rangle = \lbrace e \rbrace$ (the trivial subgroup is one) choose one of largest order.

*Claim: $\langle x \rangle H = E$.* Suppose not, and take $y \in E$ outside $\langle x \rangle H$. Since $E$ is abelian and $y^p = e$, the set $H' = \lbrace h y^b : h \in H,\ 0 \le b < p \rbrace$ is a subgroup; it contains $H$ and $y$, and $y \notin H$, so $|H'| > |H|$. By the choice of $H$, the subgroup $H'$ meets $\langle x \rangle$ in more than $e$: there are $a, b, h$ with $x^a = h y^b \ne e$. If $b = 0$ then $x^a = h \in H \cap \langle x \rangle = \lbrace e \rbrace$, a contradiction. So $1 \le b \le p - 1$, and $b$ has an inverse $c$ modulo $p$. Then $y^b = h^{-1} x^a$, and

$$y = y^{bc} = (y^b)^c = (h^{-1} x^a)^c = x^{ac} h^{-c} \in \langle x \rangle H ,$$

which contradicts the choice of $y$. So $\langle x \rangle H = E$.

Both $\langle x \rangle$ and $H$ are normal, as $E$ is abelian; they meet in $e$; their product is $E$. So $E$ is their internal direct product ([[grp.products.internal-direct-product]]) and $|E| = p |H|$. The group $H$ is elementary abelian of smaller order, so by induction $H \cong C_p^m$ for some $m$, and $E \cong C_p \times C_p^m = C_p^{m+1}$, of order $p^{m+1}$. That $n$ is determined by $E$ follows from the order, as in Proof A. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]].
*Packaging.* Strong induction on $|E|$; inside it, an extremal choice and a contradiction.

**Comparing the two proofs.** They have different ideas. Proof A uses the vector space structure and the fact that a finite spanning set contains a basis; it is the proof to remember, and it extends to infinite elementary abelian groups once one knows that every vector space has a basis (which needs Zorn's lemma). Proof B uses only the group: the extremal choice of $H$ and the fact that every non-zero residue modulo $p$ is invertible. It shows something Proof A hides: *any* non-identity element generates a direct factor. The same argument with any subgroup $W$ in place of $\langle x \rangle$ is Proof B of [[grp.pgroups.elementary-abelian-complements]]. The proof uses $y^p = e$ in two places: to make $H' = \lbrace h y^b : 0 \le b < p \rbrace$ a subgroup, and to get $y = y^{bc}$ from $bc \equiv 1 \pmod p$. In a finite abelian $p$-group that is not elementary abelian both can fail. The extremal choice of $H$ still works if $x$ is chosen of largest order ([[grp.abelian.cyclic-of-maximal-order-is-direct-factor]]), but the contradiction step must be redone: one takes $y$ outside $\langle x \rangle H$ with $y^p \in \langle x \rangle H$ (for any $z$ outside, the last power $z^{p^j}$ outside will do), uses that no element has order larger than that of $x$ to write $y^p = x^{pa} h$ with $h \in H$, and replaces $y$ by $y x^{-a}$, which is still outside $\langle x \rangle H$ and has $p$-th power in $H$. Then $H'$ is a subgroup as before, and $y^{bc}$ is $y$ times an element of $H$, which is enough for the contradiction. For $x$ not of largest order the claim itself can fail: in $C_4 \times C_2$, with $x$ the element $(2, 0)$ of order $2$, no subgroup meeting $\langle x \rangle$ only in the identity is a complement ([[grp.pgroups.eg-c4-times-c2-not-elementary]]).

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-automorphisms.proof-columns-form-a-basis of=grp.pgroups.elementary-abelian-automorphisms check=attacked -->
**Proof: the columns of an automorphism form a basis.**

*Idea.* An automorphism is an invertible linear map; it is fixed by the images of $e_1, \dots, e_n$, and those images must form a basis. Count bases one vector at a time.

By part 3 of [[grp.pgroups.elementary-abelian]] the automorphisms of $\mathbb{F}_p^n$ are its invertible linear maps. A linear map $\alpha$ satisfies $\alpha(\sum a_j e_j) = \sum a_j \alpha(e_j)$, so it is fixed by the tuple $(\alpha(e_1), \dots, \alpha(e_n))$, and every tuple $(u_1, \dots, u_n)$ comes from exactly one linear map, $\sum a_j e_j \mapsto \sum a_j u_j$. That map is onto if and only if the $u_j$ span, and one-to-one if and only if $\sum a_j u_j = 0$ forces all $a_j = 0$, that is, if and only if the $u_j$ are independent. So $\alpha$ is invertible exactly when $(u_1, \dots, u_n)$ is a basis, exactly when the matrix with columns $u_j$ is invertible. Composition of maps corresponds to the product of matrices, so $\alpha \mapsto$ (matrix of $\alpha$) is an isomorphism $\operatorname{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$ ([[grp.homs.automorphism-group]]).

*Part 1.* Count ordered bases $(u_1, \dots, u_n)$ by choosing the vectors in turn. Suppose $u_1, \dots, u_i$ are independent. Their combinations $\sum_{j \le i} a_j u_j$ are $p^i$ different vectors, by independence, and they form the span. The tuple $(u_1, \dots, u_{i+1})$ is independent exactly when $u_{i+1}$ is outside that span. If $u_{i+1}$ is inside, it gives a relation. If $u_{i+1}$ is outside and $\sum_{j \le i+1} a_j u_j = 0$, then $a_{i+1} = 0$, for otherwise $u_{i+1} = -a_{i+1}^{-1} \sum_{j \le i} a_j u_j$ would be inside; the relation is then among $u_1, \dots, u_i$, so every $a_j$ is $0$ by their independence. So there are $p^n - p^i$ choices for $u_{i+1}$, and

$$|GL_n(\mathbb{F}_p)| = (p^n - 1)(p^n - p) \cdots (p^n - p^{n-1}) ,$$

as in [[grp.linear.order-of-gl]].

*Part 2.* Let $\beta$ and $\gamma$ be the automorphisms with $\beta(e_j) = u_j$ and $\gamma(e_j) = w_j$. Then $\gamma \beta^{-1}$ sends $u_j$ to $w_j$. Any automorphism doing so agrees with $\gamma \beta^{-1}$ on a basis, so it is $\gamma \beta^{-1}$.

*Part 3.* A basis $w_1, \dots, w_k$ of a subspace $W$ can be extended to a basis of $\mathbb{F}_p^n$: add vectors outside the current span one at a time, as in part 1, until the span is everything. Given two subspaces $W, W'$ of dimension $k$, extend a basis of each and use part 2 to map the first extended basis to the second; the automorphism maps $W$ onto $W'$. Subgroups of order $p^k$ are the subspaces of dimension $k$ ([[grp.pgroups.elementary-abelian]], and a $k$-dimensional space has $p^k$ vectors by part 1's count). The case $k = 1$, with $W = \langle v \rangle$ and $W' = \langle v' \rangle$ and the bases $v$ and $v'$, sends $v$ to $v'$: the action on non-zero vectors is transitive. $\blacksquare$

*Uses.* [[grp.pgroups.elementary-abelian]], [[grp.homs.automorphism-group]], [[grp.linear.order-of-gl]], [[grp.linear.regular-action-on-bases]].
*Packaging.* Direct; the count is by successive choices.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-subgroup-count.proof-count-independent-tuples of=grp.pgroups.elementary-abelian-subgroup-count check=attacked -->
**Proof A of the subgroup count: count independent tuples.**

*Idea.* Count the pairs (a subspace of dimension $k$, an ordered basis of it) in two ways.

By [[grp.pgroups.elementary-abelian]] the subgroups of $C_p^n$ are the subspaces of $\mathbb{F}_p^n$, and a subspace of dimension $k$ has $p^k$ elements; by Lagrange's theorem ([[grp.cosets.lagrange]]) every subgroup has order $p^k$ with $0 \le k \le n$. So we count subspaces of dimension $k$; call their number $N$.

Let $T$ be the set of ordered $k$-tuples of independent vectors of $\mathbb{F}_p^n$. Choosing the vectors in turn as in the proof of [[grp.pgroups.elementary-abelian-automorphisms]],

$$|T| = (p^n - 1)(p^n - p) \cdots (p^n - p^{k-1}) .$$

Each tuple in $T$ spans exactly one subspace of dimension $k$, and is an ordered basis of it. Each subspace $W$ of dimension $k$ is isomorphic to $\mathbb{F}_p^k$, so it has $(p^k - 1)(p^k - p) \cdots (p^k - p^{k-1})$ ordered bases. Counting $T$ by the subspace each tuple spans,

$$|T| = N \cdot \prod_{i=0}^{k-1} (p^k - p^i), \qquad N = \prod_{i=0}^{k-1} \frac{p^n - p^i}{p^k - p^i} = \prod_{i=0}^{k-1} \frac{p^i (p^{n-i} - 1)}{p^i (p^{k-i} - 1)} = \prod_{i=0}^{k-1} \frac{p^{n-i} - 1}{p^{k-i} - 1} . \qquad \blacksquare$$

*Uses.* [[grp.pgroups.elementary-abelian]], [[grp.pgroups.elementary-abelian-automorphisms]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a count in two ways.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-subgroup-count.proof-orbit-stabiliser-on-subspaces of=grp.pgroups.elementary-abelian-subgroup-count check=attacked -->
**Proof B of the subgroup count: orbit and stabiliser on subspaces.**

*Idea.* $GL_n(\mathbb{F}_p)$ permutes the subspaces of dimension $k$ transitively, so their number is the order of the group divided by the order of the stabiliser of one of them; that stabiliser is a group of block triangular matrices.

Let $G = GL_n(\mathbb{F}_p)$ act on the set $X_k$ of $k$-dimensional subspaces by $g \cdot W = g(W)$; an invertible linear map sends a subspace to a subspace of the same dimension. The action is transitive by part 3 of [[grp.pgroups.elementary-abelian-automorphisms]]. By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), $|X_k| = |G| / |G_{W_0}|$, where $W_0$ is the span of $e_1, \dots, e_k$.

A matrix $g$ maps $W_0$ into itself exactly when $g e_j \in W_0$ for $j \le k$, that is, when its first $k$ columns are zero in rows $k + 1, \dots, n$; and then $g(W_0) = W_0$, since $g$ is one-to-one and both have $p^k$ elements. So $G_{W_0}$ consists of the invertible matrices of block form

$$g = \begin{pmatrix} A & B \\ 0 & D \end{pmatrix}, \qquad A \in M_k(\mathbb{F}_p),\ B \in M_{k \times (n-k)}(\mathbb{F}_p),\ D \in M_{n-k}(\mathbb{F}_p) .$$

Since $\det g = \det A \det D$, such a $g$ is invertible exactly when $A$ and $D$ are; $B$ is free. So $|G_{W_0}| = |GL_k(\mathbb{F}_p)| \cdot |GL_{n-k}(\mathbb{F}_p)| \cdot p^{k(n-k)}$.

Taking $p^i$ out of each factor $p^m - p^i$ gives $|GL_m(\mathbb{F}_p)| = p^{m(m-1)/2} \prod_{j=1}^{m} (p^j - 1)$. The powers of $p$ cancel, because with $m = n - k$

$$\frac{n(n-1)}{2} - \frac{k(k-1)}{2} - \frac{m(m-1)}{2} - km = \frac{(k+m)^2 - k^2 - m^2}{2} - km = 0 .$$

So

$$|X_k| = \frac{\prod_{j=1}^{n} (p^j - 1)}{\prod_{j=1}^{k} (p^j - 1) \prod_{j=1}^{n-k} (p^j - 1)} = \frac{\prod_{j=n-k+1}^{n} (p^j - 1)}{\prod_{j=1}^{k} (p^j - 1)} = \prod_{i=0}^{k-1} \frac{p^{n-i} - 1}{p^{k-i} - 1} . \qquad \blacksquare$$

*Uses.* [[grp.pgroups.elementary-abelian-automorphisms]], [[grp.actions.orbit-stabiliser]], [[grp.linear.order-of-gl]].
*Packaging.* Direct: orbit and stabiliser.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-subgroup-count.proof-split-by-a-hyperplane of=grp.pgroups.elementary-abelian-subgroup-count check=attacked -->
**Proof C of the congruence: split by a hyperplane.**

*Idea.* Fix a hyperplane $P$. The $k$-dimensional subspaces not inside $P$ come in batches of $p^{n-k}$, one batch for each $(k-1)$-dimensional subspace of $P$. So modulo $p$ only the subspaces inside $P$ count, and induction ends at $1$.

Let $N(n, k)$ be the number of $k$-dimensional subspaces of $\mathbb{F}_p^n$; then $N(n, 0) = N(n, n) = 1$. Let $1 \le k \le n - 1$ and let $P = \lbrace v : v_n = 0 \rbrace$, a copy of $\mathbb{F}_p^{n-1}$. The subspaces of dimension $k$ inside $P$ number $N(n - 1, k)$.

Let $W$ have dimension $k$ and $W \not\subseteq P$. The map $W \to \mathbb{F}_p$, $v \mapsto v_n$, is linear and not zero, so it is onto; by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) its kernel $W \cap P$ has $p^{k-1}$ elements, so dimension $k - 1$. Now fix a subspace $U \subseteq P$ of dimension $k - 1$ and count the subspaces $W \not\subseteq P$ with $W \cap P = U$ by counting pairs $(W, v)$ with $v \in W$, $v \notin P$.

- Each $v \notin P$ lies in exactly one such $W$, namely $U + \langle v \rangle$. Indeed, $\langle v \rangle$ meets $P$ only in $0$ (a multiple $av$ with $a \ne 0$ has last coordinate $a v_n \ne 0$), so $U + \langle v \rangle$ has $p^{k-1} \cdot p = p^k$ elements and dimension $k$; it is not inside $P$, so its intersection with $P$ has dimension $k - 1$ and contains $U$, hence equals $U$. And any $W$ of the kind counted that contains $v$ contains $U + \langle v \rangle$, which has as many elements as $W$, so equals it.
- Each such $W$ contains $|W| - |W \cap P| = p^k - p^{k-1}$ vectors outside $P$.

There are $p^n - p^{n-1}$ vectors outside $P$, so the number of such $W$ is

$$\frac{p^n - p^{n-1}}{p^k - p^{k-1}} = p^{n-k} .$$

Summing over the $N(n-1, k-1)$ choices of $U$,

$$N(n, k) = N(n-1, k) + p^{n-k} N(n-1, k-1) .$$

Since $n - k \ge 1$, this gives $N(n, k) \equiv N(n-1, k) \pmod p$. Repeating, by induction on $n - k$,

$$N(n, k) \equiv N(n-1, k) \equiv \cdots \equiv N(k, k) = 1 \pmod p . \qquad \blacksquare$$

*Uses.* [[grp.pgroups.elementary-abelian]], [[grp.homs.first-isomorphism]].
*Packaging.* A count in two ways gives a recursion; then induction on $n - k$.

**Comparing the three proofs.** Proofs A and B both give the formula, from the count of bases. They are close: the set $T$ of Proof A is one orbit of $GL_n(\mathbb{F}_p)$, and Proof B divides by a stabiliser where Proof A divides by the number of bases of one subspace. But Proof B shows what A hides: written as $|GL_n| / (|GL_k| \, |GL_{n-k}| \, p^{k(n-k)})$, the number is unchanged when $k$ is replaced by $n - k$, so $C_p^n$ has as many subgroups of order $p^k$ as of index $p^k$ (Exercise 7 finds a bijection). Neither shows the congruence: the formula is a quotient, and its residue modulo $p$ is not visible. Proof C gives the congruence and does not give the formula directly; its recursion has the shape of Pascal's rule for binomial coefficients, with an extra factor $p^{n-k}$, and with $N(n,0) = N(n,n) = 1$ it fixes every $N(n,k)$. The congruence is the elementary abelian case of [[grp.pgroups.counting-subgroups]], which holds for every finite $p$-group and needs other ideas.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-complements.proof-extend-a-basis of=grp.pgroups.elementary-abelian-complements check=attacked -->
**Proof A of the theorem on complements: extend a basis.**

*Idea.* Extend a basis of $W$ to a basis of $E$; the added vectors span a complement. For part 2, an automorphism can carry a non-zero vector of $W$ to a vector outside $W$.

*Part 1.* By [[grp.pgroups.elementary-abelian-classification]] we may take $E = \mathbb{F}_p^n$, and $W$ is a subspace, of dimension $k$ say. Extend a basis $w_1, \dots, w_k$ of $W$ to a basis $w_1, \dots, w_k, u_{k+1}, \dots, u_n$ of $E$, as in part 3 of the proof of [[grp.pgroups.elementary-abelian-automorphisms]], and let $U$ be the span of the $u_j$. Then $W + U$ contains a basis, so it is $E$. If $x \in W \cap U$, then $x = \sum a_i w_i = \sum b_j u_j$, so $\sum a_i w_i - \sum b_j u_j = 0$, and independence makes every coefficient $0$; so $x = 0$. As $E$ is abelian, $W$ and $U$ are normal, and $E$ is their internal direct product ([[grp.products.internal-direct-product]]).

*Part 2.* Let $W \ne \lbrace 0 \rbrace$ and $W \ne E$. Choose $w \in W$ with $w \ne 0$ and $v \in E$ with $v \notin W$. By part 3 of [[grp.pgroups.elementary-abelian-automorphisms]] some automorphism $\alpha$ has $\alpha(w) = v$. Then $v \in \alpha(W)$ and $v \notin W$, so $\alpha(W) \ne W$, and $W$ is not characteristic ([[grp.homs.characteristic-subgroup]]). The subgroups $\lbrace 0 \rbrace$ and $E$ are characteristic in every group. $\blacksquare$

*Uses.* [[grp.pgroups.elementary-abelian-classification]], [[grp.pgroups.elementary-abelian-automorphisms]], [[grp.products.internal-direct-product]], [[grp.homs.characteristic-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.elementary-abelian-complements.proof-largest-subgroup-avoiding-w of=grp.pgroups.elementary-abelian-complements check=attacked -->
**Proof B of part 1: the largest subgroup that avoids $W$.**

*Idea.* Proof B of the classification, with $W$ in place of $\langle x \rangle$: a subgroup as large as possible among those meeting $W$ in $0$ is a complement.

Among the subgroups $U$ of $E$ with $U \cap W = \lbrace 0 \rbrace$ choose one of largest order. Suppose $W + U \ne E$ and take $y \notin W + U$. Let $U' = U + \langle y \rangle$, the subgroup generated by $U$ and $y$ (a subgroup, as $E$ is abelian). Since $py = 0$, every element of $U'$ is $u + by$ with $u \in U$ and $0 \le b < p$. It contains $U$ and $y$, and $y \notin U$, so $U'$ is larger than $U$; by the choice of $U$ it meets $W$ in a non-zero element $w = u + by$. If $b = 0$ then $w = u \in U \cap W = \lbrace 0 \rbrace$, a contradiction. So $b$ is invertible modulo $p$, with inverse $c$, and $y = c(by) = c(w - u) \in W + U$, a contradiction. So $W + U = E$, and $E$ is the internal direct product of $W$ and $U$. $\blacksquare$

*Uses.* [[grp.products.internal-direct-product]].
*Packaging.* Extremal choice and contradiction.

The two proofs have different ideas: A uses bases, B an extremal subgroup. Proof B uses $py = 0$ twice: to write every element of $U + \langle y \rangle$ as $u + by$ with $0 \le b < p$, and to get $y = c(by)$ from $bc \equiv 1 \pmod p$. In $C_4 \times C_2$ the element of $W$ that $U + \langle y \rangle$ reaches can be $2y$, and $y$ cannot be recovered from $2y$, which is why a complement can be missing there ([[grp.pgroups.eg-c4-times-c2-not-elementary]]).

<!-- unit: kind=proof id=grp.pgroups.omega-and-p-th-powers.proof-kernel-and-image-of-the-p-th-power-map of=grp.pgroups.omega-and-p-th-powers check=attacked -->
**Proof: kernel and image of the $p$-th power map.**

*Idea.* In an abelian group $x \mapsto x^p$ is a homomorphism. Its kernel is $\Omega_1(A)$ and its image is $A^p$, and the first isomorphism theorem compares their orders.

Let $\varphi(x) = x^p$. Since $A$ is abelian, $(xy)^p = x^p y^p$, so $\varphi$ is a homomorphism from $A$ to $A$ ([[grp.homs.homomorphism]]); its kernel is $\Omega_1(A)$ and its image is $A^p$, so both are subgroups.

*Part 1.* Let $\alpha$ be an automorphism of $A$. Then $\alpha(x)^p = \alpha(x^p)$. So $x^p = e$ implies $\alpha(x)^p = e$, giving $\alpha(\Omega_1(A)) \subseteq \Omega_1(A)$; and $\alpha(x^p) = \alpha(x)^p \in A^p$, giving $\alpha(A^p) \subseteq A^p$. In each case the two sides have the same finite size, as $\alpha$ is one-to-one, so they are equal. Both subgroups are characteristic ([[grp.homs.characteristic-subgroup]]).

*Part 2.* $\Omega_1(A)$ is abelian and its elements satisfy $x^p = e$. The quotient $A/A^p$ ([[grp.cosets.quotient-group]]) is abelian, and $(x A^p)^p = x^p A^p = A^p$, its identity.

*Part 3.* By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $A/\Omega_1(A) \cong A^p$, so $|A^p| = |A| / |\Omega_1(A)|$, and $|A/A^p| = |A| / |A^p| = |\Omega_1(A)|$.

*Part 4.* In a direct product $x^p$ is computed coordinate by coordinate, so $\Omega_1(A)$ is the product of the groups $\Omega_1(C_{p^{a_i}})$. In a cyclic group $\langle g \rangle$ of order $p^a$ with $a \ge 1$, $(g^j)^p = e$ exactly when $p^a$ divides $jp$, that is, when $p^{a-1}$ divides $j$; there are $p$ such $j$ with $0 \le j < p^a$. So $|\Omega_1(A)| = p^d$.

*Part 5.* $A$ is elementary abelian exactly when $x^p = e$ for all $x$, which says $\Omega_1(A) = A$, and also says that every $p$-th power is $e$, that is, $A^p = \lbrace e \rbrace$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.first-isomorphism]], [[grp.homs.characteristic-subgroup]], [[grp.cosets.quotient-group]], [[grp.products.direct-product]].
*Packaging.* Direct.

The lesson gives one proof of this theorem; the idea, that the $p$-th power map is a homomorphism, is the only one used. It fails in non-abelian groups, where $(xy)^p$ need not be $x^p y^p$ ([[grp.pgroups.false-p-th-power-map-homomorphism]]).

<!-- unit: kind=proof id=grp.pgroups.linear-code-distance-is-weight.proof-translate-by-a-codeword of=grp.pgroups.linear-code-distance-is-weight check=attacked -->
**Proof: translate by a codeword.**

*Idea.* The distance between two codewords is the weight of their sum, which is again a codeword.

For codewords $u \ne v$, $d(u, v) = \operatorname{wt}(u + v)$ ([[grp.zoo.binary-words-hamming-weight]], part 2), and $u + v$ is a codeword because $C$ is a subgroup; it is not $0$, because $u + v = 0$ means $u = -v = v$. So every distance between different codewords is the weight of a non-zero codeword. Conversely, for a non-zero codeword $c$, $\operatorname{wt}(c) = d(c, 0)$, and $0 \in C$. So the two sets of numbers are equal, and so are their least elements. $\blacksquare$

*Uses.* [[grp.zoo.binary-words-hamming-weight]], [[grp.pgroups.linear-code]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.hamming-code.proof-syndrome-homomorphism of=grp.pgroups.hamming-code check=attacked -->
**Proof: the syndrome map is a homomorphism onto $\mathbb{F}_2^r$.**

*Idea.* The code is the kernel of a homomorphism onto $\mathbb{F}_2^r$, so it has $2^n / 2^r$ elements. The syndrome of the word with a single $1$ in position $i$ is column $i$ of $M_r$, the number $i$ in binary; the columns are non-zero and different, which gives distance $3$ and the decoding rule.

Write $\varepsilon_i$ for the word with a single $1$, in position $i$; so $s(\varepsilon_i)$ is column $i$ of $M_r$, which is $i$ written in binary.

*Part 1.* Matrix multiplication distributes over addition, so $s(u + v) = M_r u + M_r v = s(u) + s(v)$ and $s$ is a homomorphism. Its kernel $H_r$ is a subgroup, so it is a linear code (it has at least the two words found in part 2). The columns in positions $1, 2, 4, \dots, 2^{r-1}$ are the binary expansions of the powers of $2$, which are the standard basis vectors of $\mathbb{F}_2^r$; so the image of $s$, a subgroup, contains a basis and is all of $\mathbb{F}_2^r$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $\mathbb{F}_2^n / H_r \cong \mathbb{F}_2^r$, so $|H_r| = 2^n / 2^r = 2^{n - r}$, and $n - r = 2^r - r - 1$.

*Part 2.* By [[grp.pgroups.linear-code-distance-is-weight]], $d(H_r)$ is the least weight of a non-zero codeword. A word of weight $1$ is some $\varepsilon_i$, and $s(\varepsilon_i) \ne 0$ because $i \ge 1$. A word of weight $2$ is $\varepsilon_i + \varepsilon_j$ with $i \ne j$, and $s(\varepsilon_i + \varepsilon_j)$ is the sum of columns $i$ and $j$, which is $0$ only if the columns are equal; different numbers have different binary expansions, so it is not $0$. Since $r \ge 2$ we have $n \ge 3$, and

$$s(\varepsilon_1 + \varepsilon_2 + \varepsilon_3) = (0, \dots, 0, 1) + (0, \dots, 1, 0) + (0, \dots, 1, 1) = 0 ,$$

so $\varepsilon_1 + \varepsilon_2 + \varepsilon_3$ is a codeword of weight $3$. Hence $d(H_r) = 3$.

*Part 3.* $v \in H_r$ exactly when $s(v) = 0$, by definition. If $v = c + \varepsilon_i$ with $c \in H_r$, then $s(v) = s(c) + s(\varepsilon_i) = 0 + s(\varepsilon_i)$, which is $i$ in binary; and $v + \varepsilon_i = c$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]], [[grp.homs.first-isomorphism]], [[grp.pgroups.linear-code-distance-is-weight]], [[grp.pgroups.elementary-abelian]].
*Packaging.* Direct.

The fibres of $s$ are the cosets of $H_r$. The coset $s^{-1}(t)$ for $t \ne 0$ does not contain $0$, and it contains exactly one word of weight $1$, namely $\varepsilon_i$ with $i$ the number whose binary expansion is $t$; so $\varepsilon_i$ is the word of least weight in the coset. For a received word $v$ with $s(v) = t$, the decoding rule replaces $v$ by $v + \varepsilon_i$, which lies in $H_r$ (not in the coset of $v$) and is the codeword nearest to $v$: it is at distance $1$ from $v$, and two codewords at distance at most $1$ from $v$ would be at distance at most $2$ from each other, against part 2. Exercise 17 turns this into the statement that $H_r$ is perfect.

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-small-elementary-abelian-counts check=attacked,script -->
**Example (subgroup counts in $V_4$, $C_3 \times C_3$ and $C_2^3$).** By [[grp.pgroups.elementary-abelian-subgroup-count]]:

- $V_4 = C_2^2$: one subgroup of order $1$, $(2^2 - 1)/(2 - 1) = 3$ of order $2$, one of order $4$.
- $C_3^2$: one of order $1$, $(3^2 - 1)/(3 - 1) = 4$ of order $3$, one of order $9$.
- $C_2^3$: orders $1, 2, 4, 8$ occur $1, 7, 7, 1$ times; for order $4$ the formula gives $\frac{(2^3 - 1)(2^2 - 1)}{(2^2 - 1)(2 - 1)} = 7$.

Each count is $1$ modulo $p$: $3$ and $7$ are odd, and $4 \equiv 1 \pmod 3$. In $C_2^3$, each subgroup of order $4$ is $\lbrace 0, u, v, u + v \rbrace$ and contains three of order $2$, and each subgroup $\lbrace 0, u \rbrace$ of order $2$ lies in three of order $4$ (one for each of the three lines of the plane $\mathbb{F}_2^3 / \langle u \rangle$, by the correspondence theorem, [[grp.homs.correspondence]]). Seven points, seven lines, three points on each line and three lines through each point: this is the Fano plane ([[grp.linear.fano-plane]]).

<!-- unit: kind=example id=grp.pgroups.eg-gl-over-f2 check=attacked,script -->
**Example ($\operatorname{Aut}(V_4) \cong S_3$ and $|\operatorname{Aut}(C_2^3)| = 168$).** By [[grp.pgroups.elementary-abelian-automorphisms]], $\operatorname{Aut}(V_4) \cong GL_2(\mathbb{F}_2)$, of order $(4 - 1)(4 - 2) = 6$. It permutes the three non-zero vectors; only the identity fixes all three, since they contain a basis; so it embeds in the group of permutations of three objects, which also has order $6$. Hence $\operatorname{Aut}(V_4) \cong S_3$, as [[grp.zoo.v4-automorphisms]] found by hand.

$\operatorname{Aut}(C_2^3) \cong GL_3(\mathbb{F}_2)$ has order $(8 - 1)(8 - 2)(8 - 4) = 168$. It acts faithfully on the seven non-zero vectors, but $168 < 7! = 5040$: a permutation of the non-zero vectors is an automorphism only if it maps each triple $\lbrace u, v, u + v \rbrace$ to a triple of the same kind, that is, preserves the lines of the Fano plane of the previous example ([[grp.linear.fano-plane]]).

<!-- unit: kind=example id=grp.pgroups.eg-c4-times-c2-not-elementary check=attacked,script -->
**Non-example ($C_4 \times C_2$).** Let $A = C_4 \times C_2$, written additively as pairs $(a, b)$ with $a$ modulo $4$ and $b$ modulo $2$. It is an abelian $2$-group, but $(1, 0)$ has order $4$, so it is not elementary abelian, and both conclusions of [[grp.pgroups.elementary-abelian-complements]] fail.

*A subgroup without a complement.* Let $W = \lbrace (0,0), (2,0) \rbrace$. A complement would have order $4$ and not contain $(2, 0)$. The elements of order $4$ are $(1,0), (3,0), (1,1), (3,1)$, and those of order $2$ are $(2,0), (0,1), (2,1)$. A subgroup of order $4$ is either cyclic, generated by an element of order $4$, or consists of $0$ and three elements of order $2$. So there are exactly three:

$$\langle (1,0) \rangle = \lbrace (0,0), (1,0), (2,0), (3,0) \rbrace, \quad \langle (1,1) \rangle = \lbrace (0,0), (1,1), (2,0), (3,1) \rbrace, \quad \lbrace (0,0), (2,0), (0,1), (2,1) \rbrace ,$$

and each contains $(2, 0)$. So $W$ has no complement. Proof B of the theorem on complements breaks at the two steps that use $py = 0$: $U = \langle (0,1) \rangle$ meets $W$ in $0$, and $y = (1, 0)$ lies outside $W + U$. The set $\lbrace u + by : u \in U,\ 0 \le b < 2 \rbrace = \lbrace (0,0), (0,1), (1,0), (1,1) \rbrace$ is not a subgroup, as $(1,0) + (1,0) = (2,0)$ is not in it; the subgroup $U + \langle y \rangle$ is all of $A$, and it meets $W$ in $(2, 0) = 0 + 2y$, from which $y$ cannot be recovered, since $2$ is not invertible modulo the order $4$ of $y$.

*A characteristic subgroup of order $2$.* $W = 2A = \lbrace 2x : x \in A \rbrace$, and every automorphism $\alpha$ satisfies $\alpha(2x) = 2\alpha(x)$, so $\alpha(W) \subseteq W$, and $W$ is characteristic. The automorphism group has $8$ elements, and the characteristic subgroups are $\lbrace 0 \rbrace$, $W$, $\Omega_1(A) = \lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$ and $A$. The other two subgroups of order $2$ are not characteristic: the automorphism $(a, b) \mapsto (a + 2b, b)$ swaps $(0,1)$ and $(2,1)$. Each of them has two complements, $\langle (1,0) \rangle$ and $\langle (1,1) \rangle$.

<!-- unit: kind=example id=grp.pgroups.eg-omega-and-p-th-powers check=attacked,script -->
**Example ($\Omega_1$ and $p$-th powers).** Written additively, $\Omega_1(A) = \lbrace x : px = 0 \rbrace$ and $A^p = pA$.

- $A = C_4 \times C_2$: $\Omega_1(A) = \lbrace (0,0), (2,0), (0,1), (2,1) \rbrace$ of order $4$; $2A = \lbrace (0,0), (2,0) \rbrace$ of order $2$; $|A / 2A| = 8/2 = 4 = |\Omega_1(A)|$. Two cyclic factors, and $|\Omega_1(A)| = 2^2$.
- $A = C_9 \times C_3$: $\Omega_1(A) = \lbrace (a, b) : a \in \lbrace 0, 3, 6 \rbrace \rbrace$ of order $9$; $3A = \lbrace (0,0), (3,0), (6,0) \rbrace$ of order $3$; $|A / 3A| = 27/3 = 9$.
- $A = C_8$: $\Omega_1(A) = \lbrace 0, 4 \rbrace$ of order $2$; $2A = \lbrace 0, 2, 4, 6 \rbrace$ of order $4$; $|A/2A| = 2$.

In each case $|\Omega_1(A)| = |A/A^p|$, as part 3 of [[grp.pgroups.omega-and-p-th-powers]] says, although $\Omega_1(A)$ and $A^p$ are different subgroups of different orders.

<!-- unit: kind=example id=grp.pgroups.eg-hamming-code-h3 check=attacked,script -->
**Example (the Hamming code $H_3$, worked in full).** The check matrix is

$$M_3 = \begin{pmatrix} 0 & 0 & 0 & 1 & 1 & 1 & 1 \\ 0 & 1 & 1 & 0 & 0 & 1 & 1 \\ 1 & 0 & 1 & 0 & 1 & 0 & 1 \end{pmatrix},$$

column $k$ being $k$ in binary. Write a word as $x_1 x_2 \dots x_7$.

*Encoding.* The columns in positions $1, 2, 4$ are the three standard basis vectors of $\mathbb{F}_2^3$, and each of the three rows of $M_3$ has its $1$s in exactly one of these positions together with some of the positions $3, 5, 6, 7$. So the letters $x_3, x_5, x_6, x_7$ can be chosen freely, and then $s(x) = 0$ fixes the other three:

$$x_1 = x_3 + x_5 + x_7, \qquad x_2 = x_3 + x_6 + x_7, \qquad x_4 = x_5 + x_6 + x_7$$

(from the third, second and first rows). This gives $2^4 = 16$ codewords, as part 1 of [[grp.pgroups.hamming-code]] predicts, and a way to send four letters of message in seven. For the message $x_3 x_5 x_6 x_7 = 1011$: $x_1 = 1 + 0 + 1 = 0$, $x_2 = 1 + 1 + 1 = 1$, $x_4 = 0 + 1 + 1 = 0$, so the codeword is

$$c = 0110011 .$$

As a check, the letters $1$ of $c$ sit in positions $2, 3, 6, 7$, and $010 + 011 + 110 + 111 = 000$.

*One error.* Suppose the letter in position $5$ is changed in transmission, so that $v = 0110111$ is received. The products of the rows of $M_3$ with $v$ count the $1$s of $v$ in positions $4$–$7$, in positions $2, 3, 6, 7$ and in positions $1, 3, 5, 7$: they are $3$, $4$ and $3$. Modulo $2$,

$$s(v) = (1, 0, 1) ,$$

which is $5$ in binary. The receiver changes the letter in position $5$ and gets $0110011 = c$, and reads the message $1011$ from positions $3, 5, 6, 7$.

<!-- unit: kind=false-statement id=grp.pgroups.false-exponent-p-abelian check=attacked,script -->
**False: "a group in which $x^p = e$ for every $x$ is abelian."**

*Why it is tempting.* For $p = 2$ it is true ([[grp.foundations.exponent-two-abelian]]), and the definition of an elementary abelian group seems to say "abelian" twice.

*Witness.* $p = 3$ and the Heisenberg group of order $27$ ([[grp.zoo.heisenberg-p]]): the triples $(a, b, c)$ over $\mathbb{F}_3$ with

$$(a, b, c)(a', b', c') = (a + a',\ b + b',\ c + c' + a b') ,$$

which is the product of the matrices with rows $(1, a, c)$, $(0, 1, b)$, $(0, 0, 1)$. Then $(a,b,c)^2 = (2a, 2b, 2c + ab)$ and $(a,b,c)^3 = (3a, 3b, 3c + ab + 2ab) = (0, 0, 0)$ modulo $3$. But $(1,0,0)(0,1,0) = (1,1,1)$ and $(0,1,0)(1,0,0) = (1,1,0)$.

No smaller witness exists for any prime. A group in which $x^p = e$ for all $x$ has no element of prime order $q \ne p$, so by Cauchy's theorem ([[grp.actions.cauchy]]) its order is a power of $p$. Groups of order $1$, $p$ and $p^2$ are abelian ([[grp.pgroups.order-p-squared]]). So a witness has order at least $p^3$, and $p = 2$ is excluded; the least possible order is $27$, and it is attained. The same false statement, with the same witness for every odd $p$, is [[grp.zoo.false-exponent-p-implies-abelian]].

*Where the argument fails.* The proof for $p = 2$ writes $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$, using that every element is its own inverse. For $p = 3$ the inverse of $x$ is $x^2$, not $x$. For $p = 2$ the same triples, taken modulo $2$, give a group with $(1,1,0)^2 = (0,0,1) \ne e$, so the construction yields no witness there.

<!-- unit: kind=false-statement id=grp.pgroups.false-automorphisms-preserve-factors check=attacked,script -->
**False: "every automorphism of $C_p \times C_p$ is a pair of automorphisms of the factors", that is, of the form $(x, y) \mapsto (\alpha_1(x), \alpha_2(y))$.**

*Why it is tempting.* The group is built from its two factors, and homomorphisms *into* a product are exactly pairs of homomorphisms into the factors.

*Witness.* In $V_4 = \mathbb{F}_2^2$, the map $(x, y) \mapsto (x, x + y)$ (multiplicatively, $(x, y) \mapsto (x, xy)$). It is linear, so a homomorphism, and it is its own inverse, since $(x, x + (x + y)) = (x, y)$. It sends $(1, 0)$ to $(1, 1)$, outside the first factor. In general the pairs give $(p - 1)^2$ automorphisms, the diagonal matrices, out of $(p^2 - 1)(p^2 - p)$: $1$ out of $6$ for $p = 2$, $4$ out of $48$ for $p = 3$.

*Where the argument fails.* A map *out of* a product is a pair of maps out of the factors, but each of them goes into the whole product; nothing forces the factor $C_p \times \lbrace 0 \rbrace$ to be mapped into itself.

<!-- unit: kind=false-statement id=grp.pgroups.false-subgroups-of-product-are-products check=attacked,script -->
**False: "every subgroup of $C_p \times C_p$ is $H_1 \times H_2$ with $H_i \le C_p$."**

*Why it is tempting.* For groups of coprime orders it is true, and the products $H_1 \times H_2$ are the subgroups one writes down first.

*Witness.* The diagonal $\lbrace (0,0), (1,1) \rbrace$ of $V_4$. In general $C_p \times C_p$ has $1 + (p + 1) + 1 = p + 3$ subgroups and only $4$ products; the $p - 1$ lines $\lbrace (a, ca) : a \in \mathbb{F}_p \rbrace$ with $c \ne 0$ are not products.

*Where the argument fails.* A product $H_1 \times H_2$ is determined by its projections to the factors. The diagonal projects onto each factor but meets each factor only in $0$. Goursat's lemma describes all subgroups of a product ([[grp.products.goursat]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-characteristic-line check=attacked,script -->
**False: "for $n \ge 2$, $C_p^n$ has a characteristic subgroup of order $p$."**

*Why it is tempting.* A $p$-group has normal subgroups of every order, and canonical subgroups (the centre, $\Omega_1$, the $p$-th powers) are characteristic; in $C_4 \times C_2$ the $p$-th powers give one of order $2$.

*Witness.* $V_4$: its automorphism group $S_3$ permutes the three subgroups of order $2$ transitively ([[grp.pgroups.eg-gl-over-f2]]). In general part 2 of [[grp.pgroups.elementary-abelian-complements]] rules out every subgroup other than $0$ and $E$. This is the elementary abelian case of [[grp.pgroups.false-characteristic-subgroup-of-every-order]].

*Where the argument fails.* For an elementary abelian group every canonical construction gives $0$ or the whole group: $Z(E) = \Omega_1(E) = E$ and $E^p = 0$.

<!-- unit: kind=false-statement id=grp.pgroups.false-omega-and-quotient-same-order-infinite check=attacked -->
**False: "in every abelian $p$-group $A$, $\Omega_1(A)$ and $A/A^p$ have the same order"** (finiteness dropped from [[grp.pgroups.omega-and-p-th-powers]]).

*Why it is tempting.* The first isomorphism theorem $A/\Omega_1(A) \cong A^p$ holds for every abelian group.

*Witness.* The group $A$ of complex roots of unity of order a power of $p$ ([[grp.zoo.q-and-q-mod-z]]), an abelian group in which every element has $p$-power order. $\Omega_1(A)$ is the group of $p$-th roots of unity, of order $p$. Every $\zeta \in A$ is a $p$-th power: if $\zeta = e^{2\pi i m / p^k}$, then $\eta = e^{2\pi i m / p^{k+1}}$ lies in $A$ and $\eta^p = \zeta$. So $A^p = A$ and $A/A^p$ is trivial.

*Where the argument fails.* In part 3 of the proof, at $|A^p| = |A| / |\Omega_1(A)|$: here $A/\Omega_1(A) \cong A^p = A$ is infinite, and the division of orders means nothing.

<!-- unit: kind=false-statement id=grp.pgroups.false-hamming-corrects-two-errors check=attacked,script -->
**False: "the Hamming code $H_3$ corrects two errors": if at most two letters of a codeword are changed, the decoding rule of [[grp.pgroups.hamming-code]] returns the codeword.**

As in [[grp.pgroups.linear-code]], $\varepsilon_i$ is the word with a single $1$, in position $i$.

*Why it is tempting.* The rule corrects every single error, and two errors give a non-zero syndrome, so the receiver knows something went wrong.

*Witness.* Send $0000000$ and change the letters in positions $1$ and $2$: $v = 1100000$. Then $s(v) = 001 + 010 = 011$, which is $3$ in binary, and the rule changes the letter in position $3$, giving $1110000$. That is a codeword ($001 + 010 + 011 = 000$), but not the one sent. It always goes this way: for any codeword $c$ and positions $i \ne j$, the syndrome is the binary sum $k$ of $i$ and $j$, which is neither $0$ nor $i$ nor $j$; the rule returns $c + \varepsilon_i + \varepsilon_j + \varepsilon_k$, a codeword at distance $3$ from $c$.

*Where the argument fails.* To correct $t$ errors the balls of radius $t$ about the codewords must be disjoint, which needs minimum distance at least $2t + 1$. With minimum distance $3$ only $t = 1$ is possible; and since $H_3$ is perfect (Exercise 17), every word with two errors already lies in the ball of radius $1$ about some other codeword.

## Exercises

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each of $C_2^3$, $C_2^4$, $C_3^2$ and $C_3^3$, find the number of subgroups of each order, and check that each number is congruent to $1$ modulo $p$.

<details>
<summary>Solution</summary>

**Answer.** $C_2^3$: $1, 7, 7, 1$ subgroups of orders $1, 2, 4, 8$. $C_2^4$: $1, 15, 35, 15, 1$ of orders $1, 2, 4, 8, 16$. $C_3^2$: $1, 4, 1$ of orders $1, 3, 9$. $C_3^3$: $1, 13, 13, 1$ of orders $1, 3, 9, 27$.

By [[grp.pgroups.elementary-abelian-subgroup-count]] the number of order $p^k$ is $\prod_{i<k} (p^{n-i} - 1)/(p^{k-i} - 1)$.

- $C_2^4$: $k = 1$: $15/1 = 15$; $k = 2$: $\frac{15 \cdot 7}{3 \cdot 1} = 35$; $k = 3$: $\frac{15 \cdot 7 \cdot 3}{7 \cdot 3 \cdot 1} = 15$.
- $C_2^3$: $k = 1$: $7$; $k = 2$: $\frac{7 \cdot 3}{3 \cdot 1} = 7$.
- $C_3^2$: $k = 1$: $8/2 = 4$.
- $C_3^3$: $k = 1$: $26/2 = 13$; $k = 2$: $\frac{26 \cdot 8}{8 \cdot 2} = 13$.

The numbers for $p = 2$ are odd; $4$ and $13$ are $1$ modulo $3$. In total $C_2^4$ has $67$ subgroups and $C_3^3$ has $28$.

**Techniques.** None from the registry. The solution substitutes in the formula.

**Where else.** The same numbers count the subspaces of $\mathbb{F}_p^n$ ([[grp.linear.counting-subspaces]]); the congruence for every $p$-group is [[grp.pgroups.counting-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** (a) Find $|GL_2(\mathbb{F}_p)|$ by counting the possible columns, and evaluate it for $p = 2, 3, 5$. (b) Find $|GL_3(\mathbb{F}_2)|$. (c) Show that $GL_2(\mathbb{F}_2) \cong S_3$. (d) Show that for $n \ge 2$ the group $\operatorname{Aut}(C_p^n)$ is not abelian, and find its centre.

<details>
<summary>Solution</summary>

**Answer.** (a) $(p^2 - 1)(p^2 - p) = p(p - 1)^2 (p + 1)$: $6$, $48$, $480$. (b) $168$. (d) The centre consists of the $p - 1$ scalar matrices $cI$, $c \ne 0$; for $p = 2$ it is trivial.

(a) A $2 \times 2$ matrix is invertible exactly when its columns form a basis. The first column is any of the $p^2 - 1$ non-zero vectors, the second any of the $p^2 - p$ vectors off the line spanned by the first. For $p = 2, 3, 5$: $3 \cdot 2 = 6$, $8 \cdot 6 = 48$, $24 \cdot 20 = 480$.

(b) Columns in turn: $8 - 1 = 7$, then $8 - 2 = 6$ off a line, then $8 - 4 = 4$ off a plane: $168$.

(c) $GL_2(\mathbb{F}_2)$ permutes the three non-zero vectors of $\mathbb{F}_2^2$, which over $\mathbb{F}_2$ are the same as the three lines. A matrix fixing all three fixes $e_1$ and $e_2$, so it is $I$: the action is faithful and gives an injective homomorphism to $S_3$. Both groups have order $6$, so it is an isomorphism.

(d) By [[grp.pgroups.elementary-abelian-automorphisms]], $\operatorname{Aut}(C_p^n) \cong GL_n(\mathbb{F}_p)$. Write $E_{ij}$ for the matrix with a single $1$ in row $i$, column $j$, and $X_{ij} = I + E_{ij}$ for $i \ne j$, which is invertible. In the top left $2 \times 2$ corner, $X_{12} X_{21}$ has rows $(2, 1), (1, 1)$ and $X_{21} X_{12}$ has rows $(1, 1), (1, 2)$; these differ in every prime characteristic (the top left entries are $2$ and $1$), so the group is not abelian. Now let $z$ commute with every $X_{ij}$; then $z E_{ij} = E_{ij} z$. The matrix $z E_{ij}$ has column $j$ equal to column $i$ of $z$ and zeros elsewhere; $E_{ij} z$ has row $i$ equal to row $j$ of $z$ and zeros elsewhere. Comparing column $j$: $z_{ki} = 0$ for $k \ne i$, and $z_{ii} = z_{jj}$. As $i \ne j$ range over all pairs, $z$ is diagonal with equal diagonal entries, $z = cI$ with $c \ne 0$; and scalar matrices commute with everything. This agrees with [[grp.linear.centre-of-gl]]. So $Z(\operatorname{Aut}(C_p^n))$ has order $p - 1$, and is trivial when $p = 2$.

**Techniques.** [[tech.count-by-successive-choices]] in (a) and (b); [[tech.act-on-lines]] and [[tech.identify-by-a-faithful-action-and-order]] in (c).

**Where else.** The order of $GL_n$ over any finite field is [[grp.linear.order-of-gl]]; the action on lines gives the exceptional isomorphisms of small linear groups ([[grp.linear.exceptional-isomorphisms]]); the automorphisms of $V_4$ as permutations are [[grp.zoo.v4-automorphisms]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** For $A = C_8 \times C_2 \times C_2$, $A = C_4 \times C_4$ and $A = C_9 \times C_9 \times C_3$, written additively, find $\Omega_1(A)$ and $pA$ (with $p = 2, 2, 3$) and their orders, and check that $|\Omega_1(A)| = |A/pA|$.

<details>
<summary>Solution</summary>

**Answer.**

- $C_8 \times C_2 \times C_2$: $\Omega_1 = \lbrace (a, b, c) : a \in \lbrace 0, 4 \rbrace \rbrace$, order $8$; $2A = \lbrace (a, 0, 0) : a \in \lbrace 0, 2, 4, 6 \rbrace \rbrace$, order $4$; $|A/2A| = 32/4 = 8$.
- $C_4 \times C_4$: $\Omega_1 = 2A = \lbrace (a, b) : a, b \in \lbrace 0, 2 \rbrace \rbrace$, order $4$; $|A/2A| = 16/4 = 4$.
- $C_9 \times C_9 \times C_3$: $\Omega_1 = \lbrace (a, b, c) : a, b \in \lbrace 0, 3, 6 \rbrace \rbrace$, order $27$; $3A = \lbrace (a, b, 0) : a, b \in \lbrace 0, 3, 6 \rbrace \rbrace$, order $9$; $|A/3A| = 243/9 = 27$.

Both subgroups are computed coordinate by coordinate. In $C_m$ with $m = p^a$, $px = 0$ exactly when $x$ is a multiple of $p^{a-1}$, and the multiples $px$ are the multiples of $p$, a subgroup of order $p^{a-1}$; in $C_p$, every $x$ satisfies $px = 0$ and $pC_p = 0$. Multiplying the orders gives the list. In each case $|\Omega_1(A)| = p^d$ with $d$ the number of cyclic factors ($3$, $2$, $3$), as part 4 of [[grp.pgroups.omega-and-p-th-powers]] says. In $C_4 \times C_4$ the two subgroups coincide.

**Techniques.** None from the registry. The solution computes coordinate by coordinate.

**Where else.** For a finite abelian $p$-group, $A/pA$ is the Frattini quotient ([[grp.pgroups.frattini-of-p-group]]), and its dimension $d$ is the least number of generators ([[grp.pgroups.rank-of-p-group]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.04 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 4.** (a) The lines below, in the right order, prove that a group $G$ in which $g^2 = e$ for every $g$ is abelian. Two of them do not belong. Give the order.

> (P) Since $x$ and $y$ were arbitrary, $G$ is abelian.
> (Q) Let $x, y \in G$. Then $xy \in G$, so $(xy)^2 = e$ as well as $x^2 = y^2 = e$.
> (R) Since $|G|$ is a power of $2$, the centre of $G$ is not trivial, so some $z \ne e$ commutes with every element.
> (S) Hence $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$.
> (T) Squaring both sides of $xy = yx$ gives $(xy)^2 = (yx)^2$.
> (U) So each of $x$, $y$, $xy$ is its own inverse: from $g^2 = e$, multiplying by $g^{-1}$ gives $g = g^{-1}$.

(b) If $2$ is replaced by $3$ throughout, which is the first line in your order that no longer holds?

<details>
<summary>Solution</summary>

**Answer.** (a) Q, U, S, P; R and T do not belong. (b) U.

(a) Q introduces $x$ and $y$; U uses them, and needs $(xy)^2 = e$ from Q; S uses U three times, for $xy$, then for $x$ and $y$, with the rule for the inverse of a product; P concludes. Line R assumes $G$ is finite of order a power of $2$, which is not given (and would only give one central element); line T derives nothing new.

(b) Line U. Line Q still holds with $3$ in place of $2$. In U, if $g^3 = e$, then $g^{-1} = g^2$, which need not be $g$. The later lines S and P, which rest on U, fail as well, and no rearrangement saves the argument: the Heisenberg group of order $27$ satisfies $g^3 = e$ and is not abelian ([[grp.pgroups.false-exponent-p-abelian]]).

**Techniques.** None from the registry. The proof unwinds the definition of the inverse.

**Where else.** The statement is [[grp.foundations.exponent-two-abelian]]; it makes the word "abelian" redundant in the definition of an elementary abelian $2$-group ([[grp.zoo.elementary-abelian]]).

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.05 form=prove marking=judged level=1 check=attacked -->
**Exercise 5.** (a) Let $A$ be an abelian group, written additively, carrying a vector space structure over $\mathbb{F}_p$ whose addition is the group operation. Prove that $px = 0$ for every $x \in A$, so that $A$ is elementary abelian. (b) Deduce that the additive group of $\mathbb{Z}/p^2$ carries no such structure. (c) Prove that a field with finitely many elements has a prime power number of elements.

<details>
<summary>Solution</summary>

(a) By distributivity over the sum of scalars, $px = x + \cdots + x = (\bar 1 + \cdots + \bar 1) \cdot x = \bar p \cdot x = \bar 0 \cdot x$, and $\bar 0 \cdot x = 0$ since $\bar 0 \cdot x = (\bar 0 + \bar 0) \cdot x = \bar 0 \cdot x + \bar 0 \cdot x$. So $A$ is abelian with every element of order dividing $p$.

(b) In $\mathbb{Z}/p^2$, $p \cdot 1 = p \ne 0$, so by (a) no such structure exists, although the group is an abelian $p$-group.

(c) Let $F$ be a finite field. The multiples $1, 1 + 1, 1 + 1 + 1, \dots$ cannot all be different, so $m \cdot 1 = 0$ for some least $m \ge 2$. If $m = ab$ with $1 < a, b < m$, then $(a \cdot 1)(b \cdot 1) = 0$ with both factors non-zero, impossible in a field; so $m = p$ is prime. Then $px = (p \cdot 1)x = 0$ for every $x \in F$, so the additive group of $F$ is elementary abelian, and by [[grp.pgroups.elementary-abelian-classification]] it has order $p^n$.

**Techniques.** [[tech.do-linear-algebra-over-fp]] in (c): the additive group of $F$ is read as a vector space over $\mathbb{F}_p$, and its order is $p$ to the dimension.

**Where else.** The same move gives the order of $G/\Phi(G)$ in [[grp.pgroups.burnside-basis]] and the count of subgroups in [[grp.pgroups.elementary-abelian-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** True or false? Give a proof or a witness for each.

(a) Every abelian $p$-group is a vector space over $\mathbb{F}_p$, with its operation as addition.
(b) $C_4 \times C_2$ has a subgroup with no complement.
(c) Every subgroup and every quotient of an elementary abelian $p$-group is elementary abelian.
(d) If $N$ is a normal subgroup of $G$ and both $N$ and $G/N$ are elementary abelian $p$-groups, then $G$ is elementary abelian.
(e) The direct product of two elementary abelian $p$-groups is elementary abelian.
(f) Two finite elementary abelian groups of the same order are isomorphic.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False. (e) True. (f) True.

(a) $C_4 = \mathbb{Z}/4$ is an abelian $2$-group with $2 \cdot 1 \ne 0$; by Exercise 5(a) it carries no such structure.

(b) $\lbrace (0,0), (2,0) \rbrace$: all three subgroups of order $4$ contain $(2, 0)$ ([[grp.pgroups.eg-c4-times-c2-not-elementary]]).

(c) A subgroup of an abelian group with $x^p = e$ for all $x$ is abelian with the same property. A quotient $E/W$ is abelian and $(xW)^p = x^p W = W$.

(d) $G = C_4$ and $N = \lbrace 0, 2 \rbrace$: $N \cong C_2$ and $G/N \cong C_2$, but $C_4$ has an element of order $4$.

(e) In $E_1 \times E_2$, $(x, y)^p = (x^p, y^p) = (e, e)$, and a product of abelian groups is abelian.

(f) An elementary abelian $p$-group of order $p^n$ is isomorphic to $C_p^n$ ([[grp.pgroups.elementary-abelian-classification]]), and the order $p^n$ determines both $p$ and $n$ when $n \ge 1$ (for order $1$ both groups are trivial).

**Techniques.** [[tech.search-the-small-groups-first]] for (a), (b) and (d): $C_4$ is the smallest abelian $2$-group that is not elementary abelian, and $C_4 \times C_2$ is the smallest non-cyclic one.

**Where else.** In (d) an extension of $C_2$ by $C_2$ can be $C_4$: extensions are studied in [[grp.products.complement]]. Part (c) is used for the Frattini quotient in [[grp.pgroups.frattini-of-p-group]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Prove that $C_p^n$ has as many subgroups of order $p^k$ as of order $p^{n-k}$, in two ways: (a) from a formula for the count; (b) by a bijection that reverses inclusion.

<details>
<summary>Solution</summary>

(a) In Proof B of [[grp.pgroups.elementary-abelian-subgroup-count]] the number of subgroups of order $p^k$ is

$$\frac{|GL_n(\mathbb{F}_p)|}{|GL_k(\mathbb{F}_p)| \, |GL_{n-k}(\mathbb{F}_p)| \, p^{k(n-k)}} ,$$

which does not change when $k$ and $n - k$ are exchanged.

(b) For a subspace $W$ of $\mathbb{F}_p^n$ let $W^\perp = \lbrace v : v \cdot w = 0 \text{ for all } w \in W \rbrace$, where $v \cdot w = \sum v_i w_i$. It is a subspace. If $w_1, \dots, w_k$ is a basis of $W$, then $W^\perp$ is the kernel of the linear map $v \mapsto (v \cdot w_1, \dots, v \cdot w_k)$ from $\mathbb{F}_p^n$ to $\mathbb{F}_p^k$. That map is given by the $k \times n$ matrix with rows $w_1, \dots, w_k$; its rank is the row rank $k$, so the map is onto, and by the first isomorphism theorem $|W^\perp| = p^n / p^k$: $W^\perp$ has dimension $n - k$. Every $w \in W$ is orthogonal to every vector of $W^\perp$, so $W \subseteq (W^\perp)^\perp$, and both have dimension $n - (n - k) = k$, so they are equal. Hence $W \mapsto W^\perp$ is its own inverse, a bijection from subspaces of dimension $k$ to subspaces of dimension $n - k$; and $W \subseteq V$ implies $V^\perp \subseteq W^\perp$.

The space $W^\perp$ need not be a complement of $W$: in $\mathbb{F}_2^2$ the line $\lbrace (0,0), (1,1) \rbrace$ is its own $W^\perp$.

**Techniques.** [[tech.dualise-the-statement]]: subgroups of order $p^k$ are matched with quotients of order $p^k$, that is, subgroups of index $p^k$. [[tech.do-linear-algebra-over-fp]].

**Where else.** The hyperplanes of $G/\Phi(G)$ are counted the same way in [[grp.pgroups.maximal-subgroup-count]]; points and hyperplanes are exchanged in [[grp.linear.points-and-hyperplanes]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** How many complements does a subgroup of order $p$ have in $C_p^2$? A subgroup of order $p$ in $C_p^3$? A subgroup of order $p^2$ in $C_p^3$? Find the number of complements of a subgroup of order $p^k$ in $C_p^n$.

<details>
<summary>Solution</summary>

**Answer.** $p$, $p^2$, $p^2$; in general $p^{k(n-k)}$.

*Direct counts.* In $C_p^2$ a complement of a line $L$ is a line other than $L$: $(p + 1) - 1 = p$. In $C_p^3$ a complement of a line $L$ is a plane not containing $L$. There are $p^2 + p + 1$ planes; those containing $L$ correspond to the lines of $\mathbb{F}_p^3 / L \cong \mathbb{F}_p^2$ (correspondence theorem), and there are $p + 1$ of them; so $p^2$ planes do not contain $L$. A complement of a plane $P$ is a line not in $P$: $(p^2 + p + 1) - (p + 1) = p^2$.

*General count.* Let $W$ have dimension $k$ and fix one complement $U_0$ ([[grp.pgroups.elementary-abelian-complements]]), of dimension $n - k$. Every $x \in E$ is $w + u$ with $w \in W$, $u \in U_0$ in exactly one way; let $\pi(x) = u$, a linear map onto $U_0$ with kernel $W$. For a linear map $f : U_0 \to W$ let $U_f = \lbrace u + f(u) : u \in U_0 \rbrace$, a subspace with $p^{n-k}$ elements. If $u + f(u) \in W$ then $u \in W \cap U_0 = 0$, so $U_f \cap W = 0$, and $|W + U_f| = p^k p^{n-k} = p^n$: $U_f$ is a complement. Conversely, for a complement $U$, $\pi$ restricted to $U$ has kernel $U \cap W = 0$ and $|U| = |U_0|$, so it is a bijection $U \to U_0$; let $\sigma$ be its inverse and $f(u) = \sigma(u) - u$, which lies in $\ker \pi = W$. Then $U = U_f$, and $f$ is determined by $U$. So complements correspond to linear maps $U_0 \to W$, that is, to $k \times (n - k)$ matrices: $p^{k(n-k)}$ of them. The three direct counts are the cases $(k, n) = (1, 2), (1, 3), (2, 3)$.

**Techniques.** [[tech.do-linear-algebra-over-fp]]: a complement is the graph of a linear map.

**Where else.** The same parametrisation of complements by maps appears for complements of a normal subgroup in a semidirect product ([[grp.products.complement]]); the count $p^{k(n-k)}$ is the factor $B$ in Proof B of [[grp.pgroups.elementary-abelian-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.09 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 9.** (a) For every prime $p$, find an abelian $p$-group that is not cyclic and has a characteristic subgroup of order $p$. (b) Find an abelian $p$-group that is not elementary abelian and has no characteristic subgroup of order $p$, or show that none exists.

<details>
<summary>Solution</summary>

**Answer.** (a) $A = C_{p^2} \times C_p$, with $pA = \lbrace (pa, 0) \rbrace$ of order $p$. (b) Such groups exist; for example $C_4 \times C_4$. Any group with the stated properties is a correct answer: for instance every $C_{p^a}^m$ with $a \ge 2$ and $m \ge 2$, for every prime $p$, as shown below.

(a) Written additively, $pA = \lbrace px : x \in A \rbrace = \lbrace (pa, 0) : a \in \mathbb{Z}/p^2 \rbrace$, of order $p$. Every automorphism $\alpha$ satisfies $\alpha(px) = p \alpha(x)$, so $\alpha(pA) \subseteq pA$ and $pA$ is characteristic. The group is not cyclic: it has order $p^3$ and $p^2 x = 0$ for every $x$. For $p = 2$ this is $C_4 \times C_2$ with the subgroup $\lbrace (0,0), (2,0) \rbrace$; for $p = 3$ it is $C_9 \times C_3$, whose $108$ automorphisms all fix $\lbrace (0,0), (3,0), (6,0) \rbrace$.

(b) Let $A = C_4 \times C_4$. Every subgroup of order $2$ is generated by an element of order $2$, so it lies in $\Omega_1(A) = 2A = \lbrace 0, 2 \rbrace \times \lbrace 0, 2 \rbrace \cong V_4$, which has three subgroups of order $2$. For any invertible $2 \times 2$ matrix $g$ over $\mathbb{F}_2$, read its entries $0, 1$ as residues modulo $4$; its determinant is then odd, so it is a unit modulo $4$ and $g$ defines an automorphism of $A$. On $2A$ it acts as $g$ acts on $\mathbb{F}_2^2$, under $2x \mapsto x \bmod 2$. Since $GL_2(\mathbb{F}_2)$ permutes the three lines of $\mathbb{F}_2^2$ transitively, the automorphisms of $A$ permute the three subgroups of order $2$ transitively, and none is characteristic.

The same argument works for $A = C_{p^a}^m$, written as $(\mathbb{Z}/p^a)^m$, with $a \ge 2$ and $m \ge 2$. A subgroup of order $p$ lies in $\Omega_1(A) = p^{a-1} A$, the set of $p^{a-1} x$, which is a copy of $\mathbb{F}_p^m$ under $p^{a-1} x \mapsto x \bmod p$. An invertible $m \times m$ matrix $g$ over $\mathbb{F}_p$, with its entries read as residues modulo $p^a$, has determinant prime to $p$, so it defines an automorphism of $A$, and on $\Omega_1(A)$ it acts as $g$ acts on $\mathbb{F}_p^m$. As $GL_m(\mathbb{F}_p)$ permutes the lines of $\mathbb{F}_p^m$ transitively ([[grp.pgroups.elementary-abelian-automorphisms]], part 3), no subgroup of order $p$ of $A$ is characteristic. And $A$ is not elementary abelian, as $(1, 0, \dots, 0)$ has order $p^a$.

So characteristic subgroups of order $p$ can be missing outside the elementary abelian groups too; what an elementary abelian group of rank at least $2$ cannot have is any characteristic subgroup other than $0$ and itself ([[grp.pgroups.elementary-abelian-complements]]).

**Techniques.** [[tech.search-the-small-groups-first]]; in (b), [[tech.do-linear-algebra-over-fp]] on $\Omega_1(A)$.

**Where else.** Characteristic subgroups built as $pA$ or $\Omega_1(A)$ are passed down to normal subgroups in [[tech.pass-through-a-characteristic-subgroup]]; the false statement for $p$-groups in general is [[grp.pgroups.false-characteristic-subgroup-of-every-order]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** How many homomorphisms are there from $C_p^m$ to $C_p^n$? How many of them are onto, and how many one-to-one? Evaluate for $p = 2$, $(m, n) = (3, 2)$ and $(2, 3)$.

<details>
<summary>Solution</summary>

**Answer.** $p^{mn}$ homomorphisms. Onto: $(p^m - 1)(p^m - p) \cdots (p^m - p^{n-1})$ if $m \ge n$, and none if $m < n$. One-to-one: $(p^n - 1)(p^n - p) \cdots (p^n - p^{m-1})$ if $m \le n$, and none if $m > n$. For $p = 2$ and $(m, n) = (3, 2)$: $64$ homomorphisms, $7 \cdot 6 = 42$ onto, none one-to-one; for $(2, 3)$: $64$, none onto, $42$ one-to-one.

By [[grp.pgroups.elementary-abelian]] the homomorphisms are the linear maps, each fixed by the images of $e_1, \dots, e_m$, which can be any $m$ vectors of $\mathbb{F}_p^n$: $(p^n)^m = p^{mn}$, the $n \times m$ matrices. The map is one-to-one exactly when the $m$ image vectors (the columns) are independent; counting independent tuples by successive choices gives the product. It is onto exactly when the rank is $n$, that is, when the $n$ rows, vectors of $\mathbb{F}_p^m$, are independent (row rank equals column rank); counting the rows in turn gives $(p^m - 1) \cdots (p^m - p^{n-1})$. A one-to-one map needs $p^m \le p^n$ and an onto map $p^m \ge p^n$.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]; [[tech.count-by-successive-choices]].

**Where else.** With $m = n$ both counts give $|GL_n(\mathbb{F}_p)|$ ([[grp.pgroups.elementary-abelian-automorphisms]]); the onto maps $C_p^m \to C_p$ have kernels the hyperplanes, used in [[grp.pgroups.maximal-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.11 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 11.** Find the wrong step.

> To count the subgroups of order $p^2$ of $C_p^3$:
> (1) A subgroup of order $p^2$ is a plane, a subspace of dimension $2$ of $\mathbb{F}_p^3$.
> (2) A plane is spanned by any two independent vectors $u, v$ in it.
> (3) There are $p^3 - 1$ choices for $u \ne 0$ and $p^3 - p$ for $v$ off the line of $u$.
> (4) The pairs $(u, v)$ and $(v, u)$ span the same plane, and no other pair spans it; so each plane is counted twice.
> (5) So there are $(p^3 - 1)(p^3 - p)/2$ planes; for $p = 2$, that is $21$.

<details>
<summary>Solution</summary>

**Answer.** Step (4). A plane contains $(p^2 - 1)(p^2 - p)$ ordered pairs of independent vectors, not $2$: for $p = 2$ the plane $\lbrace 0, u, v, u + v \rbrace$ is spanned by any two of its three non-zero vectors, in either order, which is $6$ pairs. Dividing by the right number gives $\frac{(p^3 - 1)(p^3 - p)}{(p^2 - 1)(p^2 - p)} = p^2 + p + 1$, which is $7$ for $p = 2$.

The congruence modulo $p$ does not catch the error for $p = 2$, since $21$ is odd; it does for $p = 3$, where the flawed count gives $312 \equiv 0 \pmod 3$.

**Techniques.** [[tech.count-two-ways]]: the correct version counts pairs (plane, ordered basis of it).

**Where else.** Proof A of [[grp.pgroups.elementary-abelian-subgroup-count]]; the same division by the size of a fibre counts $k$-element subsets in [[grp.actions.orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $A$ be a finite abelian group. Prove that every subgroup of $A$ is a direct factor if and only if $A$ is a direct product of elementary abelian groups, one for each of some distinct primes.

<details>
<summary>Solution</summary>

Write $A$ additively. By the primary decomposition ([[grp.abelian.primary-decomposition]]), $A = A_{p_1} \times \cdots \times A_{p_t}$, where $A_{p}$ is the subgroup of elements of $p$-power order.

*If.* Suppose each $A_{p_i}$ is elementary abelian, and let $B \le A$. The elements of $B$ of $p_i$-power order form $B \cap A_{p_i}$, and the primary decomposition of $B$ gives $B = (B \cap A_{p_1}) \times \cdots \times (B \cap A_{p_t})$. By [[grp.pgroups.elementary-abelian-complements]] each $B \cap A_{p_i}$ has a complement $C_i$ in $A_{p_i}$. Let $C = C_1 \times \cdots \times C_t$. Then $B + C$ contains every $A_{p_i}$, so it is $A$. If $x \in B \cap C$, its component in $A_{p_i}$ lies in $(B \cap A_{p_i}) \cap C_i = 0$ for every $i$ (the components of an element of $B$ are multiples of it, so they lie in $B$; those of an element of $C$ lie in the $C_i$), so $x = 0$. So $A = B \times C$.

*Only if.* Suppose every subgroup is a direct factor, and suppose some $A_p$ is not elementary abelian. Then it has an element of order $p^a$ with $a \ge 2$, and a suitable multiple $x$ of it has order $p^2$. By hypothesis $\langle px \rangle$ has a complement $K$: $A = \langle px \rangle \times K$. Write $x = j px + k$ with $k \in K$. Multiplying by $p$ and using $p^2 x = 0$ gives $px = j p^2 x + pk = pk$. So $px \in \langle px \rangle \cap K = 0$, contradicting $|x| = p^2$. Hence every $A_p$ is elementary abelian.

For example, in $C_4$ the subgroup $\lbrace 0, 2 \rbrace$ has no complement, as the only subgroup of order $2$ is itself.

**Techniques.** [[tech.argue-one-prime-at-a-time]].

**Where else.** The complements of the elementary abelian parts come from [[grp.pgroups.elementary-abelian-complements]]; the failure for $C_4 \times C_2$ is [[grp.pgroups.eg-c4-times-c2-not-elementary]]; the primary decomposition is also used in [[grp.abelian.finite-structure]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be a finite group such that for any two elements $x, y \ne e$ some automorphism of $G$ sends $x$ to $y$. Prove that $G$ is elementary abelian. Conversely, show that every finite elementary abelian group has this property.

<details>
<summary>Solution</summary>

If $G = \lbrace e \rbrace$ it is elementary abelian of rank $0$. Otherwise, automorphisms preserve orders of elements, so all elements other than $e$ have the same order $m > 1$. Let $q$ be a prime dividing $m$ and $x \ne e$; then $x^{m/q}$ has order $q$, so $m = q$. Every element other than $e$ has order $q$. If a prime $\ell$ divided $|G|$, Cauchy's theorem ([[grp.actions.cauchy]]) would give an element of order $\ell$, so $\ell = q$: $G$ is a $q$-group. Its centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]), so it contains some $z \ne e$. The centre is characteristic: an automorphism maps an element commuting with everything to an element commuting with everything. For any $g \ne e$ choose an automorphism $\alpha$ with $\alpha(z) = g$; then $g \in \alpha(Z(G)) = Z(G)$. So $Z(G) = G$, $G$ is abelian, and every element satisfies $x^q = e$.

Conversely, by part 3 of [[grp.pgroups.elementary-abelian-automorphisms]], $\operatorname{Aut}(C_p^n)$ acts transitively on the non-zero elements.

The hypothesis is about automorphisms, not conjugation: in a non-abelian group, conjugation alone never moves a non-identity central element. Small examples without the property: $C_4$ (the elements $1$ and $2$ have different orders), $C_4 \times C_2$, $Q_8$ and $D_4$.

**Techniques.** [[tech.let-the-group-act]]: $\operatorname{Aut}(G)$ acts on $G$, and the hypothesis says it has one orbit on the non-identity elements; a characteristic subgroup is a union of orbits.

**Where else.** The centre of a $p$-group as the start of an argument: [[grp.pgroups.centre-nontrivial]], [[tech.induct-through-the-centre]]. Characteristic subgroups as unions of orbits of $\operatorname{Aut}(G)$: [[grp.pgroups.false-characteristic-line]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** (a) Let $G$ be a finite group and $M$ a minimal normal subgroup of $G$ (a normal subgroup $M \ne \lbrace e \rbrace$ containing no normal subgroup of $G$ other than $\lbrace e \rbrace$ and $M$). Prove that if $M$ is abelian, then $M$ is an elementary abelian $p$-group for some prime $p$. (b) Show that $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ is a minimal normal subgroup of $A_4$, and compare with minimal normal subgroups of $p$-groups.

<details>
<summary>Solution</summary>

(a) Let $p$ be a prime dividing $|M|$ and $M[p] = \lbrace x \in M : x^p = e \rbrace$. Since $M$ is abelian, $M[p]$ is a subgroup (the kernel of $x \mapsto x^p$, as in [[grp.pgroups.omega-and-p-th-powers]]). By Cauchy's theorem ([[grp.actions.cauchy]]) it contains an element of order $p$, so it is not $\lbrace e \rbrace$. It is characteristic in $M$, since automorphisms preserve the equation $x^p = e$. For $g \in G$, conjugation by $g$ restricts to an automorphism of the normal subgroup $M$, so it maps $M[p]$ onto itself: $M[p]$ is normal in $G$. By minimality $M[p] = M$. So $M$ is abelian with $x^p = e$ for every $x$: elementary abelian.

(b) Conjugation preserves cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), and the three double transpositions are all the elements of $S_4$ of that type, so $V$ is normal in $A_4$. A normal subgroup of $A_4$ inside $V$ other than $\lbrace e \rbrace$ and $V$ would have order $2$. Conjugating by $(1\,2\,3)$ relabels the points $1 \to 2 \to 3 \to 1$, so it sends $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$, and likewise moves each double transposition to another; so no subgroup of order $2$ of $V$ is normal. Hence $V$ is minimal normal, elementary abelian of rank $2$. In a $p$-group a minimal normal subgroup has order $p$ and is central ([[grp.pgroups.minimal-normal-order-p]]); in $A_4$ the elements of order $3$ permute the three non-identity elements of $V$ cyclically by conjugation, so no subgroup of order $2$ of $V$ survives as a normal subgroup, and the rank is $2$.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]]: $M[p]$ is characteristic in the normal subgroup $M$, hence normal in $G$.

**Where else.** In a finite solvable group every minimal normal subgroup is abelian, hence elementary abelian by (a) ([[grp.solvable.minimal-normal-elementary-abelian]]); the move is used in [[tech.take-a-minimal-normal-subgroup]]. The same passing of normality appears in [[grp.pgroups.normal-of-order-p-squared]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.15 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 15.** Each word below was received from a sender using the Hamming code $H_3$, with the rule that at most one letter was changed. Find the syndrome, the codeword sent, and the four letters of message in positions $3, 5, 6, 7$: (a) $1011011$; (b) $0101100$; (c) $1101001$. (d) How many letters and how many codewords does $H_4$ have?

<details>
<summary>Solution</summary>

**Answer.** (a) Syndrome $111$ (seven); sent $1011010$; message $1010$. (b) Syndrome $011$ (three); sent $0111100$; message $1100$. (c) Syndrome $000$; sent $1101001$; message $0001$. (d) $15$ letters, $2^{11} = 2048$ codewords.

The syndrome is the binary sum of the positions of the letters $1$ ([[grp.pgroups.linear-code]]).

(a) Positions $1, 3, 4, 6, 7$: $001 + 011 + 100 + 110 + 111 = 111$. Change position $7$: $1011010$, whose positions $1, 3, 4, 6$ sum to $001 + 011 + 100 + 110 = 000$.

(b) Positions $2, 4, 5$: $010 + 100 + 101 = 011$. Change position $3$: $0111100$, with positions $2, 3, 4, 5$ summing to $000$.

(c) Positions $1, 2, 4, 7$: $001 + 010 + 100 + 111 = 000$, a codeword.

(d) $r = 4$: $n = 2^4 - 1 = 15$ and $2^{15 - 4} = 2^{11}$ codewords ([[grp.pgroups.hamming-code]]).

**Techniques.** None from the registry. The solution applies the decoding rule.

**Where else.** The worked example [[grp.pgroups.eg-hamming-code-h3]]; the rule fails for two errors, [[grp.pgroups.false-hamming-corrects-two-errors]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.16 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 16.** List the sixteen codewords of $H_3$. Show that they form a subgroup of order $16$ of $\mathbb{F}_2^7$, and find how many codewords there are of each weight. Which sets of positions carry the codewords of weight $3$?

<details>
<summary>Solution</summary>

**Answer.** By weight:

- weight $0$: $0000000$;
- weight $3$: $0010110$, $0011001$, $0100101$, $0101010$, $1000011$, $1001100$, $1110000$;
- weight $4$: $0001111$, $0110011$, $0111100$, $1010101$, $1011010$, $1100110$, $1101001$;
- weight $7$: $1111111$.

So the weights occur $1, 7, 7, 1$ times. The codewords of weight $3$ have their $1$s in the positions

$$\lbrace 1,2,3 \rbrace,\ \lbrace 1,4,5 \rbrace,\ \lbrace 1,6,7 \rbrace,\ \lbrace 2,4,6 \rbrace,\ \lbrace 2,5,7 \rbrace,\ \lbrace 3,4,7 \rbrace,\ \lbrace 3,5,6 \rbrace .$$

*The list.* By the encoding rule of [[grp.pgroups.eg-hamming-code-h3]], each choice of $x_3 x_5 x_6 x_7$ gives exactly one codeword; running through the $16$ choices gives the list.

*Subgroup.* $H_3$ is the kernel of the syndrome homomorphism, so it is a subgroup, of order $2^{7-3} = 16$ ([[grp.pgroups.hamming-code]]).

*Weights.* A codeword of weight $3$ has $1$s at three positions $i, j, k$ whose binary expansions sum to $0$, that is, $k$ is the binary sum of $i$ and $j$. Each pair $i < j$ determines $k$, and each triple arises from its three pairs: $\binom{7}{2} / 3 = 7$ triples, the seven listed (they are the lines of the Fano plane on the points $1, \dots, 7$, with $i, j, k$ collinear when their binary expansions sum to $0$). The word $1111111$ is a codeword, since the sum of the binary expansions of $1, \dots, 7$ is $0$ (each of the three digits is $1$ in exactly four of them). Adding $1111111$ is a bijection of the code that exchanges weight $w$ with weight $7 - w$, so there are $7$ codewords of weight $4$ (the complements of the triples) and one of weight $7$. Weights $1, 2, 5, 6$ do not occur: $1$ and $2$ because $d(H_3) = 3$, and $5, 6$ by the bijection. $1 + 7 + 7 + 1 = 16$.

**Techniques.** [[tech.count-two-ways]]: the triples are counted through the pairs they contain.

**Where else.** The Fano plane is [[grp.linear.fano-plane]], and also the lattice of $C_2^3$ ([[grp.pgroups.eg-small-elementary-abelian-counts]]); the codewords of weight $3$ and $4$ are the same configuration in two guises.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.17 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 17.** Prove that every Hamming code $H_r$ ($r \ge 2$) is perfect: the balls of radius $1$ about the codewords partition $\mathbb{F}_2^n$, where $n = 2^r - 1$.

<details>
<summary>Solution</summary>

*Disjoint.* If a word $v$ were within distance $1$ of two different codewords $c, c'$, the triangle inequality ([[grp.zoo.binary-words-hamming-weight]], part 5) would give $d(c, c') \le 2$, against $d(H_r) = 3$ ([[grp.pgroups.hamming-code]]).

*Covering.* Each ball $B(c)$ consists of $c$ and the $n$ words $c + \varepsilon_i$, which are all different, so $|B(c)| = n + 1 = 2^r$. There are $2^{n - r}$ codewords, so the disjoint balls contain $2^{n - r} \cdot 2^r = 2^n$ words in all, which is every word of $\mathbb{F}_2^n$.

A second view: the fibres of the syndrome map are the cosets of $H_r$, and each coset other than $H_r$ contains exactly one word of weight $1$ (the one $\varepsilon_i$ with $s(\varepsilon_i)$ equal to the common syndrome). So every $v$ is $c + \varepsilon_i$ for exactly one codeword $c$ and one $i$, or is itself a codeword.

For $r = 2, 3, 4$: $2 \cdot 4 = 8 = 2^3$, $16 \cdot 8 = 128 = 2^7$ and $2048 \cdot 16 = 32768 = 2^{15}$.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: disjointness is proved, and the count gives the covering; [[tech.fibres-are-cosets]] in the second view.

**Where else.** The same count shows that a perfect code with radius $1$ and length $n$ can exist only when $n + 1$ is a power of $2$. Equal-sized pieces filling a set: [[grp.cosets.lagrange]], [[grp.actions.orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.18 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 18.** True or false, for the Hamming code $H_3$ and its decoding rule?

(a) If one letter of a codeword is changed, the rule returns the codeword.
(b) If two letters are changed, the rule returns the codeword.
(c) If one or two letters are changed, the syndrome is not zero.
(d) If three letters are changed, the syndrome is not zero.
(e) Appending to each codeword an eighth letter equal to the sum of its seven letters gives $16$ words of length $8$, any two of which differ in at least $4$ places.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) True.

(a) Part 3 of [[grp.pgroups.hamming-code]].

(b) $1100000$ is decoded to $1110000$, not $0000000$ ([[grp.pgroups.false-hamming-corrects-two-errors]]).

(c) A non-zero error pattern $\varepsilon$ of weight $1$ or $2$ is not a codeword, since $d(H_3) = 3$; the syndrome of $c + \varepsilon$ is $s(\varepsilon) \ne 0$.

(d) Changing positions $1, 2, 3$ of $0000000$ gives the codeword $1110000$, with syndrome $0$.

(e) The map $c \mapsto (c, c_1 + \cdots + c_7)$ is a homomorphism, so its image is a linear code with $16$ words, and by [[grp.pgroups.linear-code-distance-is-weight]] its minimum distance is its least non-zero weight. The weights of $H_3$ are $0, 3, 4, 7$ (Exercise 16); the eighth letter makes odd weights even, giving $0, 4, 4, 8$. So the minimum distance is $4$.

**Techniques.** None from the registry. Each part applies the theorem on Hamming codes or the list of weights.

**Where else.** A code with minimum distance $4$ corrects one error and detects two; the extended code of (e) is the next object in the theory of codes. The balls argument for (b) is the one in [[grp.pgroups.false-hamming-corrects-two-errors]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.elementary-abelian.19 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 19.** Let $S(p, n)$ be the total number of subgroups of $C_p^n$. Tabulate $S(p, n)$ for small $p$ and $n$. For which $p$ and $n$ is $S(p, n)$ odd? State a conjecture and prove it.

<details>
<summary>Solution</summary>

*Table.* From [[grp.pgroups.elementary-abelian-subgroup-count]]:

- $p = 2$, $n = 0, \dots, 6$: $1, 2, 5, 16, 67, 374, 2825$;
- $p = 3$, $n = 0, \dots, 4$: $1, 2, 6, 28, 212$;
- $p = 5$, $n = 0, \dots, 3$: $1, 2, 8, 64$.

*Conjecture.* $S(p, n)$ is odd exactly when $n = 0$, or $p = 2$ and $n$ is even.

*Proof for $p = 2$.* Each of the $n + 1$ numbers $N(n, k)$ of subgroups of order $2^k$ is odd (the congruence of the theorem), so $S(2, n) \equiv n + 1 \pmod 2$.

*Proof for odd $p$.* Use the recursion of Proof C, $N(n, k) = N(n-1, k) + p^{n-k} N(n-1, k-1)$ for $1 \le k \le n - 1$, with $N(n, 0) = N(n, n) = 1$. Since $p$ is odd, $p^{n-k} \equiv 1 \pmod 2$, so modulo $2$ the numbers $N(n, k)$ satisfy Pascal's rule with the same boundary values as the binomial coefficients. By induction on $n$, $N(n, k) \equiv \binom{n}{k} \pmod 2$, and so $S(p, n) \equiv \sum_k \binom{n}{k} = 2^n \pmod 2$, which is even for $n \ge 1$.

*What else a reader might find.* The table also shows $S(p, 1) = 2$ and $S(p, 2) = p + 3$. Throughout the table $S(p, n+1) = 2 S(p, n) + (p^n - 1) S(p, n-1)$, which a reader can conjecture from the rows and test further (the script checks it for $p \le 7$ and $n \le 8$); a proof needs a finer count than the recursion of Proof C, and is not given here. The lattice of $C_2^3$, with $1 + 7 + 7 + 1 = 16$ subgroups, is the Fano plane with a bottom and a top added: the seven subgroups of order $2$ are its points, the seven of order $4$ its lines ([[grp.pgroups.eg-small-elementary-abelian-counts]]).

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** Counting subgroups modulo $p$ in all $p$-groups is [[grp.pgroups.counting-subgroups]]; tabulating counts before guessing is also the method of [[x.grp.pgroups.normalisers-grow.16]].

</details>

## Techniques in this lesson

**[[tech.do-linear-algebra-over-fp]]: read an elementary abelian group as a vector space.** The theme of the lesson: the proofs of the classification (Proof A), of the theorem on automorphisms, of the subgroup count and of the theorem on complements (Proof A), and Exercises 5, 7, 8 and 9. Where else: [[grp.pgroups.burnside-basis]], [[grp.pgroups.maximal-subgroup-count]], [[x.grp.pgroups.normalisers-grow.03]].

**[[tech.count-two-ways]].** Proof A of the subgroup count (subspaces with an ordered basis), Proof C (vectors outside the hyperplane, with the subspace they generate), Exercise 11 (the corrected count) and Exercise 16 (triples through their pairs). Where else: [[grp.actions.orbit-stabiliser]], [[grp.linear.counting-subspaces]].

**[[tech.count-by-successive-choices]].** The order of $GL_n(\mathbb{F}_p)$ by choosing the columns one at a time, in the proof of the theorem on automorphisms and in Exercises 2 and 10. Where else: [[grp.linear.order-of-gl]], [[grp.zoo.elementary-abelian-subgroup-count]].

**[[tech.let-the-group-act]].** Proof B of the subgroup count ($GL_n$ on subspaces) and Exercise 13 ($\operatorname{Aut}(G)$ on $G$). Where else: [[grp.actions.orbit-stabiliser]], [[grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation]].

**[[tech.stabilise-a-flag]].** Proof B of the subgroup count: the stabiliser of $\langle e_1, \dots, e_k \rangle$ is a group of block triangular matrices. Where else: [[grp.linear.borel-subgroup]], [[grp.pgroups.p-subgroups-of-gl-are-unitriangular]].

**[[tech.choose-an-extremal-object]].** Proof B of the classification and Proof B of the theorem on complements: a subgroup of largest order among those meeting $\langle x \rangle$, or $W$, only in the identity. Where else: [[grp.pgroups.maximal-subgroups]], [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]].

**[[tech.recognise-a-product-from-inside]].** Proof B of the classification, both proofs of the theorem on complements, and Exercise 12 end by recognising an internal direct product. Proof A of the classification does not: it builds the isomorphism with $C_p^n$ from coordinates. Where else: [[grp.products.internal-direct-product]], [[grp.zoo.v4-characterisation.proof-internal-direct-product]].

**[[tech.induct-on-the-order]].** Proof B of the classification: split off $\langle x \rangle$ and apply induction to the complement $H$. Where else: [[grp.pgroups.subgroups-of-every-order]], [[grp.actions.cauchy]].

**[[tech.fibres-are-cosets]].** The remark after the proof on Hamming codes and the second view in Exercise 17: the fibres of the syndrome map are the cosets of the code. Where else: [[grp.homs.first-isomorphism]], [[grp.actions.orbit-stabiliser]].

**[[tech.compare-sizes-to-force-equality]].** Exercise 17: disjoint balls whose sizes add up to $2^n$ must cover. Also the proofs that $g(W_0) = W_0$ and that $W = (W^\perp)^\perp$ (Exercise 7). Where else: [[grp.cosets.lagrange]], [[grp.pgroups.normalisers-grow]].

**[[tech.act-on-lines]].** The pair (the automorphisms of $C_3 \times C_3$ on its four lines, with kernel the scalars) and Exercise 2(c). Where else: [[grp.linear.kernel-on-lines]], [[grp.linear.exceptional-isomorphisms]].

**[[tech.identify-by-a-faithful-action-and-order]].** Exercise 2(c) and the example $\operatorname{Aut}(V_4) \cong S_3$; the pair, where $GL_2(\mathbb{F}_3)/\lbrace \pm I \rbrace$ fills $S_4$. Where else: [[grp.linear.exceptional-isomorphisms]], [[grp.actions.n-factorial]].

**[[tech.pin-down-a-map-by-generator-images]].** The pair and Exercise 10: a homomorphism out of $C_p^m$ is fixed by the images of $e_1, \dots, e_m$, which may be anything. Where else: [[grp.zoo.v4-automorphisms]], [[grp.homs.aut-of-cyclic]].

**[[tech.dualise-the-statement]].** Exercise 7: subgroups of order $p^k$ against subgroups of index $p^k$. Where else: [[grp.linear.points-and-hyperplanes]], [[grp.pgroups.quotients-of-every-order]].

**[[tech.pass-through-a-characteristic-subgroup]].** Exercise 14(a): $M[p]$ is characteristic in the normal subgroup $M$. Where else: [[grp.solvable.minimal-normal-elementary-abelian]], [[grp.pgroups.normal-of-order-p-squared]].

**[[tech.argue-one-prime-at-a-time]].** Exercise 12. Where else: [[grp.abelian.primary-decomposition]], [[grp.nilpotent.finite-characterisation]].

**[[tech.search-the-small-groups-first]].** Exercises 6 and 9, and the witnesses of the false statements ($V_4$, $C_4 \times C_2$). Where else: [[grp.zoo.counterexamples]], [[grp.pgroups.false-characteristic-subgroup-of-every-order]].

**[[tech.tabulate-and-guess]].** Exercise 19. Where else: [[grp.pgroups.counting-subgroups]], [[x.grp.pgroups.normalisers-grow.16]].

Exercises 1, 3, 4, 15 and 18 use none of these techniques; each says so in its solution, with what it uses in their place.

## Connections

- **What the results use.** The vector space structure ([[grp.pgroups.elementary-abelian]]) uses only the laws of multiples in an abelian group; everything else in the lesson is linear algebra over $\mathbb{F}_p$, with the orbit–stabiliser theorem for Proof B of the count and the first isomorphism theorem for $\Omega_1$ and for the Hamming codes. Proof B of the classification and Proof B of the theorem on complements avoid linear algebra and use an extremal subgroup instead.
- **What uses them.** The Frattini quotient $G/\Phi(G)$ of a $p$-group is elementary abelian, and the Burnside basis theorem is linear algebra in it ([[grp.pgroups.frattini-of-p-group]], [[grp.pgroups.burnside-basis]], [[grp.pgroups.maximal-subgroup-count]]); the automorphisms of a $p$-group act on it through $GL_d(\mathbb{F}_p)$ ([[grp.pgroups.aut-acts-on-frattini-quotient]]). Minimal normal subgroups of solvable groups are elementary abelian ([[grp.solvable.minimal-normal-elementary-abelian]], Exercise 14). The theorem on $\Omega_1$ and $p$-th powers is the first step in the structure of finite abelian $p$-groups ([[grp.abelian.finite-structure]]).
- **What they generalise and specialise.** The count of subgroups is the count of subspaces over the field with $q = p$ elements ([[grp.linear.counting-subspaces]]), and its congruence is the elementary abelian case of [[grp.pgroups.counting-subgroups]]. The theorem on automorphisms is [[grp.linear.aut-of-elementary-abelian]], also stated in [[grp.zoo.elementary-abelian-automorphisms]].
- **What they contrast with.** In abelian $p$-groups that are not elementary abelian, subgroups need not have complements and characteristic subgroups of order $p$ can exist ([[grp.pgroups.eg-c4-times-c2-not-elementary]], [[grp.abelian.false-every-cyclic-subgroup-is-a-factor]]); but they need not exist either (Exercise 9). Groups of exponent $p$ need not be abelian for odd $p$ ([[grp.pgroups.false-exponent-p-abelian]]).
- **Outside group theory.** A binary linear code is a subgroup of $C_2^n$; the Hamming code $H_r$ is the kernel of the syndrome homomorphism, and its decoding rule reads the coset of the received word ([[grp.pgroups.hamming-code]]). The codewords of weight $3$ of $H_3$ are the lines of the Fano plane, the same configuration as the subgroup lattice of $C_2^3$. No other connection outside group theory was looked for.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, read the whole lesson, re-derived every proof and solution by hand, and examined all 52 units, which are now marked `attacked`. Its own script confirmed every concrete count it tried (the subgroup counts and their congruences, the recursion of Proof C, the orders and centres of $GL_n(\mathbb{F}_p)$, the claims on $C_4 \times C_2$, $\Omega_1$ and $p$-th powers, the Heisenberg groups, the Hamming codes, and the answers of Exercises 8 to 12, 14(b), 15 and 19), and it found no false step in a main argument. It raised eleven objections, about side remarks, explanations, the record and the front matter; none is open and no unit is disputed.

1. `grp.pgroups.hamming-code.proof-syndrome-homomorphism` (error): the remark after the proof called $v + \varepsilon_i$ "the codeword in its coset nearest to it", but $v + \varepsilon_i$ lies in $H_r$, not in the coset of $v$. Fixed: the remark now says that $\varepsilon_i$ is the word of least weight in the coset of $v$, and that $v + \varepsilon_i$ is the codeword nearest to $v$, with the reason (two codewords within distance $1$ of $v$ would be within distance $2$ of each other).
2. Techniques section, [[tech.recognise-a-product-from-inside]] (error, minor): it said both proofs of the classification end by recognising an internal direct product; Proof A builds the isomorphism from coordinates. Fixed: the entry names Proof B of the classification, both proofs of the theorem on complements and Exercise 12, and says that Proof A does not use the move.
3. `grp.pgroups.elementary-abelian-classification.proof-split-off-a-cyclic-factor` ("Comparing the two proofs") and the front-matter connection to [[grp.abelian.cyclic-of-maximal-order-is-direct-factor]] (unclear): "the argument still works if $x$ is chosen of largest order" hid that the contradiction step must be redone, and "it breaks exactly at the step '$b$ is invertible'" missed that $y^p = e$ also makes $H'$ a subgroup. Fixed: the paragraph names both uses of $y^p = e$, says that the extremal choice carries over when $x$ has largest order, and sketches the corrected step (take $y$ outside $\langle x \rangle H$ with $y^p \in \langle x \rangle H$, write $y^p = x^{pa} h$ using the maximality of the order of $x$, and replace $y$ by $y x^{-a}$); the example of $C_4 \times C_2$ is now cited for $x$ not of largest order. The connection's reason says the same.
4. `grp.pgroups.elementary-abelian-complements.proof-largest-subgroup-avoiding-w` (closing remark) and `grp.pgroups.eg-c4-times-c2-not-elementary` (unclear): "Proof B uses $py = 0$ only to make $b$ invertible" was false, since $py = 0$ also made $U' = \lbrace u + by : 0 \le b < p \rbrace$ closed under addition; in $C_4 \times C_2$ that set is not a subgroup. Fixed: Proof B now takes $U' = U + \langle y \rangle$, a subgroup in any abelian group, and uses $py = 0$ to write its elements as $u + by$ with $0 \le b < p$; the closing remark names both uses; the example shows that the set $\lbrace u + by : 0 \le b < 2 \rbrace$ is not a subgroup and that $U + \langle y \rangle = A$ reaches $W$ only through $2y$. The script asserts both.
5. `x.grp.pgroups.elementary-abelian.04` (unclear, rule-marked): part (b) asked which line no longer holds, but with $3$ in place of $2$ lines U, S and P all fail. Fixed: (b) asks for the first line in the order that no longer holds (U); the solution says that Q still holds and that S and P fail after U.
6. `x.grp.pgroups.elementary-abelian.07`, `.12`, `.17` and `grp.pgroups.hamming-code` (record): these general statements carry `script`, while the record said instances do not earn the mark. Answered: by section 8 of the format, `script` asks that every concrete claim of the unit be asserted, and the general proofs are not concrete claims. Each of these units has a few concrete claims, all asserted, and the paragraph below now names them unit by unit, separately from the instances of the general statements.
7. `x.grp.pgroups.elementary-abelian.09` (nit): the answer "$C_4 \times C_4$" to (b) read as unique. Fixed: the answer says "for example", accepts any group with the stated properties, and the solution proves that every $C_{p^a}^m$ with $a \ge 2$ and $m \ge 2$ works; the script checks five such groups.
8. `x.grp.pgroups.elementary-abelian.06` (nit): in (f) the order does not determine $p$ for order $1$. Fixed: the solution adds that for order $1$ both groups are trivial.
9. `grp.pgroups.elementary-abelian-automorphisms.proof-columns-form-a-basis` (nit): part 1 did not treat a relation with $a_{i+1} = 0$. Fixed: that case now reduces to the independence of $u_1, \dots, u_i$.
10. Front matter `assumes` (nit): the entry [[grp.pgroups.order-p-squared-classification]] was used nowhere, and the reason given for [[grp.cosets.lagrange]] named the proofs of the classification, which get $|E| = p|H|$ from the direct product. Fixed: the first entry is removed; the second now names Proof A of the subgroup count, which is where Lagrange's theorem is used, and Lagrange's theorem is no longer listed among the uses of Proof B of the classification.
11. [[grp.pgroups.omega-and-p-th-powers]], in the paragraph that closes the unit and introduces the binary words, just before the definition [[grp.pgroups.linear-code]] (nit): $F_2^n$ lacked the blackboard bold. Fixed.

**Attack, round 2 (2026-12-05).** A second agent, given only the text, examined the fourteen units that round 1 changed or questioned ([[grp.pgroups.hamming-code.proof-syndrome-homomorphism]], [[grp.pgroups.elementary-abelian-classification.proof-split-off-a-cyclic-factor]], [[grp.pgroups.elementary-abelian-automorphisms.proof-columns-form-a-basis]], [[grp.pgroups.elementary-abelian-complements.proof-largest-subgroup-avoiding-w]], [[grp.pgroups.omega-and-p-th-powers]] and its proof [[grp.pgroups.omega-and-p-th-powers.proof-kernel-and-image-of-the-p-th-power-map]], [[grp.pgroups.eg-c4-times-c2-not-elementary]], [[grp.pgroups.hamming-code]], `x.grp.pgroups.elementary-abelian.04`, `.06`, `.07`, `.09`, `.12` and `.17`), the front matter, the Techniques section and this record. It found no error or gap in any proof, solution or witness, and the round-1 fixes hold. Its own script confirmed Proof B of the classification (the extremal subgroup is a complement in $C_2^2$, $C_3^2$, $C_2^3$, $C_5^2$, $C_3^3$); the sketch for $x$ of largest order in $C_4 \times C_2$, $C_8 \times C_2$, $C_4 \times C_4$, $C_9 \times C_3$, $C_8 \times C_4$, $C_4 \times C_2 \times C_2$, $C_8 \times C_2 \times C_2$, and its failure for $x = (2, 0)$ in $C_4 \times C_2$; $|GL_n(\mathbb{F}_p)|$ and $|\operatorname{Aut}(C_p^n)|$ in six cases; Proof B of the theorem on complements in $C_2^2$, $C_3^2$, $C_2^3$, $C_3^3$, $C_2^4$; parts 1 to 5 of the theorem on $\Omega_1$ on eight groups and the remark on $D_4$; every claim of the example of $C_4 \times C_2$; the remark after the proof on Hamming codes (the cosets for $r = 2, 3, 4$, and the rank $5$ of $M_5$); Exercises 4, 6, 7, 9 (on instances of the family in (b)), 12 and 17; the reasons and connections of the front matter; the Techniques entry [[tech.recognise-a-product-from-inside]]; and items 1 to 11 above. It raised four objections, one unclear point and three nits; all are fixed, none is open and no unit is disputed. The only unit whose text changed in this round is `x.grp.pgroups.elementary-abelian.06` (its Techniques line); the record (item 11 and the Script paragraph) and the script changed too, the script now also asserting claims of [[grp.pgroups.pair-planes-over-f2-and-f3]], [[grp.pgroups.false-exponent-p-abelian]] and `x.grp.pgroups.elementary-abelian.14` that it had covered only in part (objection 12).

12. The Script paragraph (unclear): it said that "four units marked `script` state general results" and that the mark rests on their concrete claims only, but many other `script` units make claims about every $p$ or $n$: Exercise 2(a) and (d), the whole answer of Exercise 8, the formulas of Exercise 10, $p^2 + p + 1$ in Exercise 11, Exercise 19, the counts in the false statements on automorphisms of $C_p \times C_p$ ($(p-1)^2$ of $(p^2-1)(p^2-p)$), on subgroups of $C_p \times C_p$ ($p + 3$) and on characteristic lines ($n \ge 2$), and the $p + 1$ lines of the pair. The record also contradicted itself on Exercise 8: the bullet list counted its answer as asserted, while the last paragraph listed $p^{k(n-k)}$ among the instances, which "do not earn `script`". Fixed: the Script paragraph now states once, as lesson 03 of this cluster does, that a claim about a family indexed by a prime $p$ or by integers counts as a concrete claim for the members the bullets list, which the script asserts, and rests on the unit's proof or solution for the other members; that is what `script` means on such units. The bullets now go unit by unit and name the members asserted; "four units" is gone, and the paragraph on instances now covers only units not marked `script` and the general parts of Exercises 6, 12 and 14. While naming the members, three claims turned out to be asserted only in part, and the script now asserts them: the Heisenberg group over $\mathbb{F}_p$ has exponent $p$ and is not abelian for $p = 5, 7$ as well as $3$ (the false statement on exponent $p$ says the witness works for every odd $p$); the pair's $p + 1$ lines and $(p^2-1)(p^2-p)$ automorphisms for $p = 5$ as well as $2, 3$; and in Exercise 14(b) that every element of order $3$ of $A_4$, not only $(1\,2\,3)$, permutes the three non-identity elements of $V$ cyclically.
13. The Script paragraph, last paragraph (nit): "the theorem on Hamming codes and Exercise 17, through the checks for $r = 2, 3, 4, 5$" was wrong for Exercise 17, whose balls are checked to partition $\mathbb{F}_2^n$ only for $r = 2, 3, 4$; and the last bullet ended with a semicolon. Fixed: the bullet for Exercise 17 says $r = 2, 3, 4$, the theorem and the exercise are no longer described as instances, and the list ends with a full stop.
14. `x.grp.pgroups.elementary-abelian.06`, the Techniques line (nit): "$C_4$ and $C_4 \times C_2$ are the first abelian $2$-groups that are not elementary abelian" overstated, since $C_8$ has the same order as $C_4 \times C_2$. Fixed: "$C_4$ is the smallest abelian $2$-group that is not elementary abelian, and $C_4 \times C_2$ is the smallest non-cyclic one." Checked: the abelian groups of order $4$ are $C_4$ and $V_4$, and those of order $8$ that are not cyclic are $C_4 \times C_2$ and $C_2^3$.
15. [[grp.pgroups.omega-and-p-th-powers]] and item 11 (nit): round 1 changed $F_2^n$ to $\mathbb{F}_2^n$ in the paragraph on binary words, which lies inside this unit (after its statement, before the definition [[grp.pgroups.linear-code]]), but item 11 did not name the unit. Fixed: item 11 now names it. No $F_2^n$ without blackboard bold is left in the lesson.

**Script.** `checks/elementary_abelian.py` builds $C_p^n$ and other finite abelian groups as tuples of residues, finds all subgroups by adjoining one element at a time, finds homomorphisms and automorphisms by trying every image of the standard generators, builds $GL_n(\mathbb{F}_p)$ by listing all matrices of full rank for $p^{n^2} \le 625$, and builds the Heisenberg groups over $\mathbb{F}_3$, $\mathbb{F}_5$ and $\mathbb{F}_7$, $D_4$, $Q_8$ and $A_4$ explicitly. A claim about a family indexed by a prime $p$ or by integers ($C_p^n$, $GL_n(\mathbb{F}_p)$, $C_p \times C_p$, $C_{p^2} \times C_p$, $C_{p^a}^m$, the Heisenberg group over $\mathbb{F}_p$, the Hamming codes $H_r$, the numbers $S(p, n)$) counts as a concrete claim for the members of the family that the bullets below list, and the script asserts it for those; for the other members it rests on the unit's proof or solution. A statement about all groups of a kind (every abelian group, every finite group) is a general statement, not a concrete claim. The mark `script` on the pair, on [[grp.pgroups.hamming-code]], on the false statements on exponent $p$, automorphisms, subgroups of products and characteristic lines, and on Exercises 2, 7, 8, 9, 10, 11, 17 and 19 means this. It asserts:

- for the pair [[grp.pgroups.pair-planes-over-f2-and-f3]]: the lines and automorphisms of $C_2^2$ and $C_3^2$ ($3$ and $6$; $4$ and $48$), that each line is the set of multiples of a non-zero vector in it and each non-zero vector lies on exactly one line, that the automorphisms are the invertible matrices, that they induce all $6$ and all $24$ permutations of the lines, the example matrix over $\mathbb{F}_2$, and that only $I$ and $2I$ fix every line of $\mathbb{F}_3^2$; the counts $p + 1$ and $(p^2-1)(p^2-p)$ of "What the two cases share" for $p = 2, 3, 5$;
- for [[grp.pgroups.hamming-code]]: for $r = 2, 3, 4, 5$, that the columns of $M_r$ are the non-zero vectors of $\mathbb{F}_2^r$, each once, so that no word of weight $1$ or $2$ is a codeword, while $\varepsilon_1 + \varepsilon_2 + \varepsilon_3$ is; that $M_r$ has rank $r$, so that $s$ is onto; that the syndrome of $\varepsilon_i$ is $i$ in binary; and the parameters stated after the theorem; for $r = 2, 3, 4$, by listing the code, the number of codewords ($2$, $16$, $2048$) and the minimum weight $3$ (for $r = 5$ the number $2^{26}$ follows from the asserted rank); that $H_2 = \lbrace 000, 111 \rbrace$; and for $r = 3$ that $s$ is a homomorphism (for every word and three fixed words). Other values of $r$ rest on the proof;
- for the examples: the subgroup counts of $V_4$, $C_3^2$, $C_2^3$ and the incidences of the Fano plane; $GL_2(\mathbb{F}_2) \cong S_3$, $|GL_3(\mathbb{F}_2)| = 168$ and that it preserves the seven lines; every claim about $C_4 \times C_2$ (its elements of each order, its three subgroups of order $4$, the missing complement, its $8$ automorphisms and $4$ characteristic subgroups, the swap, the steps where Proof B breaks, including that $\lbrace u + by : u \in U,\ 0 \le b < 2 \rbrace$ is not a subgroup); $\Omega_1$ and $p$-th powers of $C_4 \times C_2$, $C_9 \times C_3$, $C_8$; for $H_3$, the matrix $M_3$, the $16$ codewords, that the syndrome map is onto $\mathbb{F}_2^3$ and that the syndrome is the binary sum of the positions, the encoding rule and the worked decoding of $0110111$;
- for the false statements with a finite witness:
  - [[grp.pgroups.false-exponent-p-abelian]]: the Heisenberg group over $\mathbb{F}_3$ (associative, exponent $3$, the two products), and its analogue modulo $2$ with $(1,1,0)^2 \ne e$; for "the same witness for every odd $p$", exponent $p$ and the two products not equal for $p = 5, 7$ (and associativity for $p = 5$). That no witness has order below $27$ rests on the unit's argument (Cauchy's theorem and the theorem on groups of order $p^2$), not on the script;
  - [[grp.pgroups.false-automorphisms-preserve-factors]]: the automorphism of $V_4$, and the counts $(p-1)^2$ of $(p^2-1)(p^2-p)$ for $p = 2, 3, 5$;
  - [[grp.pgroups.false-subgroups-of-product-are-products]]: the diagonal of $V_4$, and $p + 3$ subgroups, $4$ products and $p - 1$ other lines for $p = 2, 3, 5$;
  - [[grp.pgroups.false-characteristic-line]]: that the automorphisms permute the subgroups of order $p$ transitively for $(p, n) = (2, 2), (3, 2), (2, 3)$; the other $(p, n)$ with $n \ge 2$ rest on part 2 of the theorem on complements;
  - [[grp.pgroups.false-hamming-corrects-two-errors]]: the witness, and that on $H_3$ every pair of errors on every codeword is detected and decoded to the codeword $c + \varepsilon_i + \varepsilon_j + \varepsilon_k$ at distance $3$;
- for the exercises, part by part:
  - Exercise 1: every count, and the totals $67$ and $28$.
  - Exercise 2: (a) the formula and the values $6$, $48$, $480$ for $p = 2, 3, 5$; (b) $168$; (c) that $GL_2(\mathbb{F}_2)$ induces all six permutations of the non-zero vectors (asserted with [[grp.pgroups.eg-gl-over-f2]]); (d) that the group is not abelian and its centre is the $p - 1$ scalar matrices for $(p, n) = (2, 2), (3, 2), (5, 2), (2, 3)$, and the products $X_{12} X_{21} \ne X_{21} X_{12}$ for $p = 2, 3, 5$. Other $p$ and $n$ rest on the solution's proof.
  - Exercise 3: every subgroup and order.
  - Exercise 6: the witnesses for (a), (b) and (d) ($C_4$ has an element of order $4$; $\lbrace (0,0), (2,0) \rbrace$ has no complement in $C_4 \times C_2$; $N = \lbrace 0, 2 \rbrace$ in $C_4$). Parts (c), (e) and (f) are general proofs and are not tested.
  - Exercise 7: that the line $\lbrace (0,0), (1,1) \rbrace$ of $\mathbb{F}_2^2$ is its own $W^\perp$; that $W \mapsto W^\perp$ is a bijection of order $2$ on subgroups, reversing inclusion, with $|W| \, |W^\perp| = p^n$, for $(p, n) = (2, 3), (2, 4), (3, 2), (3, 3)$; the symmetry of the counts wherever the subgroups are enumerated (below), and the identity behind (a) for $p \le 5$, $n \le 6$. Other $(p, n)$ rest on the solution's proof.
  - Exercise 8: $p$ complements of a line in $C_p^2$ for $p = 2, 3, 5$; $p^2$ complements of a line and of a plane in $C_p^3$ for $p = 2, 3$; $p^{k(n-k)}$ complements of every subgroup of order $p^k$ for $(p, n) = (2, 2), (2, 3), (3, 2), (2, 4), (3, 3)$. Other $(p, n)$ rest on the solution's proof.
  - Exercise 9: (a) for $p = 2$ ($C_4 \times C_2$) and $p = 3$ ($C_9 \times C_3$, all $108$ automorphisms fixing $3A$); (b) $C_4 \times C_4$ by brute force, and for $C_{p^a}^m$ with $(p, a, m) = (2,2,2), (3,2,2), (2,3,2), (5,2,2), (2,2,3)$ that $\Omega_1(A) = p^{a-1} A$ has order $p^m$, that $A$ is not elementary abelian, and that the invertible matrices over $\mathbb{F}_p$, read modulo $p^a$, are automorphisms permuting the subgroups of order $p$ transitively. Other members of the family rest on the solution's proof.
  - Exercise 10: the numbers of homomorphisms, of onto and of one-to-one homomorphisms for $(p, m, n) = (2,3,2), (2,2,2), (2,2,3), (3,2,1), (3,1,2), (2,1,1), (3,2,2)$, which include the evaluations $64$ and $42$. Other $(p, m, n)$ rest on the solution's proof.
  - Exercise 11: $21$ and $7$, the $6$ ordered pairs of a plane of $\mathbb{F}_2^3$, $312 \equiv 0 \pmod 3$, and $(p^3-1)(p^3-p)/((p^2-1)(p^2-p)) = p^2 + p + 1$, the number of planes, for $p = 2, 3, 5$. Other $p$ rest on the solution.
  - Exercise 12: that $\lbrace 0, 2 \rbrace$ is the only subgroup of order $2$ of $C_4$ and has no complement. The equivalence is a general statement about every finite abelian group, tested on $44$ abelian groups.
  - Exercise 14: part (b): that $V$ is normal in $A_4$; that each of its elements other than $e$ is moved by some conjugation; that the normal subgroups of $A_4$ of order at most $6$ are $\lbrace e \rbrace$ and $V$; the three conjugates by $(1\,2\,3)$; and that every element of order $3$ permutes the three non-identity elements of $V$ cyclically. Part (a) is a general proof and is not tested.
  - Exercise 15: every syndrome, codeword and message, and the size of $H_4$.
  - Exercise 16: the list, the weights, the complements of the triples, the seven triples and that each pair of positions lies in exactly one.
  - Exercise 17: for $r = 2, 3, 4$, that the balls of radius $1$ have $2^r$ words and partition $\mathbb{F}_2^n$, and the products $2 \cdot 4 = 2^3$, $16 \cdot 8 = 2^7$, $2048 \cdot 16 = 2^{15}$; the identity $2^{n-r}(n+1) = 2^n$ for $r \le 7$; the fact behind the second view, that $\varepsilon_i$ has syndrome $i$, for $r = 2, 3, 4, 5$. Other $r$ rest on the solution's proof.
  - Exercise 18: all five parts on $H_3$.
  - Exercise 19: the table; the conjecture for $p = 2, 3, 5, 7$ and $n \le 8$; $N(n, k) \equiv \binom{n}{k} \pmod 2$ for $p = 3, 5, 7$ and $n \le 8$; and in "What else a reader might find", $S(p, 1) = 2$, $S(p, 2) = p + 3$ for $p = 2, 3, 5, 7$ and the recursion for $p \le 7$, $n \le 7$. Other $p$ and $n$ rest on the solution's proofs; the recursion is only conjectured there.

It also tests instances of general statements: of units not marked `script`, and of the equivalence in Exercise 12: the theorem on vector spaces (homomorphisms are matrices for six $(p, m, n)$, subgroups closed under multiples for three $(p, n)$); the subgroup count, its congruence, its symmetry and the recursion of Proof C, by enumerating subgroups for $p^n \le 49$, $2^5$ and $3^3$, and the identities of Proof B for $p \le 5$, $n \le 6$; the theorem on automorphisms for $(p, n) = (2, 1), (2, 2), (3, 2), (2, 3), (5, 2), (3, 1)$, with simple transitivity on ordered bases and transitivity on subspaces of each dimension for $GL_2(\mathbb{F}_3)$ and $GL_3(\mathbb{F}_2)$; the theorem on complements (every subgroup has a complement, indeed $p^{k(n-k)}$ of them, for five $(p, n)$, and only $0$ and the whole group are characteristic for three); the theorem on $\Omega_1$ for seven abelian $p$-groups, with the remark on $D_4$; the theorem on distance in a linear code on $H_3$; Exercise 12 on $44$ abelian groups; Exercise 13 on eleven groups, among them the four it names without the property ($C_4$, $C_4 \times C_2$, $Q_8$, $D_4$), although that exercise is not marked `script`. Exercises 4 and 5, the theorem on the classification and the false statement on infinite abelian $p$-groups are not tested by the script. Every unit not marked `script` has been checked by the attackers' re-derivation, with the instances above where there are any.
