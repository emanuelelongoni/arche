---
id: lesson.grp.extensions.transfer
title: The transfer homomorphism
cluster: grp.extensions
state: draft
assumes:
  - id: grp.cosets.coset
    reason: The definition of the transfer uses that the left cosets of H partition G, so that g t_i lies in exactly one coset t_j H, and that xH = yH exactly when y^{-1} x lies in H.
  - id: grp.cosets.index
    reason: Every statement is for a subgroup of finite index n, the number of left cosets.
  - id: grp.actions.coset-action
    reason: Part 1 of the theorem on the transfer is that g permutes the left cosets of H, with (gg')(i) = g(g'(i)); the cycle formula follows the cycles of that permutation.
  - id: grp.solvable.commutator
    reason: The convention [a, b] = a b a^{-1} b^{-1}, used for the derived subgroup H'.
  - id: grp.solvable.derived-subgroup
    reason: The transfer takes values in H/H', which is abelian; every proof reorders factors there.
  - id: grp.solvable.abelianisation-universal-property
    reason: The solutions of Exercises 4 and 10 and the example on S_4 over D_4 use that a homomorphism to an abelian group factors through the abelianisation; the solution of Exercise 13 uses it to get a map from H/H' to K/K'.
  - id: grp.solvable.perfect-group
    reason: Exercise 4 is about groups with G' = G.
  - id: grp.solvable.eg-derived-subgroup-of-symmetric-groups
    reason: The example on S_4 over D_4, the solution of Exercise 10 (A_4' = V_4) and Exercise 16 (S_(n-1)' = A_(n-1)) use the derived subgroups found there.
  - id: grp.solvable.eg-derived-subgroup-of-dihedral-groups
    reason: The example on S_4 over D_4 uses D_4' = <r^2>.
  - id: grp.products.wreath-product
    reason: Proof B of the theorem on the transfer remarks that the group of monomial matrices it uses is the wreath product of H by S_n; the proof itself only multiplies monomial matrices.
  - id: grp.permutations.sign
    reason: The pair, the example on S_4 over D_4 and Exercise 16 identify a transfer with the sign or with a power of it.
  - id: grp.zoo.q8
    reason: Exercise 1 computes in Q_8 with i^2 = j^2 = k^2 = -1, ij = k, jk = i, ki = j.
  - id: grp.zoo.d4
    reason: Exercise 3 and the examples compute in D_4 with r = (1 2 3 4) and s = (2 4).
  - id: grp.zoo.units-mod-n
    reason: The pair and Exercise 12 compute in the group of units modulo a prime.
  - id: grp.abelian.finite-subgroup-of-field-cyclic
    reason: The solution of Exercise 12 uses that the units modulo p form a cyclic group.
  - id: grp.actions.cauchy
    reason: The solution of Exercise 15 takes an element of order 2.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 17 uses that a cyclic group has exactly one subgroup of each order dividing its order.
  - id: grp.homs.first-isomorphism
    reason: The solutions of Exercises 14, 15 and 17 read the order of a kernel off the order of the image.
  - id: grp.cosets.product-formula
    reason: The solution of Exercise 14 finds |PK| from |P|, |K| and |P cap K|.
  - id: grp.products.internal-direct-product
    reason: The solution of Exercise 14 recognises G as P x K from two normal subgroups with trivial intersection and product G.
  - id: grp.cosets.index-multiplicative
    reason: The solution of Exercise 13 builds a left transversal of K in G from transversals of H in G and of K in H, which has [G:H][H:K] elements.
techniques: [tech.use-the-transfer, tech.check-well-definedness, tech.act-on-cosets, tech.abelianise, tech.choose-a-section-and-measure-its-failure, tech.rewrite-along-a-transversal, tech.pair-off-with-an-involution, tech.count-fixed-points-mod-p, tech.check-on-generators, tech.recognise-a-product-from-inside]
connections:
  - from: grp.extensions.transfer
    rel: uses
    to: grp.actions.coset-action
    reason: The index g(i) in g t_i = t_g(i) h_i is the action of g on the left cosets of H, and both the independence of the transversal and the homomorphism property reindex a product along that permutation.
  - from: grp.extensions.transfer-cycle-formula
    rel: uses
    to: grp.actions.coset-action
    reason: The formula takes one factor for each cycle of g on the left cosets of H.
  - from: grp.extensions.transfer
    rel: same-idea-as
    to: grp.extensions.factor-set
    reason: Both choose one representative from each coset and record, by an element of a subgroup, how far the representatives are from being closed under multiplication; both then show that changing the representatives changes the record in a controlled way (by a coboundary there, by conjugation by a diagonal matrix here).
  - from: grp.extensions.transfer
    rel: illuminates
    to: grp.permutations.sign
    reason: For n odd the sign of S_n is the transfer from S_n to the stabiliser of a point, followed by the sign of S_(n-1) (Exercise 16); for n = 3 this is Case 2 of the pair.
  - from: grp.extensions.derived-exponent-divides-index
    rel: uses
    to: grp.extensions.transfer-into-central-subgroup
    reason: If [G:Z(G)] = n then g -> g^n is a homomorphism from G to the abelian group Z(G), so it kills every commutator.
  - from: grp.extensions.burnside-normal-complement
    rel: uses
    to: grp.extensions.transfer-cycle-formula
    reason: The transfer from G to a Sylow subgroup P that is central in its normaliser is computed on P by the cycle formula and turns out to be a power map, which is onto.
  - from: grp.extensions.transfer
    rel: uses
    to: grp.products.wreath-product
    reason: Proof B writes g as a monomial matrix with entries in H, that is as an element of the wreath product of H by S_n, and composes with the product of the entries modulo H'.
checks:
  scripts: [checks/transfer.py]
  attack: {date: 2026-12-05, objections: 11, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 7 changed units, the Techniques paragraph on tech.use-the-transfer and the record of round 1; the round-2 fixes were not re-attacked"}
---

# The transfer homomorphism

Throughout, $G$ is a group and $H \le G$ is a subgroup of finite index $n = [G:H]$. A *left transversal* of $H$ is a list $t_1, \dots, t_n$ of elements of $G$, one from each left coset of $H$, so that $G$ is the disjoint union of $t_1 H, \dots, t_n H$. Commutators follow [[grp.solvable.commutator]]: $[a, b] = a b a^{-1} b^{-1}$. The derived subgroup $H'$ is the subgroup of $H$ generated by the commutators of elements of $H$; it is normal in $H$ and $H/H'$ is abelian ([[grp.solvable.derived-subgroup]]). Products in $H/H'$ are written multiplicatively, and since $H/H'$ is abelian a product of several cosets does not depend on the order of the factors.

## Two cases first

<!-- unit: kind=pair id=grp.extensions.pair-gauss-lemma-and-sign-of-s3 check=attacked,script -->
**Two groups, each leaving something behind at every coset.**

*Case 1: the units modulo $7$.* Let $G$ be the group of the six non-zero remainders $1, 2, \dots, 6$ modulo $7$ under multiplication, and let $H = \lbrace 1, -1 \rbrace$, where $-1$ is the remainder $6$. The three cosets of $H$ are $\lbrace 1, 6 \rbrace$, $\lbrace 2, 5 \rbrace$ and $\lbrace 3, 4 \rbrace$, so $1, 2, 3$ is a transversal: each remainder is $\pm 1$, $\pm 2$ or $\pm 3$. Multiply the transversal by $g = 3$:

$$3 \cdot 1 = 3 = 3 \cdot 1, \qquad 3 \cdot 2 = 6 = 1 \cdot (-1), \qquad 3 \cdot 3 = 9 \equiv 2 = 2 \cdot 1 .$$

Each product is a member of the transversal times an element of $H$, and the members $3, 1, 2$ are the transversal again in another order. The elements of $H$ left behind are $1, -1, 1$, with product $-1$. For $g = 2$:

$$2 \cdot 1 = 2 = 2 \cdot 1, \qquad 2 \cdot 2 = 4 = 3 \cdot (-1), \qquad 2 \cdot 3 = 6 = 1 \cdot (-1),$$

and the product of what is left behind is $1 \cdot (-1) \cdot (-1) = 1$. Doing the same for every $g$ gives $1$ for $g = 1, 2, 4$ and $-1$ for $g = 3, 5, 6$. The first three are exactly the squares modulo $7$ ($1^2 = 1$, $3^2 \equiv 2$, $2^2 = 4$).

*Case 2: the symmetric group $S_3$.* Let $G = S_3$ and $H = \lbrace e, (1\,2) \rbrace$, and take the transversal $e, (1\,3), (2\,3)$; the three left cosets are $\lbrace e, (1\,2) \rbrace$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$, because $(1\,3)(1\,2) = (1\,2\,3)$ and $(2\,3)(1\,2) = (1\,3\,2)$. Multiply the transversal by $g = (1\,2)$:

$$(1\,2)\, e = e\,(1\,2), \qquad (1\,2)(1\,3) = (1\,3\,2) = (2\,3)(1\,2), \qquad (1\,2)(2\,3) = (1\,2\,3) = (1\,3)(1\,2) .$$

The elements left behind are $(1\,2)$ three times, with product $(1\,2)$. For $g = (1\,2\,3)$:

$$(1\,2\,3)\, e = (1\,3)(1\,2), \qquad (1\,2\,3)(1\,3) = (2\,3) = (2\,3)\, e, \qquad (1\,2\,3)(2\,3) = (1\,2) = e\,(1\,2),$$

and the product of what is left behind is $(1\,2)\, e\, (1\,2) = e$. Doing the same for all six elements gives $(1\,2)$ for the three transpositions and $e$ for the identity and the two $3$-cycles.

**Prompt.** In each case a group element moves the transversal around and leaves an element of $H$ behind at each place. Write down, for each case, the rule $g \mapsto$ (product of what is left behind) as a function you already know. What kind of map is it? Does it seem to depend on the transversal?

<details>
<summary>What the two cases share</summary>

In Case 1 the rule sends $g$ to $1$ if $g$ is a square modulo $7$ and to $-1$ if not: it is the Legendre symbol modulo $7$. In Case 2 it sends $g$ to $(1\,2)$ if $g$ is odd and to $e$ if $g$ is even: it is the sign, with $H$ playing the part of $\lbrace 1, -1 \rbrace$. Both are homomorphisms from $G$ to $H$.

In both cases $g$ permutes the cosets of $H$ (it sends the coset of $t_i$ to the coset containing $g t_i$), and at each coset it leaves behind one element $h_i$ of $H$, defined by $g t_i = t_j h_i$. The theorem of this lesson says that the product of the $h_i$ is always a homomorphism, provided it is read in $H/H'$, where the order of the factors does not matter; and that it does not depend on the transversal. In both cases here $H$ is abelian, so $H' = \lbrace e \rbrace$ and nothing is lost. Case 1 is the start of Gauss's lemma (Exercise 12); Case 2 is the case $n = 3$ of Exercise 16.

</details>

## Statements

<!-- unit: kind=theorem id=grp.extensions.transfer check=attacked -->
**Theorem (the transfer).** Let $H$ be a subgroup of finite index $n$ in $G$, and let $t_1, \dots, t_n$ be a left transversal of $H$. For $g \in G$ and each $i$ there is exactly one index $g(i)$ with $g t_i \in t_{g(i)} H$; put

$$h_i = t_{g(i)}^{-1}\, g\, t_i \in H, \qquad \text{so that} \qquad g\, t_i = t_{g(i)}\, h_i .$$

1. For each $g$, the rule $i \mapsto g(i)$ is a permutation of $\lbrace 1, \dots, n \rbrace$, and $(gg')(i) = g(g'(i))$ for all $g, g' \in G$.
2. The coset
$$V(g) = h_1 h_2 \cdots h_n\, H' \in H/H'$$
depends only on $g$: not on the choice of transversal, nor on the order in which its members are numbered.
3. The map $V \colon G \to H/H'$ is a homomorphism. It is called the *transfer* from $G$ to $H/H'$.

The hypothesis that the index is finite is what makes the product finite. The passage to $H/H'$ cannot be dropped: [[grp.extensions.false-transfer-without-abelianising]].

<!-- unit: kind=theorem id=grp.extensions.transfer-cycle-formula check=attacked -->
**Theorem (computing the transfer along cycles).** Let $H$ have finite index $n$ in $G$ and let $g \in G$. By part 1 of [[grp.extensions.transfer]], $g$ permutes the $n$ left cosets of $H$; let its cycles have lengths $n_1, \dots, n_r$, and for each cycle choose an element $x_j \in G$ whose coset $x_j H$ lies in that cycle. Then:

1. $n_1 + \dots + n_r = n$;
2. $x_j^{-1} g^{n_j} x_j \in H$ for each $j$;
3. $V(g) = \left( x_1^{-1} g^{n_1} x_1 \right) \cdots \left( x_r^{-1} g^{n_r} x_r \right) H'$.

<!-- unit: kind=theorem id=grp.extensions.transfer-into-central-subgroup check=attacked -->
**Theorem (the transfer into a central subgroup is a power map).** Let $H$ have finite index $n$ in $G$.

1. If $z \in Z(G) \cap H$ then $V(z) = z^n H'$.
2. If $H \le Z(G)$ then $H' = \lbrace e \rbrace$ and $V(g) = g^n$ for every $g \in G$. In particular $g \mapsto g^n$ is a homomorphism from $G$ to $H$.

The hypothesis in 2 is that $H$ is central, not merely abelian: [[grp.extensions.false-power-map-with-abelian-subgroup]].

## Proofs

<!-- unit: kind=proof id=grp.extensions.transfer.proof-change-the-transversal-and-reindex of=grp.extensions.transfer check=attacked -->
**Proof A of the theorem on the transfer: change the transversal and reindex.**

*Idea.* Changing a transversal member $t_i$ to $t_i k_i$ changes the factor at $i$ to $k_{g(i)}^{-1} h_i k_i$; multiplying over all $i$ in the abelian group $H/H'$, the $k$'s cancel because $i \mapsto g(i)$ is a permutation. The same reindexing gives the homomorphism property.

*The index $g(i)$ and part 1.* The left cosets $t_1 H, \dots, t_n H$ partition $G$ ([[grp.cosets.coset]]), so $g t_i$ lies in exactly one of them; that is $g(i)$. Then $g t_i \in t_{g(i)} H$ means $t_{g(i)}^{-1} g t_i \in H$, so $h_i \in H$. In terms of cosets, $g \cdot t_i H = t_{g(i)} H$, where $G$ acts on its left cosets by $g \cdot xH = gxH$ ([[grp.actions.coset-action]]). So $i \mapsto g(i)$ is the permutation by which $g$ acts on the cosets, written through their numbering; it is a bijection because acting by $g^{-1}$ undoes it. Since $(gg') \cdot t_i H = g \cdot (g' \cdot t_i H)$, we get $(gg')(i) = g(g'(i))$.

*The numbering does not matter.* Renumbering the transversal renumbers the factors $h_i$ in the same way, and their product in the abelian group $H/H'$ does not depend on the order of the factors.

*The transversal does not matter.* Let $t'_1, \dots, t'_n$ be a second left transversal, numbered so that $t'_i H = t_i H$ for each $i$; by the previous paragraph this numbering may be assumed. Then $k_i = t_i^{-1} t'_i$ lies in $H$, and $t'_i = t_i k_i$. Hence

$$g\, t'_i = g\, t_i\, k_i = t_{g(i)}\, h_i\, k_i = t'_{g(i)}\, \left( k_{g(i)}^{-1} h_i k_i \right),$$

using $t_{g(i)} = t'_{g(i)} k_{g(i)}^{-1}$. The element in brackets lies in $H$, and $t'_{g(i)} H = t_{g(i)} H$, so for the new transversal the index of $g$ at $i$ is again $g(i)$ and the factor is $\tilde h_i = k_{g(i)}^{-1} h_i k_i$. In $H/H'$, where factors may be reordered,

$$\tilde h_1 \cdots \tilde h_n\, H' = \left( \prod_{i=1}^{n} k_{g(i)} H' \right)^{-1} \left( \prod_{i=1}^{n} h_i H' \right) \left( \prod_{i=1}^{n} k_i H' \right) .$$

As $i$ runs over $1, \dots, n$, so does $g(i)$, by part 1; so $\prod_i k_{g(i)} H' = \prod_i k_i H'$, and the first and last factors cancel. The value is $h_1 \cdots h_n H'$, as before. This proves part 2.

*Part 3.* Let $g, g' \in G$, and write $g' t_i = t_{g'(i)} h'_i$ and $g t_j = t_{g(j)} h_j$. Then

$$(gg')\, t_i = g\, t_{g'(i)}\, h'_i = t_{g(g'(i))}\, h_{g'(i)}\, h'_i .$$

The element $h_{g'(i)} h'_i$ lies in $H$ and $g(g'(i)) = (gg')(i)$, so it is the factor of $gg'$ at $i$. Therefore

$$V(gg') = \prod_{i=1}^{n} h_{g'(i)} h'_i\, H' = \left( \prod_{i=1}^{n} h_{g'(i)} H' \right) \left( \prod_{i=1}^{n} h'_i H' \right) = \left( \prod_{j=1}^{n} h_j H' \right) \left( \prod_{i=1}^{n} h'_i H' \right) = V(g)\, V(g'),$$

where the second step reorders factors in the abelian group $H/H'$ and the third renames $j = g'(i)$, which runs over $1, \dots, n$ as $i$ does. $\blacksquare$

*Uses.* [[grp.cosets.coset]], [[grp.actions.coset-action]], [[grp.solvable.derived-subgroup]].
*Packaging.* Direct: two computations, each closed by reindexing a product along a permutation.

<!-- unit: kind=proof id=grp.extensions.transfer.proof-monomial-matrices of=grp.extensions.transfer check=attacked -->
**Proof B of parts 2 and 3: monomial matrices.**

*Idea.* Record the action of $g$ on the transversal as an $n \times n$ matrix with one entry from $H$ in each row and column. These matrices multiply like the elements of $G$; changing the transversal conjugates them by a diagonal matrix; and the product of the entries modulo $H'$ is a homomorphism, so it cannot see the conjugation.

*Monomial matrices.* Call a pair $(\sigma, a)$, with $\sigma$ a permutation of $\lbrace 1, \dots, n \rbrace$ and $a = (a_1, \dots, a_n)$ a list of elements of $H$, a *monomial matrix*; picture it as the $n \times n$ array with $a_i$ in row $\sigma(i)$ and column $i$ and blanks elsewhere. Multiply two of them as arrays are multiplied, where each entry of the product has only one non-blank term: the entry of $(\sigma, a)(\tau, b)$ in column $i$ is $a_{\tau(i)} b_i$, in row $\sigma(\tau(i))$. So

$$(\sigma, a)(\tau, b) = \left( \sigma \tau,\ (a_{\tau(1)} b_1, \dots, a_{\tau(n)} b_n) \right) .$$

This multiplication is associative: both bracketings of $(\sigma, a)(\tau, b)(\rho, c)$ give the permutation $\sigma\tau\rho$ and the entries $a_{\tau(\rho(i))} b_{\rho(i)} c_i$. (These pairs form the wreath product of $H$ by $S_n$, [[grp.products.wreath-product]]; only the multiplication rule is needed here.)

*The matrix of $g$.* Let $M(g) = (g, (h_1, \dots, h_n))$, writing $g$ also for the permutation $i \mapsto g(i)$. For $g' \in G$ write $g' t_i = t_{g'(i)} h'_i$, so that $M(g') = (g', (h'_1, \dots, h'_n))$. Then $(gg')\, t_i = g\, t_{g'(i)}\, h'_i = t_{g(g'(i))}\, h_{g'(i)}\, h'_i$, with $h_{g'(i)} h'_i \in H$ and $g(g'(i)) = (gg')(i)$ by part 1; so the factor of $gg'$ at $i$ is $h_{g'(i)} h'_i$, and that is the entry in column $i$ of $M(g) M(g')$. The permutations agree too, so $M(gg') = M(g) M(g')$.

*The product of the entries.* Let $\pi(\sigma, a) = a_1 \cdots a_n H' \in H/H'$. Then

$$\pi\big( (\sigma, a)(\tau, b) \big) = \prod_{i} a_{\tau(i)} b_i\, H' = \left( \prod_i a_i H' \right) \left( \prod_i b_i H' \right) = \pi(\sigma, a)\, \pi(\tau, b),$$

reordering in the abelian group $H/H'$ and using that $\tau$ is a permutation. Since $V(g) = \pi(M(g))$, part 3 follows: $V(gg') = \pi(M(g)M(g')) = \pi(M(g))\pi(M(g')) = V(g)V(g')$.

*Changing the transversal.* Let $t'_1, \dots, t'_n$ be a second left transversal, numbered so that $t'_i H = t_i H$ (renumbering a transversal only renumbers the factors, which does not change their product in the abelian group $H/H'$). Then $k_i = t_i^{-1} t'_i \in H$ and $t'_i = t_i k_i$, so $g\, t'_i = t_{g(i)}\, h_i\, k_i = t'_{g(i)}\, \left( k_{g(i)}^{-1} h_i k_i \right)$ with the bracket in $H$: the factor of $g$ at $i$ for the new transversal is $k_{g(i)}^{-1} h_i k_i$. Let $D = (\mathrm{id}, (k_1, \dots, k_n))$ and $\bar D = (\mathrm{id}, (k_1^{-1}, \dots, k_n^{-1}))$. By the multiplication rule, $\bar D M(g) D$ has permutation $g$ and entry $k_{g(i)}^{-1} h_i k_i$ in column $i$, the factor just found. So the new matrix of $g$ is $\bar D M(g) D$, and

$$\pi(\bar D M(g) D) = \pi(\bar D)\, \pi(M(g))\, \pi(D) = \pi(M(g)),$$

because $\pi(\bar D)\pi(D) = \pi(\bar D D) = \pi(\mathrm{id}, (e, \dots, e)) = H'$ and $H/H'$ is abelian. This is part 2. $\blacksquare$

*Uses.* Part 1 of [[grp.extensions.transfer]] (proved in Proof A, from [[grp.actions.coset-action]]), [[grp.cosets.coset]] (for $k_i = t_i^{-1} t'_i \in H$), [[grp.solvable.derived-subgroup]], and for the remark [[grp.products.wreath-product]]. The two one-line computations of the factors (of $gg'$, and of $g$ for a new transversal) are made here; they are the same as in Proof A.
*Packaging.* Direct: factor $V$ as $\pi \circ M$ and check that each factor is multiplicative.

**Comparing the two proofs.** They make the same two computations: the factor of $gg'$ at $i$ is $h_{g'(i)} h'_i$, and changing $t_i$ to $t_i k_i$ changes the factor to $k_{g(i)}^{-1} h_i k_i$. By the standard of this library they are one idea in two packagings. What Proof B adds is the shape of the argument: $V$ is the composite $G \to H \wr S_n \to H/H'$ of two homomorphisms, the first being the action of $G$ on the transversal and the second a "determinant" that multiplies the entries; independence of the transversal becomes the fact that a homomorphism into an abelian group takes the same value on conjugate elements. Proof A hides that structure but needs no new objects. Proof B is the one that generalises: with $H$ acting linearly instead of being a group of entries, $M$ becomes the matrix of an induced representation, and $\pi$ its determinant; this cluster's lessons on representations ([[grp.extensions.linear-representation]], [[grp.extensions.character]]) do not develop induction. No proof by a genuinely different idea is known to the writer of this lesson.

<!-- unit: kind=proof id=grp.extensions.transfer-cycle-formula.proof-telescope-along-each-cycle of=grp.extensions.transfer-cycle-formula check=attacked -->
**Proof A of the cycle formula: the factors telescope along each cycle.**

*Idea.* Along one cycle of $g$, the factors $h_i$ chain together: multiplying them in the right order gives exactly the conjugate of $g^{n_j}$ by the transversal member at the start of the cycle.

Fix a left transversal $t_1, \dots, t_n$. The cycles of the permutation $i \mapsto g(i)$ of part 1 of [[grp.extensions.transfer]] partition $\lbrace 1, \dots, n \rbrace$, which gives part 1 of the cycle formula. Take one cycle, of length $m = n_j$, and write it $i_0, i_1, \dots, i_{m-1}$ with $i_{k+1} = g(i_k)$ and $g(i_{m-1}) = i_0$. We show by induction on $k$, for $0 \le k \le m$, that

$$g^k\, t_{i_0} = t_{i_k}\, h_{i_{k-1}} h_{i_{k-2}} \cdots h_{i_0}, \qquad \text{with } i_m = i_0 .$$

For $k = 0$ both sides are $t_{i_0}$ (the product is empty). If it holds for $k < m$, multiply on the left by $g$ and use $g t_{i_k} = t_{i_{k+1}} h_{i_k}$: $g^{k+1} t_{i_0} = t_{i_{k+1}} h_{i_k} h_{i_{k-1}} \cdots h_{i_0}$. At $k = m$ this reads $g^m t_{i_0} = t_{i_0} h_{i_{m-1}} \cdots h_{i_0}$, so

$$t_{i_0}^{-1}\, g^{m}\, t_{i_0} = h_{i_{m-1}} \cdots h_{i_1} h_{i_0} \in H .$$

A cycle is the same whichever of its members is listed first, so we may choose $i_0$ with $t_{i_0} H = x_j H$, the coset of the given element $x_j$. Then $x_j = t_{i_0} k$ with $k \in H$, so $x_j^{-1} g^m x_j = k^{-1} (t_{i_0}^{-1} g^m t_{i_0}) k$ lies in $H$, which is part 2, and it lies in the same coset of $H'$ as $t_{i_0}^{-1} g^m t_{i_0}$ because $H/H'$ is abelian. Multiplying over the cycles, and reordering in $H/H'$, the product of all the factors $h_1 \cdots h_n H'$ is the product over the cycles of $x_j^{-1} g^{n_j} x_j H'$. That is part 3. $\blacksquare$

*Uses.* [[grp.extensions.transfer]] (part 1 and the definition of $V$; not part 2), [[grp.solvable.derived-subgroup]].
*Packaging.* Direct, with an induction on the position in a cycle.

<!-- unit: kind=proof id=grp.extensions.transfer-cycle-formula.proof-choose-the-transversal-along-the-cycles of=grp.extensions.transfer-cycle-formula check=attacked -->
**Proof B of the cycle formula: choose a transversal adapted to $g$.**

*Idea.* Since $V(g)$ does not depend on the transversal, pick the one in which $g$ carries each member to the next member with nothing left behind, except once per cycle.

For the cycle through $x_j H$, its $n_j$ cosets are $x_j H, g x_j H, \dots, g^{n_j - 1} x_j H$, all different, and $g^{n_j} x_j H = x_j H$; that is what it means for $x_j H$ to lie in a cycle of length $n_j$. So $x_j^{-1} g^{n_j} x_j \in H$, which is part 2; and these cosets, over all cycles, are each coset of $H$ exactly once, which gives part 1. Take as transversal the elements $g^k x_j$ for $0 \le k < n_j$ and $1 \le j \le r$. For $k < n_j - 1$, $g \cdot g^k x_j = g^{k+1} x_j$ is again a member, so the factor left behind is $e$. For $k = n_j - 1$,

$$g \cdot g^{n_j - 1} x_j = g^{n_j} x_j = x_j \left( x_j^{-1} g^{n_j} x_j \right),$$

so the factor is $x_j^{-1} g^{n_j} x_j$. The product of all factors is therefore the product of these, one for each cycle, and by part 2 of [[grp.extensions.transfer]] it computes $V(g)$ whatever transversal was used to define it. $\blacksquare$

*Uses.* [[grp.extensions.transfer]], parts 1 and 2.
*Packaging.* Direct.

The two proofs differ in what they need and what they give. Proof B is shorter, but it leans on the independence of the transversal. Proof A uses only the definition and gives more: for every transversal, the factors along a cycle, multiplied in the order opposite to the cycle, give exactly an element of $H$ conjugate in $H$ to $x_j^{-1} g^{n_j} x_j$, before any passage to $H/H'$.

<!-- unit: kind=proof id=grp.extensions.transfer-into-central-subgroup.proof-conjugates-of-central-elements of=grp.extensions.transfer-into-central-subgroup check=attacked -->
**Proof of the theorem on central subgroups.**

*Idea.* A central element is moved by nothing: it fixes every coset and leaves itself behind each time; and conjugating a central element gives it back.

*Part 1.* Let $z \in Z(G) \cap H$. For each $i$, $z t_i = t_i z$ with $z \in H$, so $z(i) = i$ and the factor at $i$ is $h_i = z$. Hence $V(z) = z^n H'$.

*Part 2.* If $H \le Z(G)$ then $H$ is abelian, so every commutator of elements of $H$ is $e$ and $H' = \lbrace e \rbrace$; then $H/H'$ is $H$ itself. Let $g \in G$ and use [[grp.extensions.transfer-cycle-formula]]: $V(g)$ is the product of the elements $c_j = x_j^{-1} g^{n_j} x_j$, each of which lies in $H$ and so is central in $G$. A central element equals each of its conjugates, so $g^{n_j} = x_j c_j x_j^{-1} = c_j$. Hence

$$V(g) = g^{n_1} g^{n_2} \cdots g^{n_r} = g^{n_1 + \dots + n_r} = g^{n} .$$

Since $V$ is a homomorphism ([[grp.extensions.transfer]], part 3), so is $g \mapsto g^n$, and its values lie in $H$. $\blacksquare$

*Uses.* [[grp.extensions.transfer]], [[grp.extensions.transfer-cycle-formula]], [[grp.solvable.commutator]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.extensions.eg-transfer-from-the-integers check=attacked,script -->
**Example (an infinite group: the integers over the multiples of $n$).** Let $G = \mathbb{Z}$ under addition and $H = n\mathbb{Z}$, of index $n \ge 1$, with transversal $0, 1, \dots, n-1$. Written additively, the defining equation is $a + t_i = t_{a(i)} + h_i$. For $a \in \mathbb{Z}$ and $0 \le i \le n-1$, let $j$ be the remainder of $a + i$ on division by $n$; then $a + i = j + (a + i - j)$ with $a + i - j \in n\mathbb{Z}$, so that is the factor. As $i$ runs over $0, \dots, n-1$, the remainders $j$ run over $0, \dots, n-1$ in some order, so the sum of the factors is

$$\sum_{i=0}^{n-1} (a + i) - \sum_{j=0}^{n-1} j = na .$$

So $V(a) = na$. This is the theorem on central subgroups, written additively: $H$ is central because $G$ is abelian. Here $V$ is a bijection from $\mathbb{Z}$ onto $n\mathbb{Z}$, so the transfer is an isomorphism. For $n \ge 2$, where $H \ne G$, this is possible only because $G$ is infinite (Exercise 7); for $n = 1$ the transfer from any group to itself is its quotient map $G \to G/G'$, here the identity.

<!-- unit: kind=example id=grp.extensions.eg-transfer-from-s4-to-d4 check=attacked,script -->
**Example (a non-abelian subgroup: $S_4$ over $D_4$).** Let $G = S_4$ and $H = D_4 = \langle (1\,2\,3\,4), (1\,3) \rangle$, of order $8$ and index $3$. It is the stabiliser of the splitting of $\lbrace 1, 2, 3, 4 \rbrace$ into the pairs $\lbrace 1, 3 \rbrace, \lbrace 2, 4 \rbrace$, written $13|24$. Its derived subgroup is $H' = \lbrace e, (1\,3)(2\,4) \rbrace$, the subgroup generated by the square of the rotation ([[grp.solvable.eg-derived-subgroup-of-dihedral-groups]]), so $H/H'$ has four elements: the cosets $\lbrace e, (1\,3)(2\,4) \rbrace$, $\lbrace (1\,3), (2\,4) \rbrace$, $\lbrace (1\,2\,3\,4), (1\,4\,3\,2) \rbrace$ and $\lbrace (1\,2)(3\,4), (1\,4)(2\,3) \rbrace$.

Here $H/H'$ matters: $H$ is not abelian, and a product of factors in $H$ depends on their order (see the false statement below). The left cosets of $H$ correspond to the three splittings $13|24$, $12|34$, $14|23$, the coset $xH$ corresponding to the image of $13|24$ under $x$.

*The transfer of $(1\,2)$.* The transposition $(1\,2)$ sends $13|24$ to $23|14$, fixes $12|34$, and sends $14|23$ to $24|13$. So it has one fixed coset and one cycle of length $2$. For the fixed coset take $x = (2\,3)$, which carries $13|24$ to $12|34$; the factor is $(2\,3)(1\,2)(2\,3) = (1\,3)$. For the cycle of length $2$ take $x = e$; the factor is $(1\,2)^2 = e$. By [[grp.extensions.transfer-cycle-formula]], $V((1\,2)) = (1\,3) H'$.

*All values.* $V$ is a homomorphism into an abelian group, so it factors through $S_4/S_4' = S_4/A_4$, a group of order $2$ ([[grp.solvable.abelianisation-universal-property]], [[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]). It is therefore trivial on $A_4$ and constant on the odd permutations, where it takes the value $V((1\,2))$:

$$V(g) = \begin{cases} H' & g \text{ even}, \\ (1\,3) H' = \lbrace (1\,3), (2\,4) \rbrace & g \text{ odd}. \end{cases}$$

The image has order $2$, inside a group $H/H'$ of order $4$.

<!-- unit: kind=false-statement id=grp.extensions.false-transfer-without-abelianising check=attacked,script -->
**False: "the product $h_1 h_2 \cdots h_n$ in $H$ itself does not depend on the transversal."**

*Why it is tempting.* The coset $h_1 \cdots h_n H'$ does not depend on it, and when $H$ is abelian there is no difference.

*Witness.* $G = H = S_3$, so $n = 1$ and a transversal is a single element $t$. The equation $g t = t h_1$ gives $h_1 = t^{-1} g t$. For $g = (1\,2)$, the transversal $t = e$ gives $h_1 = (1\,2)$ and the transversal $t = (1\,3)$ gives $h_1 = (1\,3)(1\,2)(1\,3) = (2\,3)$. For $n > 1$ even the order of the factors matters: in $S_4$ over $D_4$, with transversal $e, (2\,3), (3\,4)$ and $g = (1\,2\,3)$, the factors are $(1\,3)$, $(1\,2)(3\,4)$, $(1\,2\,3\,4)$, whose product in this order is $(1\,3)(2\,4)$ and in the opposite order is $e$.

*Where the argument fails.* In Proof A the new factor is $k_{g(i)}^{-1} h_i k_i$, and the $k$'s cancel only after the factors are reordered, which is allowed in $H/H'$ and not in $H$. For $n = 1$ the transfer is the quotient map $G \to G/G'$, and the witness shows two elements, $(1\,2)$ and $(2\,3)$, of the same coset of $G' = A_3$.

<!-- unit: kind=false-statement id=grp.extensions.false-transfer-restricts-to-projection check=attacked,script -->
**False: "on $H$, the transfer is the quotient map $h \mapsto hH'$."**

*Why it is tempting.* For $h \in H$ one may take $t_1 = e$, and then $h t_1 = t_1 h$, so the first factor is $h$ itself. It is tempting to think the other factors are $e$.

*Witness.* $G = C_4 = \lbrace 0, 1, 2, 3 \rbrace$ under addition modulo $4$, $H = \lbrace 0, 2 \rbrace$, transversal $0, 1$. For $h = 2$: $2 + 0 = 0 + 2$ and $2 + 1 = 1 + 2$, so both factors are $2$ and $V(2) = 2 + 2 = 0$, while the quotient map sends $2$ to the non-trivial element of $H/H' = H$. The Klein group $V_4$ with $H$ of order $2$ behaves the same way. Order $4$ is the least: a group of order $1$, $2$ or $3$ has no subgroup other than $\lbrace e \rbrace$ and itself, and for those two the two maps agree (both trivial, or both the quotient map with $n = 1$).

*Where the argument fails.* The other factors are $h_i = t_{h(i)}^{-1} h t_i$, which are $e$ only if $h t_i = t_{h(i)}$. Here $H$ is central of index $2$, so $V(h) = h^2$ by [[grp.extensions.transfer-into-central-subgroup]]: each coset leaves $h$ behind.

<!-- unit: kind=false-statement id=grp.extensions.false-power-map-with-abelian-subgroup check=attacked,script -->
**False: "if $G$ has an abelian subgroup of index $n$, then $g \mapsto g^n$ is a homomorphism."**

*Why it is tempting.* The proof of the central case uses $H' = \lbrace e \rbrace$, which needs only that $H$ is abelian.

*Witness.* $G = S_3$ with $H = A_3$, abelian of index $2$. Then $(1\,2)^2 (1\,3)^2 = e$, but $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3\,2)^2 = (1\,2\,3) \ne e$. So $g \mapsto g^2$ is not a homomorphism.

*Where the argument fails.* The cycle formula gives $V(g)$ as a product of conjugates $x_j^{-1} g^{n_j} x_j$, and these equal $g^{n_j}$ only when they are central. Here $g = (1\,2\,3)$ fixes both cosets of $A_3$; with transversal $e, (1\,2)$ the factors are $(1\,2\,3)$ and $(1\,2)(1\,2\,3)(1\,2) = (1\,3\,2)$, so $V(g) = e \ne g^2$. In fact this transfer is trivial: it is a homomorphism from $S_3$ to an abelian group of order $3$, and the abelianisation of $S_3$ has order $2$.

## Exercises

<!-- unit: kind=exercise id=x.grp.extensions.transfer.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ let $H = \langle i \rangle$. Compute the transfer $V \colon Q_8 \to H/H'$ on all eight elements, and give its image and kernel. Then compute the transfer from $Q_8$ to $Z(Q_8)$.

<details>
<summary>Solution</summary>

**Answer.** $V(\pm 1) = V(\pm i) = 1$ and $V(\pm j) = V(\pm k) = -1$. The image is $\lbrace 1, -1 \rbrace$ and the kernel is $\langle i \rangle$. The transfer from $Q_8$ to $Z(Q_8) = \lbrace 1, -1 \rbrace$ is trivial.

$H = \lbrace 1, i, -1, -i \rbrace$ is cyclic, hence abelian, so $H' = \lbrace 1 \rbrace$ and $V$ takes values in $H$. It has index $2$; take the transversal $1, j$.

*$V(i)$.* $i \cdot 1 = 1 \cdot i$, factor $i$. $i \cdot j = k$, and $k = j \cdot (j^{-1} k) = j \cdot (-jk) = j \cdot (-i)$, factor $-i$. So $V(i) = i \cdot (-i) = -i^2 = 1$.

*$V(j)$.* $j \cdot 1 = j \cdot 1$, factor $1$. $j \cdot j = -1 = 1 \cdot (-1)$, factor $-1$. So $V(j) = -1$.

Since $V$ is a homomorphism, $V(k) = V(ij) = V(i)V(j) = -1$, $V(-1) = V(i)^2 = 1$, and $V(-g) = V(-1)V(g) = V(g)$ for every $g$. The kernel contains $\pm 1, \pm i$ and nothing else.

*Into the centre.* $Z(Q_8) = \lbrace 1, -1 \rbrace$ has index $4$, so $V(g) = g^4$ by the theorem on central subgroups, and every element of $Q_8$ has order dividing $4$. So the transfer is trivial.

**Techniques.** None from the registry. The statement names the transfer, so nothing has to be chosen: its values on the generators $i$ and $j$ are computed from the definition, the rest follow from the homomorphism property, and the second part reads off the power-map form.

**Where else.** The same computation for the dihedral group of order $8$ is Exercise 3. The power-map form for a central subgroup is used in [[grp.extensions.derived-exponent-divides-index]] and in Exercise 14.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $G = \langle g \rangle$ be cyclic of order $12$ and $H = \langle g^3 \rangle$. Find $V(g^k)$ for every $k$, the image of $V$ and its kernel.

<details>
<summary>Solution</summary>

**Answer.** $V(g^k) = g^{3k}$. The image is $H$ and the kernel is $\langle g^4 \rangle = \lbrace e, g^4, g^8 \rbrace$.

$H$ has order $4$ and index $3$. $G$ is abelian, so $H$ is central, and by the theorem on central subgroups $V(x) = x^3$ for every $x$, so $V(g^k) = g^{3k}$. As a check from the definition with transversal $e, g, g^2$: $g \cdot e = g$ and $g \cdot g = g^2$ leave $e$ behind, and $g \cdot g^2 = g^3 = e \cdot g^3$ leaves $g^3$, so $V(g) = g^3$.

The image is $\lbrace g^{3k} \rbrace = \langle g^3 \rangle = H$. The kernel is the set of $g^k$ with $g^{3k} = e$, that is $12 \mid 3k$, that is $4 \mid k$.

**Techniques.** None from the registry. The answer is read off the power-map form of the transfer, [[grp.extensions.transfer-into-central-subgroup]].

**Where else.** The additive form of the same computation is [[grp.extensions.eg-transfer-from-the-integers]]. For an abelian group the transfer to any subgroup of index $n$ is $x \mapsto x^n$; Exercise 12 uses this for the units modulo a prime.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** In $D_4 = \langle r, s \rangle$ with $r = (1\,2\,3\,4)$ and $s = (2\,4)$, let $K = \lbrace e, r^2, s, r^2 s \rbrace$. Compute $V(r)$, $V(s)$ and $V(rs)$ for the transfer $D_4 \to K/K'$, and find the kernel of $V$.

<details>
<summary>Solution</summary>

**Answer.** $V(r) = r^2$, $V(s) = r^2$, $V(rs) = e$. The kernel is $\lbrace e, r^2, rs, r^3 s \rbrace = \lbrace e, (1\,3)(2\,4), (1\,2)(3\,4), (1\,4)(2\,3) \rbrace$.

$K = \lbrace e, (1\,3)(2\,4), (2\,4), (1\,3) \rbrace$ is a Klein four-group, abelian, so $K' = \lbrace e \rbrace$. It has index $2$; take the transversal $e, r$. Recall $s r s = r^{-1}$, so $r^{-1} s = s r$ and $r^{-1} s r = s r^2$.

*$V(r)$.* $r \cdot e = r \cdot e$, factor $e$; $r \cdot r = r^2 = e \cdot r^2$, factor $r^2$. So $V(r) = r^2$.

*$V(s)$.* $s \in K$ fixes both cosets, since $K$ is normal. $s \cdot e = e \cdot s$, factor $s$; $s \cdot r = r \cdot (r^{-1} s r) = r \cdot s r^2$, factor $s r^2$. So $V(s) = s \cdot s r^2 = r^2$.

*$V(rs)$.* $V(rs) = V(r)V(s) = r^4 = e$.

So $V$ maps onto $\lbrace e, r^2 \rbrace$ and its kernel has order $4$. It contains $r^2$ (since $V(r^2) = V(r)^2 = e$) and $rs$, hence $rs \cdot r^2 = r^3 s$, and so it is $\lbrace e, r^2, rs, r^3 s \rbrace$. In permutations, $rs = (1\,2)(3\,4)$ and $r^3 s = (1\,4)(2\,3)$.

**Techniques.** None from the registry. The transfer named in the statement is computed on generators from the definition and extended by the homomorphism property.

**Where else.** The restriction of a transfer to a normal subgroup is a product of conjugates (Exercise 11), which is what the computation of $V(s)$ shows. A transfer into a subgroup of index $2$ is studied in Exercise 5.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** Let $G$ be a group with $G' = G$. True or false: for every subgroup $H$ of finite index in $G$, the transfer $G \to H/H'$ is trivial.

<details>
<summary>Solution</summary>

**Answer.** True.

The transfer is a homomorphism from $G$ to the abelian group $H/H'$. Every homomorphism to an abelian group factors through $G/G'$ ([[grp.solvable.abelianisation-universal-property]]), which here is trivial. So the transfer is trivial. For instance, $A_5$ is perfect ([[grp.solvable.perfect-group]]), so the transfer from $A_5$ to $A_4/A_4'$, a group of order $3$, is trivial, although $A_4/A_4'$ is not.

**Techniques.** [[tech.abelianise]]. The question about a homomorphism into an abelian group is pushed into $G/G'$.

**Where else.** The same reasoning shows in [[grp.extensions.eg-transfer-from-s4-to-d4]] that a transfer out of $S_4$ factors through $S_4/A_4$, and it is the second check in Exercise 10. The transfer is useful exactly when it is not trivial, which is why theorems built on it, such as [[grp.extensions.burnside-normal-complement]], produce normal subgroups of groups that are far from perfect.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** Let $H$ be a subgroup of index $2$ in $G$. True or false: $V(g) = g^2 H'$ for every $g \in G$.

<details>
<summary>Solution</summary>

**Answer.** False. It holds for $g \notin H$ and can fail for $g \in H$.

*For $g \notin H$.* Take the transversal $e, g$. Then $g \cdot e = g \cdot e$ leaves $e$ behind. Next, $g^2 \in H$: otherwise $g^2 H = gH$, which gives $g \in H$. So $g \cdot g = g^2 = e \cdot g^2$ leaves $g^2$ behind, and $V(g) = g^2 H'$.

*For $g \in H$.* With transversal $e, t$, where $t \notin H$: $H$ has index $2$, so it is normal, and $g$ fixes both cosets. The factors are $g$ and $t^{-1} g t$, so $V(g) = g\, t^{-1} g t\, H'$, which need not be $g^2 H'$.

*Witness.* $G = S_3$, $H = A_3$, $H' = \lbrace e \rbrace$, $t = (1\,2)$, $g = (1\,2\,3)$. Then $t^{-1} g t = (1\,3\,2)$ and $V(g) = (1\,2\,3)(1\,3\,2) = e$, while $g^2 = (1\,3\,2) \ne e$.

**Techniques.** None from the registry. The value of the transfer named in the statement is computed from the definition, with a transversal chosen to contain $g$.

**Where else.** The cycle formula in general, [[grp.extensions.transfer-cycle-formula]]: here $g \notin H$ swaps the two cosets and $g \in H$ fixes both. The witness is also the witness of [[grp.extensions.false-power-map-with-abelian-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.06 form=true-false marking=rule level=3 check=attacked -->
**Exercise 6.** Define a second map using right cosets: for a right transversal $r_1, \dots, r_n$ of $H$ (so $G$ is the disjoint union of $H r_1, \dots, H r_n$), write $r_i\, g = h_i\, r_{\sigma(i)}$ with $h_i \in H$, and put $V_R(g) = h_1 \cdots h_n H'$. True or false: there is a group $G$, a subgroup $H$ of finite index and an element $g$ with $V_R(g) \ne V(g)$.

<details>
<summary>Solution</summary>

**Answer.** False: $V_R(g) = V(g)$ always.

Take inverses in $r_i\, g = h_i\, r_{\sigma(i)}$: $g^{-1} r_i^{-1} = r_{\sigma(i)}^{-1} h_i^{-1}$. Put $t_i = r_i^{-1}$. Since $(H r)^{-1} = r^{-1} H$, inversion carries the right cosets of $H$ to the left cosets, so $t_1, \dots, t_n$ is a left transversal of $H$. The equation reads $g^{-1} t_i = t_{\sigma(i)}\, h_i^{-1}$: for the left transversal $t_1, \dots, t_n$, the factor of $g^{-1}$ at $i$ is $h_i^{-1}$. So

$$V(g^{-1}) = h_1^{-1} \cdots h_n^{-1} H' = \left( h_1 \cdots h_n H' \right)^{-1} = V_R(g)^{-1},$$

reordering in the abelian group $H/H'$. Since $V$ is a homomorphism, $V(g^{-1}) = V(g)^{-1}$, so $V_R(g) = V(g)$. In particular $V_R(g)$ does not depend on the right transversal either.

**Techniques.** [[tech.check-well-definedness]]. Two recipes for the same object are compared by turning one into the other.

**Where else.** The same trick, inversion swapping left and right cosets, shows that the numbers of left and of right cosets of a subgroup are equal ([[grp.cosets.index]]). Changing the transversal inside one recipe is part 2 of [[grp.extensions.transfer]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** (a) Find a finite group $G$ and a subgroup $H \ne G$ such that the transfer $G \to H/H'$ is injective, or show that none exists. (b) The same with $G$ infinite.

<details>
<summary>Solution</summary>

**Answer.** (a) None exists. (b) $G = \mathbb{Z}$, $H = 2\mathbb{Z}$.

(a) If $V \colon G \to H/H'$ is injective then $|G| \le |H/H'| \le |H|$. But $H \ne G$ and $G$ is finite, so $|H| < |G|$, a contradiction.

(b) By [[grp.extensions.eg-transfer-from-the-integers]], the transfer from $\mathbb{Z}$ to $2\mathbb{Z}$ is $a \mapsto 2a$, which is injective (and onto, so an isomorphism).

**Techniques.** None from the registry. Part (a) compares orders; part (b) reads off an example.

**Where else.** Counting shows that a finite group has no injective homomorphism to a proper subgroup at all; the infinite case is the one where a group can be isomorphic to a proper subgroup, as $\mathbb{Z} \cong 2\mathbb{Z}$. Compare [[grp.extensions.false-transfer-restricts-to-projection]], where $V$ fails to be injective already on $H$.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.08 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 8.** The proof that $V$ is a homomorphism ends as follows, where $g t_j = t_{g(j)} h_j$ and $g' t_i = t_{g'(i)} h'_i$, and the factor of $gg'$ at $i$ has been found to be $h_{g'(i)} h'_i$. Supply the missing expression and the reason for the equality just before it.

$$V(gg') = \prod_{i=1}^{n} h_{g'(i)} h'_i\, H' = \left( \prod_{i=1}^{n} h_{g'(i)} H' \right) \left( \prod_{i=1}^{n} h'_i H' \right) = \underline{\qquad\qquad} = V(g)\, V(g') .$$

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $\left( \prod_{j=1}^{n} h_j H' \right) \left( \prod_{i=1}^{n} h'_i H' \right)$.

The reason: as $i$ runs over $1, \dots, n$, so does $j = g'(i)$, because $i \mapsto g'(i)$ is a permutation (part 1 of [[grp.extensions.transfer]]). So the first product has the same factors as $\prod_j h_j H'$, in another order, and in the abelian group $H/H'$ the order does not matter. The equality before it also uses that $H/H'$ is abelian, to separate the $h$'s from the $h'$'s.

**Techniques.** None from the registry. The step reindexes a product along a permutation.

**Where else.** The same reindexing closes the proof that $V$ does not depend on the transversal ([[grp.extensions.transfer.proof-change-the-transversal-and-reindex]]) and the proof that the product of the entries of monomial matrices is multiplicative ([[grp.extensions.transfer.proof-monomial-matrices]]).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $t_1, \dots, t_n$ be a left transversal of $H$ in $G$, with $g t_i = t_{g(i)} h_i$. The lines below, in the right order, prove that $V(g)$ does not depend on the transversal. Two lines do not belong. Give the order and name the two lines.

- **A.** In the abelian group $H/H'$, the product $\tilde h_1 \cdots \tilde h_n H'$ is $\left( \prod_i k_{g(i)} H' \right)^{-1} \left( \prod_i h_i H' \right) \left( \prod_i k_i H' \right)$.
- **B.** Let $t'_1, \dots, t'_n$ be a second left transversal, numbered so that $t'_i H = t_i H$ for each $i$.
- **C.** Since $H$ is normal in $G$, $k_{g(i)}^{-1} h_i k_i = h_i$.
- **D.** Therefore $g t'_i = g t_i k_i = t_{g(i)} h_i k_i = t'_{g(i)} \left( k_{g(i)}^{-1} h_i k_i \right)$.
- **E.** As $i$ runs over $1, \dots, n$ so does $g(i)$, so the first and last products in that expression are inverse to each other and cancel, leaving $h_1 \cdots h_n H'$.
- **F.** Then $k_i = t_i^{-1} t'_i$ lies in $H$, and $t'_i = t_i k_i$.
- **G.** The element in brackets lies in $H$, so with the new transversal the index of $g$ at $i$ is again $g(i)$ and the factor is $\tilde h_i = k_{g(i)}^{-1} h_i k_i$.
- **H.** Hence $\tilde h_i = h_i$ for every $i$, so even the product in $H$ is unchanged.

<details>
<summary>Solution</summary>

**Answer.** B, F, D, G, A, E. Lines C and H do not belong.

B introduces the second transversal and its numbering. F defines $k_i$, which needs that numbering. D uses $t'_i = t_i k_i$ from F, and the step $t_{g(i)} = t'_{g(i)} k_{g(i)}^{-1}$ from the same line. G reads the factor off D. A needs the $\tilde h_i$ of G. E finishes A.

Line C is false: $H$ need not be normal, and even when it is, conjugating $h_i$ by $k_i$ and by $k_{g(i)}^{-1}$ need not give $h_i$ back. Line H draws a false conclusion from it: the product in $H$ can change, as [[grp.extensions.false-transfer-without-abelianising]] shows.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** The same pattern (change the representatives, compute the change, see it cancel in an abelian group) shows that the class of a factor set does not depend on the section, [[grp.extensions.factor-set]], and that the commutator of two lifts in a central extension does not depend on the lifts, [[grp.extensions.commutator-pairing]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.10 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 10.** Let $G = A_4$, $H = V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, with transversal $e$, $t = (1\,2\,3)$, $t^2 = (1\,3\,2)$, and $a = (1\,2)(3\,4)$. The computation below concludes that $V(a) = a$. Exactly one step is wrong. Which, and why? What is $V(a)$?

> (1) $a \in H$ and $H$ is normal in $A_4$, so $a$ fixes every left coset of $H$.
> (2) $a \cdot e = e \cdot a$, so the first factor is $a$.
> (3) $a \cdot t = (t a t^{-1})\, t$, and $t a t^{-1} \in H$, so the second factor is $t a t^{-1} = (1\,4)(2\,3)$.
> (4) $a \cdot t^2 = t^2\, (t^{-2} a t^2)$, so the third factor is $t^{-2} a t^2 = t a t^{-1} = (1\,4)(2\,3)$.
> (5) $H$ is abelian, so $H' = \lbrace e \rbrace$ and $V(a) = a \cdot \left( (1\,4)(2\,3) \right)^2 = a$.

<details>
<summary>Solution</summary>

**Answer.** Step (3). $V(a) = e$.

The equation in step (3) is false. Its right side is $(t a t^{-1})\, t = t a$, and $t a \ne a t$: here $a t = (2\,4\,3)$ while $t a = (1\,3\,4)$. The definition asks for $a t = t\, h$ with $h \in H$: the transversal member on the left and the factor on the right. The correct rewriting is $a t = t\, (t^{-1} a t)$, so the factor is $h = t^{-1} a t$, which relabels the entries of $a$ by $t^{-1}$ and gives $(1\,3)(2\,4)$. The element $t a t^{-1}$ that step (3) records is what the right-coset recipe $r_i\, g = h_i\, r_{\sigma(i)}$ of Exercise 6 attaches to the member $t$, through the true equation $t\, a = (t a t^{-1})\, t$: step (3) has in effect multiplied in the wrong order, $t a$ in place of $a t$. Step (4) is correct: its equation holds because $t^2 t^{-2} = e$, and $t^{-2} a t^2 = t a t^{-1}$ because $t^{-2} = t$ and $t^2 = t^{-1}$. Steps (1), (2) and (5) are correct as well: $a \in H$ and $H$ is normal, so $a t H = t (t^{-1} a t) H = t H$; and step (5) multiplies the factors it is given. With the correct second factor,

$$V(a) = (1\,2)(3\,4) \cdot (1\,3)(2\,4) \cdot (1\,4)(2\,3) = e .$$

A second check, without computing: $A_4' = V_4$, so $A_4/A_4'$ has order $3$, and every homomorphism from $A_4$ to the group $H$ of order $4$ factors through it and is trivial. So $V(a) = e$ is forced, and the flawed answer $a$ could not be right.

**Techniques.** [[tech.abelianise]], for the second check.

**Where else.** Mixing the left and right recipes is a common error in transfer computations: step (3) records the factor that the right-coset recipe attaches to $t$, while steps (2) and (4) follow the left one. Exercise 6 shows that the right-coset recipe used consistently gives the same map. The second check is the reasoning of Exercise 4.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** (a) Let $H$ be a normal subgroup of finite index $n$ in $G$, with left transversal $t_1, \dots, t_n$. Prove that for $h \in H$,

$$V(h) = \left( t_1^{-1} h t_1 \right) \left( t_2^{-1} h t_2 \right) \cdots \left( t_n^{-1} h t_n \right) H' .$$

(b) Compute the transfer from $S_4$ to its normal subgroup $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ on the elements of $V_4$.

<details>
<summary>Solution</summary>

(a) Let $h \in H$. For each $i$, $t_i^{-1} h t_i \in H$ because $H$ is normal, and

$$h\, t_i = t_i \left( t_i^{-1} h t_i \right) .$$

So $h t_i \in t_i H$, the index of $h$ at $i$ is $i$ itself, and the factor is $t_i^{-1} h t_i$. Multiplying the factors gives the formula.

(b) **Answer.** $V(h) = e$ for every $h \in V_4$.

$V_4$ is abelian, so $V_4' = \lbrace e \rbrace$, and it has index $6$. The six permutations fixing $4$ form a transversal: two of them in the same coset would differ by an element of $V_4$ fixing $4$, and only $e$ is such. As $t$ runs over these six, $t^{-1} h t$ runs over the conjugates of $h$ by $S_3$. For $h \ne e$, conjugation by the permutations fixing $4$ permutes the three non-identity elements of $V_4$ transitively (conjugating relabels the entries, and the three elements correspond to the three ways to pair $4$ with one of $1, 2, 3$), with stabilisers of order $2$; so each of them appears exactly twice. The product is $\left( (1\,2)(3\,4) \cdot (1\,3)(2\,4) \cdot (1\,4)(2\,3) \right)^2 = e^2 = e$. For $h = e$ the value is $e$.

**Techniques.** None from the registry. Part (a) reads the factors off the definition, using normality; part (b) counts how often each conjugate occurs.

**Where else.** Part (a) with $H \le Z(G)$ gives part 1 of [[grp.extensions.transfer-into-central-subgroup]] in that case, and the same computation ($z t_i = t_i z$) proves part 1 in general; Exercise 3 computes $V(s)$ in this way. Part (b) also follows from the abelianisation: a transfer out of $S_4$ factors through $S_4/A_4$, so it is trivial on $V_4 \le A_4$ ([[grp.extensions.eg-transfer-from-s4-to-d4]] uses the same reasoning).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $p$ be an odd prime, $G$ the group of non-zero remainders modulo $p$ under multiplication, $H = \lbrace 1, -1 \rbrace$ and $n = (p-1)/2$. For $g \in G$ let $\mu(g)$ be the number of $i \in \lbrace 1, \dots, n \rbrace$ for which the remainder of $gi$ modulo $p$ is greater than $n$.

(a) Prove that $V(g) = (-1)^{\mu(g)}$.
(b) Prove that $V(g) = g^n$.
(c) Deduce that $g$ is a square modulo $p$ if and only if $\mu(g)$ is even. Check the case $p = 7$, $g = 2$ and $g = 3$, against Case 1 of the pair.

<details>
<summary>Solution</summary>

(a) The remainders $1, \dots, n$ form a transversal: each non-zero remainder $x$ is either in $\lbrace 1, \dots, n \rbrace$ or equal to $-(p - x)$ with $p - x \in \lbrace 1, \dots, n \rbrace$, and no two of $1, \dots, n$ differ by a sign since $i + j \le p - 1 < p$. For $i \in \lbrace 1, \dots, n \rbrace$ let $x$ be the remainder of $gi$. If $x \le n$ then $gi = x \cdot 1$ and the factor is $1$. If $x > n$ then $gi = (p - x) \cdot (-1)$ with $p - x \le n$, and the factor is $-1$. So exactly $\mu(g)$ factors are $-1$, and $V(g) = (-1)^{\mu(g)}$ ($H$ is abelian, so $H' = \lbrace 1 \rbrace$).

(b) $G$ is abelian, so $H$ is central, of index $n$; by the theorem on central subgroups, $V(g) = g^n$.

(c) The group $G$ is cyclic of order $p - 1 = 2n$ ([[grp.abelian.finite-subgroup-of-field-cyclic]]); let $\gamma$ generate it and write $g = \gamma^k$. Then $g^n = \gamma^{kn}$ equals $1$ exactly when $2n$ divides $kn$, that is when $k$ is even. And $g$ is a square exactly when $k$ is even: if $k = 2l$ then $g = (\gamma^l)^2$, and if $g = y^2$ with $y = \gamma^l$ then $k \equiv 2l$ modulo $2n$, so $k$ is even. Combining with (a) and (b): $g$ is a square if and only if $(-1)^{\mu(g)} = 1$, that is $\mu(g)$ even.

For $p = 7$, $n = 3$: the multiples $2, 4, 6$ of $g = 2$ have two remainders above $3$, so $\mu(2) = 2$ and $2$ is a square ($3^2 = 9 \equiv 2$). The multiples $3, 6, 9 \equiv 2$ of $g = 3$ have one, so $\mu(3) = 1$ and $3$ is not a square. These are the two computations of Case 1.

This is Gauss's lemma on quadratic residues, and $V$ is the Legendre symbol.

**Techniques.** None from the registry. The transfer named in the statement is computed once from the definition and once by the power-map formula, and the two answers are compared; part (c) uses that the group is cyclic.

**Where else.** The power-map form is used again in Exercise 14 and in [[grp.extensions.derived-exponent-divides-index]]. Computing the transfer two ways is the heart of [[grp.extensions.burnside-normal-complement]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $K \le H \le G$ with $[G:H] = n$ and $[H:K] = m$ finite. Write $V_{G,H}$ for the transfer $G \to H/H'$, and similarly $V_{G,K}$ and $V_{H,K}$. Prove that there is a homomorphism $\bar V \colon H/H' \to K/K'$ with $\bar V(hH') = V_{H,K}(h)$, and that $V_{G,K} = \bar V \circ V_{G,H}$.

<details>
<summary>Solution</summary>

*The induced map.* $V_{H,K}$ is a homomorphism from $H$ to the abelian group $K/K'$, so it is trivial on $H'$ and factors through $H/H'$ ([[grp.solvable.abelianisation-universal-property]]): $\bar V(hH') = V_{H,K}(h)$ is a well-defined homomorphism.

*A transversal of $K$ in $G$.* Let $t_1, \dots, t_n$ be a left transversal of $H$ in $G$ and $u_1, \dots, u_m$ a left transversal of $K$ in $H$. The $nm$ elements $t_i u_k$ form a left transversal of $K$ in $G$. Every $x \in G$ is $t_i h$ for one $i$ and some $h \in H$, and $h = u_k c$ for one $k$ and some $c \in K$, so $x \in t_i u_k K$. And if $t_i u_k K = t_{i'} u_{k'} K$ then $t_i H = t_{i'} H$ (both contain the same element), so $i = i'$; cancelling $t_i$ gives $u_k K = u_{k'} K$, so $k = k'$. (This also shows $[G:K] = nm$, [[grp.cosets.index-multiplicative]].)

*The factors.* Let $g \in G$ and write $g t_i = t_{g(i)} h_i$ with $h_i \in H$. Write $h_i u_k = u_{h_i(k)} c_{i,k}$ with $c_{i,k} \in K$, for the action of $h_i$ on the cosets of $K$ in $H$. Then

$$g\, t_i u_k = t_{g(i)}\, h_i\, u_k = t_{g(i)}\, u_{h_i(k)}\, c_{i,k},$$

so for the transversal $\lbrace t_i u_k \rbrace$ the factor of $g$ at $(i, k)$ is $c_{i,k}$. Hence, multiplying in $K/K'$ in any order,

$$V_{G,K}(g) = \prod_{i=1}^{n} \prod_{k=1}^{m} c_{i,k}\, K' = \prod_{i=1}^{n} V_{H,K}(h_i) = \prod_{i=1}^{n} \bar V(h_i H') = \bar V\left( \prod_{i=1}^{n} h_i H' \right) = \bar V\left( V_{G,H}(g) \right),$$

where the second step is the definition of $V_{H,K}(h_i)$ with transversal $u_1, \dots, u_m$, and the fourth uses that $\bar V$ is a homomorphism. $\blacksquare$

**Techniques.** [[tech.abelianise]], to obtain $\bar V$.

**Where else.** The transversal $\lbrace t_i u_k \rbrace$ is the standard proof that the index is multiplicative, [[grp.cosets.index-multiplicative]]. A homomorphism inducing a map of abelianisations is [[grp.solvable.derived-subgroup-functorial]].

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a finite group and $P$ a Sylow $p$-subgroup of $G$ that lies in $Z(G)$. Prove that $G$ has a normal subgroup $K$ with $G = P \times K$.

<details>
<summary>Solution</summary>

Let $|P| = p^a$ and $m = [G:P]$, so $p$ does not divide $m$. Since $P$ is central, the transfer $V \colon G \to P$ is $V(g) = g^m$ (theorem on central subgroups), a homomorphism. Let $K = \ker V$, a normal subgroup.

*$V$ is onto.* On $P$, $V$ is $x \mapsto x^m$. If $x \in P$ and $x^m = e$, the order of $x$ divides both $m$ and $p^a$, which are coprime, so $x = e$. So $x \mapsto x^m$ is injective on the finite set $P$, hence a bijection of $P$, and $V(G) \supseteq V(P) = P$.

*Orders.* By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $|K| = |G|/|P| = m$. And $K \cap P$ is the kernel of $V$ on $P$, which is $\lbrace e \rbrace$ by the last paragraph.

*The product.* By the product formula ([[grp.cosets.product-formula]]), $|PK| = |P||K|/|P \cap K| = p^a m = |G|$, so $PK = G$. Both $P$ (central) and $K$ (a kernel) are normal, and $P \cap K = \lbrace e \rbrace$, so $G = P \times K$ ([[grp.products.internal-direct-product]]). $\blacksquare$

For instance, in $S_3 \times C_5$ with $p = 5$ the transfer to $P = C_5$ is $g \mapsto g^6$, with kernel $S_3 \times \lbrace e \rbrace$.

**Techniques.** [[tech.use-the-transfer]], [[tech.recognise-a-product-from-inside]].

**Where else.** This is the case of Burnside's theorem [[grp.extensions.burnside-normal-complement]] in which $P$ is central in all of $G$, not only in its normaliser; there the transfer is still a power map on $P$, but the proof that it is needs the cycle formula and a fusion argument. Compare [[grp.extensions.central-coprime-is-direct]], which reaches a direct product for a central subgroup of coprime index by cohomology.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a finite group of order $2m$ with $m$ odd. Prove that $G$ has a normal subgroup of index $2$.

<details>
<summary>Solution</summary>

By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element $t$ of order $2$. Let $H = \langle t \rangle = \lbrace e, t \rbrace$, of index $m$, and consider the transfer $V \colon G \to H$ ($H$ is abelian, so $H' = \lbrace e \rbrace$).

*The cycles of $t$.* $t$ permutes the $m$ left cosets of $H$, and $t^2 = e$, so every cycle has length $1$ or $2$. Let $f$ be the number of fixed cosets. The cycles of length $2$ pair off the remaining cosets, so $m - f$ is even and $f$ is odd.

*The factors.* For a fixed coset $xH$, the factor is $x^{-1} t x$, which lies in $H$ and is not $e$ (it has order $2$), so it is $t$. For a cycle of length $2$ through $xH$, the factor is $x^{-1} t^2 x = e$. By the cycle formula, $V(t) = t^f = t$, since $f$ is odd.

So $V$ maps onto $H$, a group of order $2$, and its kernel has index $2$ by the first isomorphism theorem. A kernel is normal. $\blacksquare$

**Techniques.** [[tech.use-the-transfer]], [[tech.pair-off-with-an-involution]], [[tech.act-on-cosets]].

**Where else.** The same conclusion follows from the sign of the regular representation: left multiplication by $t$ is a product of $m$ disjoint transpositions of the $2m$ elements, an odd permutation, so the even part of the image of $G$ in $S_{2m}$ has index $2$; that is one of the two proofs planned for [[grp.extensions.cyclic-sylow-smallest-prime]] when $p = 2$. Exercise 17 extends the transfer argument to any cyclic Sylow $2$-subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** For $n \ge 3$, let $H$ be the stabiliser of the point $n$ in $S_n$, a copy of $S_{n-1}$. Its abelianisation $H/H'$ has order $2$, the coset of $h$ being determined by the sign of $h$; so the transfer $V \colon S_n \to H/H'$ can be read as a map to $\lbrace 1, -1 \rbrace$.

(a) Compute $V((1\,2))$ for $n = 3, 4, 5$.
(b) Conjecture a formula for $V$ in terms of the sign.
(c) Prove it.

<details>
<summary>Solution</summary>

*The cosets.* The rule $xH \mapsto x(n)$ is a well-defined bijection from the left cosets of $H$ to $\lbrace 1, \dots, n \rbrace$, since $xH = yH$ exactly when $y^{-1} x$ fixes $n$, that is when $x(n) = y(n)$, and every point is $x(n)$ for some $x$. Under it, $g \cdot xH = gxH$ corresponds to $g(x(n))$. So $g$ permutes the cosets exactly as it permutes the points.

(a) The transposition $(1\,2)$ has one cycle $\lbrace 1, 2 \rbrace$ of length $2$ and fixes the $n - 2$ points $3, \dots, n$. For the cycle of length $2$, the cycle formula gives a factor $x^{-1} (1\,2)^2 x = e$. For a fixed point $k$, choose $x$ with $x(n) = k$; the factor $x^{-1} (1\,2) x$ is a transposition (a conjugate of one) and fixes $n$ (because $(1\,2)$ fixes $k = x(n)$), so it lies in $H$ with sign $-1$. So $V((1\,2))$ corresponds to $(-1)^{n-2}$: for $n = 3$ it is $-1$, for $n = 4$ it is $1$, for $n = 5$ it is $-1$.

(b) **Conjecture.** $V(g) = \mathrm{sign}(g)^n$: $V$ is the sign when $n$ is odd and trivial when $n$ is even.

(c) Every transposition $(a\,b)$ is handled as in (a): one cycle of length $2$ and $n - 2$ fixed points, each giving a transposition in $H$, so $V((a\,b)) = (-1)^{n-2} = (-1)^n = \mathrm{sign}((a\,b))^n$. Both $V$ and $g \mapsto \mathrm{sign}(g)^n$ are homomorphisms from $S_n$ to a group of order $2$ ([[grp.permutations.sign]]), and they agree on the transpositions, which generate $S_n$. The elements on which two homomorphisms agree form a subgroup, so they agree everywhere. $\blacksquare$

For $n = 3$ this is Case 2 of the pair. A reader might go on to the stabiliser of a set of $k$ points, or to $A_n$ over the stabiliser of a point, where $H/H'$ is trivial for $n \ge 6$, since $A_{n-1}$ is then perfect, and of order $3$ for $n = 5$, where $H = A_4$.

**Techniques.** [[tech.act-on-cosets]], [[tech.check-on-generators]]. The transfer itself is named in the statement; the moves are to read the cosets of the stabiliser as points, and to compare two homomorphisms on the transpositions.

**Where else.** Identifying the cosets of a point stabiliser with the points is [[grp.actions.transitive-is-coset-action]]. The sign itself is built by a parity count in [[grp.permutations.sign]]; Exercise 15 counts fixed cosets in the same way as part (a).

</details>

<!-- unit: kind=exercise id=x.grp.extensions.transfer.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ be a finite group whose Sylow $2$-subgroups are cyclic and non-trivial. Prove that $G$ has a normal subgroup of index $2$.

<details>
<summary>Solution</summary>

Let $P = \langle x \rangle$ be a Sylow $2$-subgroup, of order $2^a$ with $a \ge 1$, and $m = [G:P]$, which is odd. $P$ is abelian, so the transfer is a homomorphism $V \colon G \to P$. Let $P^2 = \langle x^2 \rangle$, the subgroup of order $2^{a-1}$, of index $2$ in $P$; and let $\rho \colon P \to P/P^2$ be the quotient map, onto a group of order $2$. We show that $\rho \circ V$ is onto; its kernel is then a normal subgroup of index $2$.

*Parity of the fixed cosets.* The subgroup $\langle x \rangle$, of order $2^a$, acts on the $m$ left cosets of $P$; its orbits are the cycles of $x$, and each has length dividing $2^a$, so length $1$ or an even number. Hence the number $f$ of cosets fixed by $x$ satisfies $f \equiv m \equiv 1$ modulo $2$.

*The factors modulo $P^2$.* By the cycle formula, $V(x)$ is the product of the elements $y_j = x_j^{-1} x^{n_j} x_j \in P$. In a cyclic group of order $2^a$ there is exactly one subgroup of each order dividing $2^a$ ([[grp.foundations.subgroups-of-cyclic]]), so $P^2$ consists exactly of the elements of order dividing $2^{a-1}$.

- If $n_j = 1$, then $y_j = x_j^{-1} x x_j$ has the same order as $x$, namely $2^a$, so $y_j \notin P^2$ and $\rho(y_j)$ is the non-trivial element.
- If $n_j$ is even, then $x^{n_j} \in \langle x^2 \rangle$ has order dividing $2^{a-1}$, and so does its conjugate $y_j$; so $y_j \in P^2$ and $\rho(y_j)$ is trivial.

So $\rho(V(x))$ is the non-trivial element raised to the power $f$, which is odd. Hence $\rho \circ V$ is onto the group of order $2$, and its kernel is normal of index $2$ by the first isomorphism theorem. $\blacksquare$

With $a = 1$ this is Exercise 15. The kernel $G_1$ does not contain $x$, so $P G_1 = G$ and $P \cap G_1$, a Sylow $2$-subgroup of $G_1$, is cyclic of order $2^{a-1}$. Applying the result to $G_1$, then to the kernel found in it, and so on $a$ times, gives a subgroup $N$ of odd order and index $2^a$. Every element of odd order of $G$ lies in each kernel in turn (its image in a group of order $2$ has odd order, so is trivial), so $N$ is the set of elements of odd order of $G$; that set is closed under conjugation, so $N$ is normal in $G$. This is the case $p = 2$ of [[grp.extensions.cyclic-sylow-smallest-prime]].

**Techniques.** [[tech.use-the-transfer]], [[tech.count-fixed-points-mod-p]], [[tech.act-on-cosets]].

**Where else.** Composing the transfer with a further quotient of $P$ is the move of [[grp.extensions.focal-subgroup]]. The fixed-point count modulo $p$ is the engine of [[grp.actions.fixed-point-congruence]] and of [[grp.sylow.counting]].

</details>

## Techniques in this lesson

**[[tech.use-the-transfer]]: build a homomorphism to an abelian group from a subgroup of finite index, and compute it along the cycles.** Used here in Exercises 14, 15 and 17, whose statements do not mention the transfer. Exercises 1, 2, 3, 5, 10, 11, 12 and 16 compute a transfer that their statements name, so they practise the computation and not the choice, and they are not tagged with it. The move pays when the subgroup is abelian and its elements are not fused too much in $G$ (central in $G$, or a Sylow subgroup central in its normaliser, as in [[grp.extensions.burnside-normal-complement]]), so that the cycle formula yields a power map. Being an abelian Sylow subgroup is not enough: for $V_4$ in $A_4$ the transfer is trivial (Exercise 10). Where else: [[grp.extensions.burnside-normal-complement]], [[grp.extensions.all-sylow-cyclic]], [[grp.extensions.schur-centre-finite-index]].

**[[tech.check-well-definedness]]: a definition that chooses representatives must not depend on the choice.** Used in part 2 of the theorem (both proofs) and in Exercises 6 and 9. Where else: [[grp.permutations.sign]], [[grp.cosets.quotient-group]], [[grp.extensions.factor-set]].

**[[tech.act-on-cosets]]: let $G$ permute the cosets of a subgroup.** The index $g(i)$ is this action, and the cycle formula follows its cycles. Used in part 1 of the theorem, the cycle formula, and Exercises 15, 16 and 17. Where else: [[grp.actions.n-factorial]], [[grp.actions.smallest-prime-index]].

**[[tech.abelianise]]: push the question into an abelian quotient.** The transfer takes values in $H/H'$ because only there can the factors be reordered; and a transfer out of $G$ factors through $G/G'$. Used in the example on $S_4$ over $D_4$ and in Exercises 4, 10 and 13. Where else: [[grp.solvable.derived-subgroup]], [[grp.permutations.alternating-group]].

**[[tech.choose-a-section-and-measure-its-failure]]: choose representatives and record how far they are from being closed under multiplication.** The transversal is the choice and the factors $h_i$ are the record; Proof A studies how the record changes when the representatives change, as for factor sets. Where else: [[grp.extensions.factor-set]], [[grp.extensions.central-extension]].

**[[tech.rewrite-along-a-transversal]]: the elements $t_{g(i)}^{-1}\, g\, t_i$.** The factors of the transfer are the elements by which a transversal rewrites $g$; for $g$ running over generators of $G$ the same elements generate $H$, which is Schreier's lemma. Used here only in the definition. Where else: [[grp.free.schreier-lemma]], [[grp.free.nielsen-schreier]].

**[[tech.pair-off-with-an-involution]]** in Exercise 15, **[[tech.count-fixed-points-mod-p]]** in Exercise 17, **[[tech.check-on-generators]]** in Exercise 16 and **[[tech.recognise-a-product-from-inside]]** in Exercise 14 each appear once. Where else, in order: [[grp.actions.eg-p-equals-two-by-inverses]], the case $p = 2$ of [[grp.actions.cauchy]]; [[grp.actions.fixed-point-congruence]]; [[grp.solvable.commutator-subgroup-criteria]]; [[grp.products.internal-direct-product]].

Exercises 1, 2, 3, 5, 7, 8, 11 and 12 use none of these techniques. Each says so in its solution, with what it uses in their place.

## Connections

- **What the transfer uses.** The action of $G$ on the left cosets of $H$ ([[grp.actions.coset-action]]) and the fact that $H/H'$ is abelian ([[grp.solvable.derived-subgroup]]). Nothing else: no finiteness of $G$, only of the index.
- **What it is the same idea as.** The factor set of a section ([[grp.extensions.factor-set]]): there a section of $G \to Q$ is chosen and its failure to be a homomorphism is recorded in the kernel; here a transversal of $H$ is chosen and the failure of $g$ to permute it exactly is recorded in $H$. In both, changing the choice changes the record by something that a quotient (cohomology classes there, $H/H'$ here) does not see.
- **What uses it.** The power-map form ([[grp.extensions.transfer-into-central-subgroup]]) gives Schur's bound on the exponent of $G'$ when the centre has finite index ([[grp.extensions.derived-exponent-divides-index]], on the way to [[grp.extensions.schur-centre-finite-index]]). The cycle formula drives Burnside's normal complement theorem and the focal subgroup theorem ([[grp.extensions.burnside-normal-complement]], [[grp.extensions.focal-subgroup]]) and through them the structure of groups whose Sylow subgroups are all cyclic ([[grp.extensions.all-sylow-cyclic]]). Exercises 14, 15 and 17 are small cases of these.
- **What it illuminates.** The sign of $S_n$, for $n$ odd, is a transfer (Exercise 16 and Case 2 of the pair), and the Legendre symbol is a transfer, which is Gauss's lemma (Exercise 12 and Case 1).
- **What it is easily confused with.** The product in $H$ itself, which depends on the transversal; the quotient map $H \to H/H'$, which is not the restriction of $V$; and the map $g \mapsto g^n$, which is a homomorphism when $H$ is central but not when $H$ is merely abelian. Each is a false statement above with a witness.
- **What generalises it.** Proof B writes the transfer as the "determinant" of a monomial matrix; for a linear representation of $H$ the same construction is the induced representation of $G$, whose determinant is related to the transfer. This cluster's lessons on representations and characters ([[grp.extensions.linear-representation]], [[grp.extensions.character]]) do not develop induction, so no connection is recorded in the front matter.

## Check record

Written on 5 December 2026 and attacked twice the same day. Round 1 read the whole lesson, so every unit is marked `attacked`; round 2 read the units changed after round 1. The units whose every concrete claim the script asserts are also marked `script`. No unit is disputed. The changes made after round 2 were not attacked again.

**Script.** `checks/transfer.py` asserts the concrete claims of the pair (both tables of factors, the values of $V$ on all six elements of each group, the squares modulo $7$, and the independence of the transversal in both cases); of the example on the integers (for $n \le 7$ and $|a| \le 20$) and the example on $S_4$ over $D_4$ (the derived subgroup, the four cosets, the cycle computation for $(1\,2)$ and the values of $V$ on all of $S_4$); of the witnesses to the three false statements, including the product of three factors in two orders and the least order $4$; and the answers to Exercises 1, 2, 3, 4 (the instance $A_5$, with four of its subgroups), 5, 7 and 10, including for Exercise 10 the flawed and the correct factors, the products $a t = (2\,4\,3)$ and $t a = (1\,3\,4)$ that show the equation of step (3) false, the correct rewriting $a t = t (t^{-1} a t)$, that $t a t^{-1}$ is the factor of the right-coset recipe at $t$, and that steps (1) (with $a \in H$ and $H$ normal) and (4) are correct. These units are marked `script`.

The script also checks instances only, which do not earn the mark `script`. For the three theorems and Proof B: well-definedness and the homomorphism property for nine pairs $(G, H)$ (all transversals where there are at most $600$, otherwise $600$ drawn at random), the cycle formula and its exact telescoped form for up to $40$ transversals of each, the power-map form for four central subgroups and two central elements, and the two matrix identities of Proof B ($M(gg') = M(g)M(g')$, and the change of transversal as conjugation by a diagonal matrix) for $S_4$ over $D_4$. For the exercises: Exercise 6 for five pairs and up to $60$ right transversals; Exercise 11 for six normal subgroups and part (b) on $V_4$ in $S_4$; Exercise 12 for every odd prime below $80$ (and by the definition of the transfer for primes up to $23$); Exercise 13 for three chains in $S_4$; Exercise 14 for $S_3 \times C_5$; Exercise 15 for $S_3$, $D_5$, $D_7$ and $S_3 \times C_3$; Exercise 16 for $n = 3, 4, 5$ on every element; Exercise 17 for five groups with a cyclic Sylow $2$-subgroup of order $4$ or $8$.

### Attack round 1 (5 December 2026)

The attacker read the whole lesson and recomputed, from the left-transversal definition with explicit transversals, the pair (both tables, all six values in each group, and independence of the transversal in Case 2 over all $36$ numbered transversals), the example on $S_4$ over $D_4$, the witnesses of the false statements, and Exercises 1, 3, 6 (all $8^3$ right transversals), 10, 11(b), 12 (odd primes up to $31$) and 16 ($n = 3, 4, 5, 6$); it re-derived every proof and found that they hold. It raised seven objections: one *error*, one *unclear* and five *nits*. All seven were checked and accepted; all are fixed, and none is open.

1. [[x.grp.extensions.transfer.10]], error: the solution said that step (3) "writes $a t = h t$, the form for right cosets", but the equation of step (3), $a t = (t a t^{-1})\, t$, is itself false (its right side is $t a$), and solving $a t = h t$ would give $h = a$. *Fixed:* the statement of the exercise is unchanged, so step (3) is still the one wrong step; the solution now says that its equation is false, with $a t = (2\,4\,3)$ and $t a = (1\,3\,4)$, gives the correct rewriting $a t = t (t^{-1} a t)$, explains that $t a t^{-1}$ is what the right-coset recipe of Exercise 6 attaches to $t$ (step (3) multiplied in the wrong order), and says why steps (1), (2), (4) and (5) are correct. The attacker's other proposal, to make step (3) the true equation $t a = (t a t^{-1})\, t$, was not taken: steps (2) and (3) would then form a consistent right-coset computation, and a reader could name step (4) as the wrong one, so the exercise would no longer have exactly one wrong step. "Where else" now says which steps follow which recipe. The script asserts the new claims.
2. [[grp.extensions.transfer.proof-monomial-matrices]], nit: Proof B imported two computations from Proof A (the factor of $gg'$, and the factor for a new transversal) while its *Uses* named only part 1. *Fixed:* both one-line computations are now made inside Proof B, with the renumbering of the second transversal, and *Uses* says so.
3. [[grp.extensions.transfer.proof-change-the-transversal-and-reindex]], unclear: $h'_i$ meant the factor of $g$ for the new transversal in one paragraph and the factor of $g'$ in Part 3. *Fixed:* the factor for the new transversal is now $\tilde h_i$, in Proof A and in lines A, G and H and the solution of [[x.grp.extensions.transfer.09]]; $h'_i$ keeps the meaning "factor of $g'$" in Part 3, Proof B and Exercise 8.
4. [[grp.extensions.eg-transfer-from-the-integers]], nit: "possible only because $G$ is infinite" fails for $n = 1$, where every group's transfer to itself is $G \to G/G'$. *Fixed:* the sentence now says "for $n \ge 2$, where $H \ne G$", and adds the case $n = 1$.
5. [[grp.extensions.false-transfer-restricts-to-projection]], nit: the minimality argument omitted the group of order $1$. *Fixed:* it now says "order $1$, $2$ or $3$"; the script checks order $1$ too.
6. [[x.grp.extensions.transfer.11]], nit: "Part (a) with $H$ central gives part 1" of the theorem on central subgroups overstated it, since part 1 is for any $H$ and part (a) needs $H$ normal. *Fixed:* "Where else" now says part (a) gives part 1 in the case $H \le Z(G)$, and that the same computation $z t_i = t_i z$ proves part 1 in general.
7. The paragraph on [[tech.use-the-transfer]] in the Techniques section, nit: the list of exercises that compute a named transfer omitted Exercise 2. *Fixed:* the list is now Exercises 1, 2, 3, 5, 11, 12 and 16.

Changed after round 1, and re-attacked in round 2: [[x.grp.extensions.transfer.10]], [[grp.extensions.transfer.proof-monomial-matrices]], [[grp.extensions.transfer.proof-change-the-transversal-and-reindex]], [[x.grp.extensions.transfer.09]], [[grp.extensions.eg-transfer-from-the-integers]], [[grp.extensions.false-transfer-restricts-to-projection]], [[x.grp.extensions.transfer.11]], the paragraph on [[tech.use-the-transfer]] in the Techniques section, the front matter and this Check record.

### Attack round 2 (5 December 2026)

The attacker read the units changed after round 1: [[x.grp.extensions.transfer.10]] (statement, all five steps, solution, techniques, where else), [[x.grp.extensions.transfer.09]], [[x.grp.extensions.transfer.11]], [[grp.extensions.transfer.proof-change-the-transversal-and-reindex]], [[grp.extensions.transfer.proof-monomial-matrices]] with the paragraph comparing the two proofs, [[grp.extensions.eg-transfer-from-the-integers]], [[grp.extensions.false-transfer-restricts-to-projection]], the paragraph on [[tech.use-the-transfer]] in the Techniques section, and this record of round 1 (and Exercise 8 only for the notation $h'_i$). It recomputed Exercise 10 from both recipes, re-checked the order of the lines of Exercise 9, and found all seven round-1 objections resolved. It raised four new objections: one *unclear* and three *nits*. All four were checked and accepted; all are fixed, and none is open.

1. [[x.grp.extensions.transfer.10]], nit: step (1) said "$H$ is normal in $A_4$, so $a$ fixes every left coset of $H$", but normality alone does not give this (an element outside a normal subgroup moves every coset); it needs $a \in H$ too, so a careful reader might count step (1) as unwarranted in an exercise with exactly one wrong step. *Fixed:* step (1) now reads "$a \in H$ and $H$ is normal in $A_4$, so ...", which is what the solution already used; the script now asserts $a \in V_4$ and that $V_4$ is normal in $A_4$.
2. The paragraph on [[tech.use-the-transfer]], nit: the list of exercises that compute a transfer their statements name omitted Exercise 10, which asks for $V(a)$. *Fixed:* the list is now Exercises 1, 2, 3, 5, 10, 11, 12 and 16. Exercise 10 is still not tagged with the technique, as the paragraph says of all of them.
3. The paragraph on [[tech.use-the-transfer]], unclear: "not fused too much in $G$ (central, or a Sylow subgroup)" read as if being an abelian Sylow subgroup ensured little fusion, but $V_4$ is an abelian Sylow $2$-subgroup of $A_4$ and the transfer to it is trivial (Exercise 10's second check). *Fixed:* the parenthesis now reads "central in $G$, or a Sylow subgroup central in its normaliser, as in [[grp.extensions.burnside-normal-complement]]", followed by a sentence giving $V_4$ in $A_4$ as the warning case.
4. [[grp.extensions.transfer.proof-monomial-matrices]], nit: since round 1 the proof computes the change of transversal itself and uses $k_i = t_i^{-1} t'_i \in H$ from $t'_i H = t_i H$, but its *Uses* did not name [[grp.cosets.coset]]. *Fixed:* *Uses* now names it.

Changed after round 2, and not re-attacked: [[x.grp.extensions.transfer.10]] (step (1) of the statement), [[grp.extensions.transfer.proof-monomial-matrices]] (its *Uses*), the paragraph on [[tech.use-the-transfer]] in the Techniques section, the front matter and this Check record.
