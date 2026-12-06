---
id: lesson.grp.actions.classes-and-subgroups
title: "Conjugacy classes and subgroups: splitting, centralisers and groups with few classes"
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.conjugation-action
    reason: Every statement is about the action of a group, or of a subgroup, on its elements by conjugation; the class of x is its orbit and C_G(x) its stabiliser.
  - id: grp.actions.conjugacy-class
    reason: The notation cl_G(x), the fact that classes partition the group, that conjugate elements have the same order and that cl(x) = {x} exactly when x is central are used throughout.
  - id: grp.actions.class-size-is-centraliser-index
    reason: Proof B of the prime-index theorem, both proofs of the theorem on the complement of an index-2 subgroup, and the theorems on few classes and on the bound 5/8 turn class sizes into indices of centralisers.
  - id: grp.actions.class-equation
    reason: The proofs of the theorem on few classes and of the finiteness theorem divide the class equation by the order of the group.
  - id: grp.actions.normal-subgroup-is-union-of-classes
    reason: The general splitting theorem uses that a class of G meeting a normal subgroup lies inside it; the proof on three classes and Exercise 16 find normal subgroups as unions of classes.
  - id: grp.actions.inverse-of-class-is-class
    reason: The theorem on self-inverse classes and Exercise 11 use that the inverses of the elements of a class form a class.
  - id: grp.actions.orbit-stabiliser
    reason: The proof of the general splitting theorem counts the classes of N inside a class of G as the orbit of one of them.
  - id: grp.actions.normal-subgroup-orbits-equal-size
    reason: Proof B of the prime-index theorem uses that the orbits of a normal subgroup in a transitive action all have the same size.
  - id: grp.actions.transitive-subgroup-factorisation
    reason: The remark after Proof A of the prime-index theorem reads part (a) as the criterion for a subgroup to act transitively.
  - id: grp.actions.permutation-representation
    reason: The proof on three classes, and the case of order 12 in Exercise 16, embed a group in a symmetric group by a faithful action.
  - id: grp.actions.cauchy
    reason: Proof B of the theorem on few classes, Exercise 13 and Exercise 16 use Cauchy's theorem to produce elements of prime order.
  - id: grp.actions.commuting-pairs
    reason: The bound 5/8 is restated as a bound on the probability that two elements commute, and Exercise 2 uses that restatement.
  - id: grp.actions.orbit-counting
    reason: Exercise 15 counts the classes of G outside a subgroup of index 2 as orbits by averaging fixed points.
  - id: grp.cosets.centraliser
    reason: Centralisers and the fact that they are subgroups are used from the pair on; C_H(x) = C_G(x) ∩ H throughout.
  - id: grp.cosets.centre
    reason: The theorems on few classes and on the bound 5/8, and Exercise 16, use the centre and that it is the union of the one-element classes.
  - id: grp.cosets.normal-subgroup
    reason: The splitting theorems concern normal subgroups, and use that a normal subgroup equals each of its conjugates.
  - id: grp.cosets.index-two-normal
    reason: Part 1 of the theorem on the complement of an index-2 subgroup uses that such a subgroup is normal.
  - id: grp.cosets.permutable-subgroups
    reason: The splitting theorems, and the case (3,3,4,12) of Exercise 16, use that the product of a subgroup with a normal subgroup is a subgroup.
  - id: grp.cosets.product-is-subgroup
    reason: Together with the previous entry, it gives that H C_G(x), N C_G(x) and, in the case (3,3,4,12) of Exercise 16, MQ are subgroups, since HK is a subgroup when HK = KH.
  - id: grp.cosets.index-multiplicative
    reason: Proof A of the prime-index theorem and the proof of the bound 5/8 use [G:K] = [G:H][H:K] for nested subgroups.
  - id: grp.cosets.product-formula
    reason: Proof B of the prime-index theorem and Proof B of the theorem on the complement count |HC| = |H||C| / |H ∩ C|; the case (3,3,4,12) of Exercise 16 counts |MQ| the same way.
  - id: grp.cosets.lagrange
    reason: Used throughout to bound orders of elements and of subgroups.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The proof on three classes, the bound 5/8, the false statement on sums of divisors and Exercise 16 use that G/Z(G) cyclic forces G abelian.
  - id: grp.homs.second-isomorphism
    reason: "Proof A of the prime-index theorem computes the index of C_H(x) in C_G(x) as the index of H in C_G(x)H."
  - id: grp.homs.n-over-c
    reason: Exercise 16 embeds G/C_G(P) in Aut(P) for a normal subgroup P of prime order.
  - id: grp.homs.aut-of-cyclic
    reason: Exercise 16 uses that the automorphism group of a cyclic group of prime order is abelian.
  - id: grp.foundations.exponent-two-abelian
    reason: Proof B of the theorem on few classes uses that a group in which every element squares to e is abelian.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The pair and Exercises 3 and 4 find the classes of S_4 and S_5 by cycle type.
  - id: grp.permutations.alternating-group
    reason: The pair and Exercises 3, 4 and 16 use A_n as the group of even permutations, of index 2 in S_n.
  - id: grp.products.direct-product
    reason: Exercises 2 and 19 compute the centre and the classes of a direct product coordinate by coordinate.
  - id: grp.products.semidirect-product
    reason: Exercises 10, 13 and 14 build groups as semidirect products.
  - id: grp.zoo.a4
    reason: The pair, and the case of order 12 in Exercise 16.
  - id: grp.zoo.dn
    reason: The example on dihedral groups, several witnesses, and Exercise 16 use D_n with s r s^{-1} = r^{-1}.
  - id: grp.zoo.q8
    reason: The examples on the bound 5/8 and the false statement on centraliser orders.
  - id: grp.zoo.infinite-dihedral
    reason: The false statement that drops finiteness from the theorem on the complement of an index-2 subgroup.
  - id: x.grp.actions.class-equation.07
    reason: The example on the rotations of D_n, Exercise 5 (a) and Exercise 18 (a) take from it the classes of D_n, in particular that for n even the reflections form the two classes {r^{2i} s} and {r^{2i+1} s}.
  - id: x.grp.actions.class-equation.08
    reason: Exercise 16 (the case (2,3,9,18)) and the arguments that no smaller group will do in the false statements on the classes of a subgroup and on centraliser orders use that a group of order p^2 is abelian (orders 9 and 4).
techniques: [tech.act-by-conjugation-on-elements, tech.frattini-argument, tech.restrict-the-action-to-a-subgroup, tech.compare-sizes-to-force-equality, tech.pair-off-with-an-involution, tech.rule-out-cyclic-central-quotient, tech.identify-by-a-faithful-action-and-order, tech.build-normal-subgroups-from-classes, tech.strengthen-the-statement-to-induct, tech.choose-an-extremal-object, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.build-a-semidirect-product, tech.fibres-are-cosets, tech.count-orbits-by-averaging, tech.act-on-normal-subgroup-by-automorphisms]
connections:
  - from: grp.actions.class-in-normal-subgroup-of-prime-index
    rel: specialises
    to: grp.actions.class-splitting-in-normal-subgroup
    reason: 'When [G:N] = p is prime, the subgroup N C_G(x) lies between N and G, so it is N or G and the number [G : N C_G(x)] of pieces is p or 1.'
  - from: grp.actions.class-splitting-in-normal-subgroup
    rel: specialises
    to: grp.actions.normal-subgroup-orbits-equal-size
    reason: It is that theorem for the transitive action of G on one of its classes by conjugation, with N acting by restriction, together with a count of the orbits of N by orbit–stabiliser.
  - from: grp.permutations.class-splitting-in-an
    rel: specialises
    to: grp.actions.class-in-normal-subgroup-of-prime-index
    reason: For A_n in S_n (index 2) the theorem says a class of S_n inside A_n splits exactly when no odd permutation commutes with its elements; Exercise 4 carries this out in S_5.
  - from: grp.actions.class-in-normal-subgroup-of-prime-index
    rel: uses
    to: grp.actions.transitive-subgroup-factorisation
    reason: Part (a) is the statement that H is transitive on the class cl_G(x) because G = H C_G(x), the stabiliser of x being C_G(x).
  - from: grp.actions.finitely-many-groups-with-k-classes
    rel: uses
    to: grp.actions.class-equation
    reason: Dividing the class equation by |G| writes 1 as a sum of k unit fractions whose largest denominator is |G|.
  - from: grp.actions.few-classes
    rel: uses
    to: grp.actions.class-equation
    reason: Proof A solves the class equation divided by |G| for two and three classes.
  - from: grp.actions.self-inverse-classes
    rel: uses
    to: grp.actions.inverse-of-class-is-class
    reason: Proof A pairs each element of a self-inverse class with its inverse, inside the class.
  - from: grp.actions.commuting-probability-bound
    rel: uses
    to: grp.actions.commuting-pairs
    reason: The bound on the number of classes becomes the bound 5/8 on the probability that two elements commute through k = (number of commuting pairs) / |G|.
  - from: grp.actions.complement-of-index-two-is-one-class
    rel: illuminates
    to: grp.actions.class-in-normal-subgroup-of-prime-index
    reason: Under the hypothesis C_G(h) ⊆ H, part (b) of the prime-index theorem applies to every h ≠ e in H, so every class of G inside H other than {e} splits into two classes of H, while the elements outside H form one class.
checks:
  scripts: [checks/classes_and_subgroups.py]
  attack: {date: 2026-12-05, objections: 19, open: 0, note: "two rounds: round 1 read the whole lesson (1 error, 3 gaps, 3 unclear, 5 nits); round 2 examined the changed units, front matter, Techniques section and Check record (1 unclear, 6 nits); all 19 accepted and fixed. Round 1: the error was in a remark after the proof of Exercise 17 (the bound k^(2^(k-1)) printed as 1, 2, 9 instead of 1, 4, 81), no statement, proof or answer was wrong; the gaps were two cited units missing from assumes (x.grp.actions.class-equation.07 added; the class equation of A_4 now cited from the pair) and the forward step of Exercise 13 (identification with H ⋊ ⟨t⟩). Round 2: the unclear item was Techniques-section credits to units that did not name the technique; the nits were wording, assumes reasons, the tag of build-normal-subgroups-from-classes in Exercise 16, and two missing sentences in Proof B of the prime-index theorem and in Exercise 13. Units changed in round 2, not re-examined by an attacker: the Packaging lines of grp.actions.class-splitting-in-normal-subgroup.proof-act-on-the-pieces and grp.actions.complement-of-index-two-is-one-class.proof-count-distinct-conjugates, grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes, the citation of x.grp.actions.orbit-stabiliser.16 in grp.actions.few-classes.proof-unit-fractions, the last paragraph of grp.actions.false-complement-one-class-for-infinite-groups, Exercise 13 (a) and (c), and the Techniques line of Exercise 16; also assumes, the Techniques section and the Check record. The script was not changed in round 2 and was not re-examined by an attacker after round 1"}
---

# Conjugacy classes and subgroups: splitting, centralisers and groups with few classes

Throughout, $G$ is a group with identity $e$. For a subgroup $H \le G$ and $x \in H$, the *class of $x$ in $H$* is $\mathrm{cl}_H(x) = \lbrace h x h^{-1} : h \in H \rbrace$, its orbit when $H$ acts on itself by conjugation ([[grp.actions.conjugation-action]], [[grp.actions.conjugacy-class]]), and $C_H(x) = \lbrace h \in H : hx = xh \rbrace = C_G(x) \cap H$ is its centraliser in $H$. When $G$ is finite, $k(G)$ is the number of conjugacy classes of $G$. The lesson asks two questions: how a class of $G$ breaks up when only a subgroup is allowed to conjugate, and what the number of classes says about the group.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-a4-in-s4-and-v4-in-a4 check=attacked,script -->
**Two normal subgroups of prime index, and what happens to a class of the big group inside each.**

*Case 1: $A_4$ inside $S_4$, index $2$.* By cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), the classes of $S_4$ that lie in $A_4$ are $\lbrace e \rbrace$, the three double transpositions and the eight $3$-cycles. Now allow only even permutations to conjugate. Conjugating by $\sigma$ relabels: $\sigma (a\,b)(c\,d) \sigma^{-1} = (\sigma(a)\,\sigma(b))(\sigma(c)\,\sigma(d))$. So $(1\,2\,3)$ carries $(1\,2)(3\,4)$ to $(2\,3)(1\,4)$, and $(1\,3\,2)$ carries it to $(3\,1)(2\,4)$: the three double transpositions are still one class of $A_4$. For the $3$-cycle $y = (1\,2\,3)$, conjugating by the four elements $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ of $A_4$ gives

$$\mathrm{cl}_{A_4}(y) \supseteq \lbrace (1\,2\,3),\ (2\,1\,4),\ (3\,4\,1),\ (4\,3\,2) \rbrace = \lbrace (1\,2\,3),\ (1\,4\,2),\ (1\,3\,4),\ (2\,4\,3) \rbrace .$$

The centraliser of $y$ in $S_4$ has $24/8 = 3$ elements, so it is $\lbrace e, y, y^{-1} \rbrace$, all even; hence $C_{A_4}(y)$ also has $3$ elements and $\mathrm{cl}_{A_4}(y)$ has $12/3 = 4$, exactly the four listed. The other four $3$-cycles, their inverses, form a second class of $A_4$. So the eight $3$-cycles split into two classes of four, while the double transpositions stay together. For $x = (1\,2)(3\,4)$ the centraliser in $S_4$ has $24/3 = 8$ elements and contains the odd permutation $(1\,2)$.

*Case 2: $V_4$ inside $A_4$, index $3$.* Let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a normal subgroup of $A_4$ of index $3$. By Case 1 the class of $x = (1\,2)(3\,4)$ in $A_4$ is the three double transpositions. But $V_4$ is abelian, so each of its classes has one element: the class of $A_4$ splits into three classes of $V_4$. The centraliser of $x$ in $A_4$ has $12/3 = 4$ elements and contains the abelian group $V_4$, so it is $V_4$: no element of $A_4$ outside $V_4$ commutes with $x$.

**Prompt.** In each case there is a group $G$, a normal subgroup $H$ of prime index $p$, and a class of $G$ inside $H$. For each of the three classes met above ($x$ in Case 1, $y$ in Case 1, $x$ in Case 2), record into how many classes of $H$ it breaks, and whether some element of $G$ outside $H$ commutes with its elements. What pattern do you see? Which numbers of pieces never occur?

<details>
<summary>What the two cases share</summary>

| Class | $p$ | Pieces in $H$ | Something outside $H$ commutes? |
|---|---|---|---|
| double transpositions in $S_4$, $H = A_4$ | $2$ | $1$ | yes, $(1\,2)$ |
| $3$-cycles in $S_4$, $H = A_4$ | $2$ | $2$ | no |
| double transpositions in $A_4$, $H = V_4$ | $3$ | $3$ | no |

A class either stays whole or breaks into exactly $p$ pieces of equal size, and which happens is decided by one question: does some element outside $H$ commute with $x$? If $c \notin H$ commutes with $x$, then conjugating $x$ by $hd$, with $h \in H$ and $d$ commuting with $x$, gives the same as conjugating by $h$. The products $hd$ form a subgroup strictly larger than $H$, because it contains $c$, and $H$ has prime index, so they are all of $G$; so $H$ can do everything $G$ can. If nothing outside $H$ commutes with $x$, the centraliser is the same in $G$ and in $H$, so the class in $G$ is $p$ times as large as the class in $H$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.class-in-normal-subgroup-of-prime-index check=attacked -->
**Theorem (a class inside a normal subgroup of prime index).** Let $H \trianglelefteq G$ with $[G:H] = p$ a prime; $G$ may be infinite. Let $x \in H$. Since $C_H(x) = C_G(x) \cap H$, the subgroup $C_H(x)$ is a proper subgroup of $C_G(x)$ exactly when some element of $G$ outside $H$ commutes with $x$. Exactly one of the following holds.

- **(a)** Some element of $G \setminus H$ commutes with $x$. Then $G = H\, C_G(x)$ and $[C_G(x) : C_H(x)] = p$, so $|C_G(x)| = p\, |C_H(x)|$ when $C_G(x)$ is finite. And $\mathrm{cl}_G(x) = \mathrm{cl}_H(x)$: every element of $H$ that is conjugate to $x$ in $G$ is already conjugate to $x$ by an element of $H$.
- **(b)** $C_G(x) \subseteq H$. Then $C_G(x) = C_H(x)$, and $\mathrm{cl}_G(x)$ is the union of exactly $p$ classes of $H$, all of the same size. If $G$ is finite, each has $|\mathrm{cl}_G(x)|/p$ elements.

<!-- unit: kind=theorem id=grp.actions.class-splitting-in-normal-subgroup check=attacked -->
**Theorem (how a class of $G$ breaks up in a normal subgroup).** Let $N \trianglelefteq G$ and $x \in N$; $G$ may be infinite.

1. $\mathrm{cl}_G(x) \subseteq N$, and $\mathrm{cl}_G(x)$ is a union of classes of $N$.
2. For $g \in G$, $g\, \mathrm{cl}_N(x)\, g^{-1} = \mathrm{cl}_N(g x g^{-1})$. So $G$ acts transitively on the set $\Pi$ of classes of $N$ contained in $\mathrm{cl}_G(x)$, by $g \cdot K = g K g^{-1}$, and any two members of $\Pi$ have the same size.
3. $N\, C_G(x)$ is a subgroup of $G$, it is the stabiliser of $\mathrm{cl}_N(x)$ in this action, and the number of classes of $N$ in $\mathrm{cl}_G(x)$ is $|\Pi| = [G : N\, C_G(x)]$. When $[G:N]$ is finite, this number divides $[G:N]$.
4. If $G$ is finite, $|\mathrm{cl}_N(x)| = |\mathrm{cl}_G(x)| \,/\, [G : N\, C_G(x)]$.

<!-- unit: kind=theorem id=grp.actions.complement-of-index-two-is-one-class check=attacked -->
**Theorem (when the elements outside a subgroup of index $2$ form one class).** Let $H \le G$ with $[G:H] = 2$.

1. For any $G$, finite or not: $H$ is normal, and no element of $G \setminus H$ is conjugate to an element of $H$. This uses only the index.
2. Let $G$ be finite. The following are equivalent:
   - (i) $C_G(h) \subseteq H$ for every $h \in H$ other than $e$;
   - (ii) $G \setminus H$ is a single conjugacy class of $G$.
3. When (i) and (ii) hold, $C_G(a) = \lbrace e, a \rbrace$ for every $a \in G \setminus H$, so every element outside $H$ has order $2$.

<!-- unit: kind=theorem id=grp.actions.self-inverse-classes check=attacked -->
**Theorem (classes closed under inverses).** Call a conjugacy class $K$ *self-inverse* if $K^{-1} = K$, where $K^{-1} = \lbrace z^{-1} : z \in K \rbrace$. Since $K^{-1}$ is the class of $x^{-1}$ for any $x \in K$ ([[grp.actions.inverse-of-class-is-class]]), and two classes are equal or disjoint, $K$ is self-inverse exactly when some (equivalently every) $x \in K$ is conjugate to $x^{-1}$. Let $G$ be finite.

1. If $|G|$ is odd, the only self-inverse class is $\lbrace e \rbrace$: no element other than $e$ is conjugate to its inverse.
2. If $|G|$ is even, some self-inverse class other than $\lbrace e \rbrace$ exists; the class of any element of order $2$ is one.

Statement 1 holds, by Proof B below, in every group, finite or not, in which every element has finite odd order.

<!-- unit: kind=theorem id=grp.actions.few-classes check=attacked -->
**Theorem (groups with few classes).** Let $G$ be a finite group.

1. $G$ has exactly one conjugacy class if and only if $G = \lbrace e \rbrace$.
2. $G$ has exactly two conjugacy classes if and only if $|G| = 2$.
3. $G$ has exactly three conjugacy classes if and only if $G$ is cyclic of order $3$ or isomorphic to $S_3$.
4. If $|G| \ge 3$, then $G$ has at least three conjugacy classes.

<!-- unit: kind=theorem id=grp.actions.unit-fraction-equation-finite check=attacked -->
**Lemma (the unit-fraction equation has finitely many solutions).** For every positive rational number $q$ and every integer $k \ge 1$, the equation

$$q = \frac{1}{m_1} + \frac{1}{m_2} + \cdots + \frac{1}{m_k}$$

has only finitely many solutions $(m_1, \dots, m_k)$ in positive integers. In particular, for each $k$ there is a largest integer $M_k$ that occurs as an entry of a solution with $q = 1$.

<!-- unit: kind=theorem id=grp.actions.finitely-many-groups-with-k-classes check=attacked -->
**Theorem (finitely many groups with $k$ classes).** For each integer $k \ge 1$, only finitely many finite groups, up to isomorphism, have exactly $k$ conjugacy classes. More precisely, every finite group with exactly $k$ classes has order at most $M_k$, the number of the lemma.

<!-- unit: kind=theorem id=grp.actions.commuting-probability-bound check=attacked -->
**Theorem (a non-abelian group has at most $5/8$ as many classes as elements).** Let $G$ be a finite non-abelian group with $k$ conjugacy classes. Then

$$k \le \frac{|G| + |Z(G)|}{2} \le \frac{5}{8}\, |G| ,$$

and $k = \frac{5}{8}|G|$ if and only if $[G : Z(G)] = 4$. By [[grp.actions.commuting-pairs]], $k / |G|$ is the probability that two elements of $G$, chosen independently and uniformly, commute; so that probability is at most $5/8$ for a non-abelian group, with equality exactly when the centre has index $4$.

## Proofs

<!-- unit: kind=proof id=grp.actions.class-splitting-in-normal-subgroup.proof-act-on-the-pieces of=grp.actions.class-splitting-in-normal-subgroup check=attacked -->
**Proof of the general splitting theorem: let $G$ act on the pieces.**

*Idea.* Conjugating by an element of $G$ carries classes of $N$ to classes of $N$, because $N$ is normal. So $G$ permutes the pieces into which $\mathrm{cl}_G(x)$ breaks, transitively, and orbit–stabiliser counts them.

*Item 1.* For $g \in G$, $gxg^{-1} \in N$ because $N$ is normal, so $\mathrm{cl}_G(x) \subseteq N$. If $y \in \mathrm{cl}_G(x)$ and $n \in N$, then $n y n^{-1}$ is conjugate to $x$ in $G$, so it lies in $\mathrm{cl}_G(x)$. So the class $\mathrm{cl}_N(y)$ of each $y \in \mathrm{cl}_G(x)$ lies inside $\mathrm{cl}_G(x)$, and $\mathrm{cl}_G(x)$ is the union of these classes of $N$.

*Item 2.* Let $g \in G$ and $y = gxg^{-1}$. For $n \in N$,

$$g (n x n^{-1}) g^{-1} = (g n g^{-1})\, y\, (g n g^{-1})^{-1} .$$

As $n$ runs over $N$, the element $g n g^{-1}$ runs over $g N g^{-1} = N$, since $N$ is normal ([[grp.cosets.normal-subgroup]]). So $g\, \mathrm{cl}_N(x)\, g^{-1} = \mathrm{cl}_N(y)$, and the same holds with any element of $\mathrm{cl}_G(x)$ in place of $x$. Hence $g \cdot K = gKg^{-1}$ sends $\Pi$ to $\Pi$; $e \cdot K = K$ and $(gh) \cdot K = g \cdot (h \cdot K)$, so this is an action. It is transitive: every $K \in \Pi$ is $\mathrm{cl}_N(y)$ for some $y = gxg^{-1}$, and then $K = g \cdot \mathrm{cl}_N(x)$. The map $z \mapsto g z g^{-1}$ is a bijection of $G$ onto itself, so it carries $K$ bijectively onto $g \cdot K$; hence all members of $\Pi$ have the same size.

*Item 3.* Because $N$ is normal, the product of $N$ with any subgroup is a subgroup ([[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]]), so $N\, C_G(x)$ is a subgroup. For $g \in G$:

$$g \cdot \mathrm{cl}_N(x) = \mathrm{cl}_N(x) \iff gxg^{-1} \in \mathrm{cl}_N(x) \iff gxg^{-1} = n x n^{-1} \text{ for some } n \in N \iff n^{-1} g \in C_G(x) \text{ for some } n \in N \iff g \in N\, C_G(x) .$$

The first equivalence holds because $g \cdot \mathrm{cl}_N(x) = \mathrm{cl}_N(gxg^{-1})$ by item 2, and two classes of $N$ are equal exactly when they share an element. The third holds because $gxg^{-1} = nxn^{-1}$ is the same as $(n^{-1}g)\, x\, (n^{-1}g)^{-1} = x$. So the stabiliser of $\mathrm{cl}_N(x)$ is $N\, C_G(x)$, and by [[grp.actions.orbit-stabiliser]] the orbit $\Pi$ has $[G : N\, C_G(x)]$ elements. If $[G:N]$ is finite, then from $N \le N\, C_G(x) \le G$ we get $[G:N] = [G : N\, C_G(x)]\,[N\, C_G(x) : N]$ ([[grp.cosets.index-multiplicative]]), so $|\Pi|$ divides $[G:N]$.

*Item 4.* $\mathrm{cl}_G(x)$ is the disjoint union of the $|\Pi|$ members of $\Pi$, each of size $|\mathrm{cl}_N(x)|$ by item 2. $\blacksquare$

*Uses.* [[grp.actions.conjugacy-class]], [[grp.cosets.normal-subgroup]], [[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.index-multiplicative]].
*Packaging.* Direct. Item 1 lets only $N$ act by conjugation on the class $\mathrm{cl}_G(x)$, an orbit of $G$ acting on its elements, and finds that its orbits there are classes of $N$ ([[tech.act-by-conjugation-on-elements]], [[tech.restrict-the-action-to-a-subgroup]]). The third equivalence of item 3 corrects $g$ by an element of $N$ so that it fixes $x$, which is the move of [[tech.frattini-argument]].

<!-- unit: kind=proof id=grp.actions.class-in-normal-subgroup-of-prime-index.proof-subgroup-times-centraliser-is-everything of=grp.actions.class-in-normal-subgroup-of-prime-index check=attacked -->
**Proof A of the prime-index theorem: $H\,C_G(x)$ is $H$ or $G$.**

*Idea.* The subgroup $H\, C_G(x)$ sits between $H$ and $G$, and $H$ has prime index, so it is one of the two. If it is $G$, every conjugation by an element of $G$ can be done by an element of $H$.

Write $C = C_G(x)$ and $K = HC$. Since $H$ is normal, $K$ is a subgroup ([[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]]), and $H \le K \le G$. Then $p = [G:H] = [G:K]\,[K:H]$ ([[grp.cosets.index-multiplicative]]), and $p$ is prime, so $K = H$ or $K = G$. The two cases are exclusive and cover everything: $K = H$ exactly when $C \subseteq H$.

*(a)* Let $c \in C$ with $c \notin H$. Then $c \in K$ and $c \notin H$, so $K \ne H$ and $K = G$. Let $g \in G$ and write $g = hd$ with $h \in H$ and $d \in C$. Since $d$ commutes with $x$,

$$g x g^{-1} = h (d x d^{-1}) h^{-1} = h x h^{-1} \in \mathrm{cl}_H(x) .$$

So $\mathrm{cl}_G(x) \subseteq \mathrm{cl}_H(x)$, and the reverse inclusion holds because $H \subseteq G$. For the index, the second isomorphism theorem ([[grp.homs.second-isomorphism]]) applied to the subgroup $C$ and the normal subgroup $H$ gives $CH/H \cong C/(C \cap H)$. Here $CH = HC = G$ and $C \cap H = C_H(x)$, so $[C : C_H(x)] = [G : H] = p$; when $C$ is finite this is $|C| = p\, |C_H(x)|$ by [[grp.cosets.lagrange]].

*(b)* If $C \subseteq H$ then $C_H(x) = C \cap H = C$ and $K = H$. By the general splitting theorem [[grp.actions.class-splitting-in-normal-subgroup]], items 2 to 4, $\mathrm{cl}_G(x)$ is the union of $[G : HC] = [G:H] = p$ classes of $H$, all of the same size, each with $|\mathrm{cl}_G(x)|/p$ elements when $G$ is finite. $\blacksquare$

*Uses.* [[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.index-multiplicative]], [[grp.homs.second-isomorphism]], [[grp.cosets.lagrange]], [[grp.actions.class-splitting-in-normal-subgroup]].
*Packaging.* Direct, in two cases.

Part (a) is also an instance of [[grp.actions.transitive-subgroup-factorisation]]: $G$ acts transitively on $\mathrm{cl}_G(x)$ by conjugation with stabiliser $C_G(x)$ at $x$, so $H$ is transitive on it, that is $\mathrm{cl}_H(x) = \mathrm{cl}_G(x)$, if and only if $G = H\, C_G(x)$.

<!-- unit: kind=proof id=grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes of=grp.actions.class-in-normal-subgroup-of-prime-index check=attacked -->
**Proof B of the prime-index theorem, for finite $G$: compare the two class sizes.**

*Idea.* $|\mathrm{cl}_G(x)| = |G|/|C_G(x)|$ and $|\mathrm{cl}_H(x)| = |H|/|C_H(x)|$, and $|G| = p|H|$. So the whole question is whether $|C_G(x)|$ is $p\,|C_H(x)|$ or $|C_H(x)|$.

Let $G$ be finite and write $C = C_G(x)$. Either some element of $C$ lies outside $H$, or $C \subseteq H$; exactly one of the two holds, and they are the hypotheses of (a) and of (b). By [[grp.actions.class-size-is-centraliser-index]] and Lagrange's theorem,

$$|\mathrm{cl}_G(x)| = \frac{|G|}{|C|} = \frac{p\,|H|}{|C|}, \qquad |\mathrm{cl}_H(x)| = \frac{|H|}{|C_H(x)|} . \qquad (\ast)$$

*(a)* Suppose some $c \in C$ lies outside $H$. The product $HC$ is a subgroup because $H$ is normal ([[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]]); it contains $H$, so its order is a multiple of $|H|$, and it divides $|G| = p|H|$, by Lagrange's theorem. It contains $c \notin H$, so its order exceeds $|H|$. Hence $|HC| = p|H| = |G|$, and $HC = G$, being a subset of $G$ with $|G|$ elements. The product formula ([[grp.cosets.product-formula]]) gives $|HC| = |H|\,|C| / |H \cap C| = |H|\,|C|/|C_H(x)|$, so $|C| = p\,|C_H(x)|$, that is $[C : C_H(x)] = p$. Then $(\ast)$ gives $|\mathrm{cl}_G(x)| = |H|/|C_H(x)| = |\mathrm{cl}_H(x)|$. Since $\mathrm{cl}_H(x) \subseteq \mathrm{cl}_G(x)$ and the two finite sets have the same size, they are equal.

*(b)* Suppose $C \subseteq H$. Then $C_H(x) = C$, and $(\ast)$ gives $|\mathrm{cl}_G(x)| = p\,|\mathrm{cl}_H(x)|$. The group $G$ acts transitively on $\mathrm{cl}_G(x)$ by conjugation, and its normal subgroup $H$ acts on the same set by restriction; the orbits of $H$ are the classes of $H$ contained in $\mathrm{cl}_G(x)$, and one of them is $\mathrm{cl}_H(x)$. By [[grp.actions.normal-subgroup-orbits-equal-size]] they all have the same size, $|\mathrm{cl}_H(x)|$. So there are $|\mathrm{cl}_G(x)| / |\mathrm{cl}_H(x)| = p$ of them. $\blacksquare$

*Uses.* [[grp.actions.class-size-is-centraliser-index]], [[grp.cosets.lagrange]], [[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.actions.normal-subgroup-orbits-equal-size]].
*Packaging.* Direct, in two cases; in (a) an inclusion between finite sets of equal size ([[tech.compare-sizes-to-force-equality]]). In (b) the conjugation action of $G$ on its elements is cut down to the orbit $\mathrm{cl}_G(x)$ and then to the subgroup $H$, whose orbits there are the classes of $H$ ([[tech.act-by-conjugation-on-elements]], [[tech.restrict-the-action-to-a-subgroup]]).

**Comparing the two proofs.** Proof A factorises $G$ as $H\,C_G(x)$ and shows directly that every conjugating element can be replaced by one in $H$; it needs no finiteness, and it explains *why* the class does not split. Proof B only counts: it learns that the two classes have the same size and concludes that they are equal, so it needs $G$ finite, and in case (b) it borrows the equal-size statement for orbits of a normal subgroup where Proof A uses the general splitting theorem. Proof A, in both cases, and Proof B, in case (a), use that $HC_G(x)$ is a subgroup squeezed between $H$ and $G$; Proof B reaches $|HC_G(x)| = p|H|$ by divisibility, Proof A by the index. What generalises is Proof A's route through [[grp.actions.class-splitting-in-normal-subgroup]]: for a normal subgroup $N$ of any finite index the number of pieces is $[G : N\,C_G(x)]$. This is a divisor of $[G:N]$, being the index in $G$ of the subgroup $N\,C_G(x)$, which contains $N$; when $[G:N]$ is composite it need not be $1$ or $[G:N]$ ([[grp.actions.false-splitting-is-all-or-nothing]]).

<!-- unit: kind=proof id=grp.actions.complement-of-index-two-is-one-class.proof-count-distinct-conjugates of=grp.actions.complement-of-index-two-is-one-class check=attacked -->
**Proof A of the theorem on the complement of an index-2 subgroup: count the conjugates by $H$.**

*Idea.* An element $a$ outside $H$ commutes with no element of $H$ other than $e$. So its $|H|$ conjugates by elements of $H$ are all different, and they fill the $|H|$ places outside $H$.

*Part 1.* $H$ is normal because it has index $2$ ([[grp.cosets.index-two-normal]]). If $a \notin H$ and $g a g^{-1} \in H$ for some $g$, then $a = g^{-1} (g a g^{-1}) g \in H$ because $H$ is normal, which is false. So every conjugate of $a$ lies in $G \setminus H$.

*Part 2, (i) implies (ii).* Let $G$ be finite, assume (i), and fix $a \in G \setminus H$.

Step 1: $C_G(a) \cap H = \lbrace e \rbrace$. If $h \in H$, $h \ne e$, commutes with $a$, then $a \in C_G(h) \subseteq H$ by (i), which is false.

Step 2: the elements $h a h^{-1}$ with $h \in H$ are pairwise distinct. If $h a h^{-1} = h' a h'^{-1}$ with $h, h' \in H$, then $h'^{-1} h$ commutes with $a$ and lies in $H$, so $h'^{-1}h = e$ by Step 1, and $h = h'$.

Step 3: by Part 1 these $|H|$ elements lie in $G \setminus H$, which has $|G| - |H| = |H|$ elements. So they are all of $G \setminus H$, and $G \setminus H \subseteq \mathrm{cl}_G(a) \subseteq G \setminus H$. Hence $G \setminus H = \mathrm{cl}_G(a)$ is one class.

*Part 2, (ii) implies (i), and Part 3.* Assume (ii). For every $a \in G \setminus H$ the class of $a$ is $G \setminus H$, of size $|G|/2$, so $|C_G(a)| = 2$ by [[grp.actions.class-size-is-centraliser-index]]. Since $e$ and $a$ lie in $C_G(a)$ and $a \ne e$, we get $C_G(a) = \lbrace e, a \rbrace$. Then $a^2 \in C_G(a)$, and $a^2 = a$ would give $a = e$, so $a^2 = e$: this is Part 3. Now let $h \in H$, $h \ne e$, and suppose some $g \in G \setminus H$ commutes with $h$. Then $h \in C_G(g) = \lbrace e, g \rbrace$, so $h = g \notin H$ or $h = e$; both are false. So $C_G(h) \subseteq H$, which is (i). $\blacksquare$

*Uses.* [[grp.cosets.index-two-normal]], [[grp.actions.class-size-is-centraliser-index]], [[grp.cosets.lagrange]].
*Packaging.* Direct. Step 2 lets only $H$ act by conjugation on $a$: the stabiliser of $a$ in $H$ is $C_G(a) \cap H = \lbrace e \rbrace$, so the orbit of $a$ under $H$ has $|H|$ elements ([[tech.act-by-conjugation-on-elements]], [[tech.restrict-the-action-to-a-subgroup]]). Step 3 is an inclusion between finite sets of equal size ([[tech.compare-sizes-to-force-equality]]).

<!-- unit: kind=proof id=grp.actions.complement-of-index-two-is-one-class.proof-bound-the-centraliser of=grp.actions.complement-of-index-two-is-one-class check=attacked -->
**Proof B that (i) implies (ii): bound the centraliser of an outside element.**

*Idea.* The centraliser of $a$ meets $H$ only in $e$, so it cannot be bigger than the index of $H$, which is $2$. Then the class of $a$ is at least half the group.

Let $G$ be finite, assume (i), fix $a \notin H$ and put $C = C_G(a)$. Step 1 of Proof A gives $C \cap H = \lbrace e \rbrace$. The product formula ([[grp.cosets.product-formula]]) gives $|CH| = |C|\,|H|/|C \cap H| = |C|\,|H|$, and $CH \subseteq G$, so $|C|\,|H| \le |G| = 2|H|$ and $|C| \le 2$. Hence $|\mathrm{cl}_G(a)| = |G|/|C| \ge |G|/2 = |G \setminus H|$. By Part 1, $\mathrm{cl}_G(a) \subseteq G \setminus H$; a subset at least as large as the finite set containing it is that set. So $\mathrm{cl}_G(a) = G \setminus H$. $\blacksquare$

*Uses.* [[grp.cosets.product-formula]], [[grp.actions.class-size-is-centraliser-index]], and Step 1 and Part 1 of Proof A.
*Packaging.* Direct; the end is an inclusion between finite sets, the smaller at least as large as the larger ([[tech.compare-sizes-to-force-equality]]).

**Comparing the two proofs.** Both rest on the same fact, Step 1: an element outside $H$ commutes with nothing in $H$ but $e$. They differ only in which orbit they count. Proof A lets $H$ conjugate $a$ and sees $|H|$ distinct results; Proof B lets $G$ conjugate $a$ and bounds the stabiliser. By the standard of this library that is one idea in two packagings. Proof A shows a little more: the conjugates by $H$ alone already give the whole class, so $H$ acts simply transitively on $G \setminus H$ by conjugation. Neither survives for infinite groups ([[grp.actions.false-complement-one-class-for-infinite-groups]]): an injection from $H$ into $G \setminus H$ need not be onto.

<!-- unit: kind=proof id=grp.actions.self-inverse-classes.proof-pair-off-inside-the-class of=grp.actions.self-inverse-classes check=attacked -->
**Proof A of the theorem on self-inverse classes: pair each element with its inverse.**

*Idea.* Inversion is a map that undoes itself. On a self-inverse class it has no fixed point when $|G|$ is odd, so the class has even size; on the whole group it must have a fixed point other than $e$ when $|G|$ is even.

*Statement 2.* The map $g \mapsto g^{-1}$ is a bijection of $G$ that is its own inverse, so $G$ splits into the sets $\lbrace g, g^{-1} \rbrace$, each with one or two elements; it has one element exactly when $g^2 = e$. So the number of $g$ with $g^2 = e$ has the same parity as $|G|$, which is even. That number counts $e$, so there is $t \ne e$ with $t^2 = e$, that is $t = t^{-1}$. The class of $t$ contains $t$ and $t^{-1}$, so it is self-inverse, and it is not $\lbrace e \rbrace$.

*Statement 1.* Let $|G|$ be odd and let $K$ be a self-inverse class other than $\lbrace e \rbrace$. Then $e \notin K$, because $\lbrace e \rbrace$ is a class and classes are disjoint. Inversion maps $K$ onto $K^{-1} = K$ and is its own inverse. It has no fixed point in $K$: if $z = z^{-1}$ then $z^2 = e$, so the order of $z$ divides $2$; it also divides $|G|$, which is odd (Lagrange's theorem), so it is $1$ and $z = e \notin K$. So $K$ splits into pairs $\lbrace z, z^{-1} \rbrace$ and $|K|$ is even. But $|K|$ divides $|G|$ ([[grp.actions.class-size-is-centraliser-index]]), which is odd. This contradiction shows that no such $K$ exists. $\blacksquare$

*Uses.* [[grp.actions.inverse-of-class-is-class]], [[grp.actions.class-size-is-centraliser-index]], [[grp.cosets.lagrange]].
*Packaging.* Statement 2 direct; Statement 1 by contradiction. Both pair off with an involution ([[tech.pair-off-with-an-involution]]).

<!-- unit: kind=proof id=grp.actions.self-inverse-classes.proof-square-of-the-conjugating-element of=grp.actions.self-inverse-classes check=attacked -->
**Proof B of Statement 1: the square of the conjugating element.**

*Idea.* If $g$ turns $x$ into $x^{-1}$, then $g^2$ turns it back into $x$. When $g$ has odd order, $g$ is a power of $g^2$, so $g$ itself must leave $x$ alone.

Let $G$ be any group in which every element has finite odd order. Suppose $g x g^{-1} = x^{-1}$. Then

$$g^2 x g^{-2} = g (g x g^{-1}) g^{-1} = g x^{-1} g^{-1} = (g x g^{-1})^{-1} = x ,$$

so $g^2 \in C_G(x)$. Let $m = 2j + 1$ be the order of $g$. Then $(g^2)^{j+1} = g^{m+1} = g$, so $g$ lies in the subgroup generated by $g^2$, which lies in the subgroup $C_G(x)$. So $g$ commutes with $x$, and $x^{-1} = g x g^{-1} = x$. Then $x^2 = e$, so the order of $x$ divides $2$ and is odd, hence is $1$: $x = e$. So no element other than $e$ is conjugate to its inverse. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A is a parity count over a whole class; it needs $G$ finite and the fact that class sizes divide $|G|$, and the same pairing gives Statement 2. Proof B looks at one conjugating element and needs only that this element has odd order, so it proves Statement 1 for every group whose elements all have finite odd order, finite or not, and it shows more: an element that conjugates $x$ to $x^{-1}$ must commute with $x$. It says nothing about Statement 2. The two ideas are different.

<!-- unit: kind=proof id=grp.actions.few-classes.proof-unit-fractions of=grp.actions.few-classes check=attacked -->
**Proof A of the theorem on few classes: solve the class equation divided by $|G|$.**

*Idea.* The class sizes are $|G|$ divided by the orders of centralisers, and they add up to $|G|$. Dividing by $|G|$ writes $1$ as a sum of $k$ unit fractions, one of which is $1/|G|$. For $k \le 3$ the solutions can be listed, and each candidate is then identified or ruled out.

Let $n = |G|$, let $k$ be the number of classes, and choose representatives $x_1 = e, x_2, \dots, x_k$, one from each class. Put $c_i = |C_G(x_i)|$. The class of $x_i$ has $n / c_i$ elements ([[grp.actions.class-size-is-centraliser-index]]), and the classes partition $G$ ([[grp.actions.class-equation]]), so

$$1 = \frac{1}{c_1} + \frac{1}{c_2} + \cdots + \frac{1}{c_k}, \qquad c_1 = n, \qquad c_i \text{ divides } n . \qquad (\ast)$$

For $i \ge 2$, $C_G(x_i)$ contains $e$ and $x_i \ne e$, so $c_i \ge 2$.

*Statement 1.* $\lbrace e \rbrace$ is a class. If it is the only one, $G = \lbrace e \rbrace$; and the trivial group has one class.

*Statement 2.* With $k = 2$, $(\ast)$ reads $1/c_2 = (n-1)/n$, so $c_2 = n/(n-1)$ is an integer. Then $n - 1$ divides $n$ and hence divides $n - (n-1) = 1$, so $n = 2$. Conversely a group of order $2$ is abelian, so each of its two elements is a class.

*Statement 3.* With $k = 3$, order the two other classes so that $c_2 \ge c_3 \ge 2$; also $c_2 \le n$, since $c_2$ divides $n$. If $c_3 \ge 4$ the right side of $(\ast)$ is at most $3/4$. If $c_3 = 3$, then $1/n + 1/c_2 = 2/3$ with both terms at most $1/3$, so $c_2 = n = 3$. If $c_3 = 2$, then $1/n + 1/c_2 = 1/2$: $c_2 = 2$ would need $1/n = 0$; $c_2 = 3$ gives $n = 6$; $c_2 = 4$ gives $n = 4$; and $c_2 \ge 5$ gives $1/n \ge 1/2 - 1/5 = 3/10$, so $n \le 3 < c_2$, impossible. (Compare [[x.grp.actions.orbit-stabiliser.16]], where the same arithmetic appears; nothing is taken from it here.) So $(n;\, c_2, c_3)$ is $(3;\, 3, 3)$, $(4;\, 4, 2)$ or $(6;\, 3, 2)$.

- $n = 3$. A group of prime order is cyclic, since any element other than $e$ generates a subgroup whose order divides $3$ and exceeds $1$. It is abelian with three one-element classes. So $C_3$ qualifies.
- $n = 4$ with $c_2 = 4$, $c_3 = 2$. The classes have sizes $1, 1, 2$, so $Z(G)$, the union of the one-element classes, has $2$ elements and index $2$. A group of order $2$ is cyclic, so $G/Z(G)$ is cyclic and $G$ is abelian ([[grp.cosets.quotient-by-centre-cyclic]]). But then every class has one element, not $2$. No group occurs.
- $n = 6$ with class sizes $1, 2, 3$. Let $K$ be the class of size $3$ and $t \in K$. Then $|C_G(t)| = 2$, so $C_G(t) = \lbrace e, t \rbrace$ and $t$ has order $2$. Let $L$ be the class of size $2$; for $y \in L$, $|C_G(y)| = 3$, so $y$ has order $3$. The group $G$ acts on the $3$-element set $K$ by conjugation; let $M$ be the kernel. $M$ is a normal subgroup ([[grp.actions.permutation-representation]]), so it is a union of classes containing $\lbrace e \rbrace$ ([[grp.actions.normal-subgroup-is-union-of-classes]]), and its order divides $6$. The possible unions have $1$, $1 + 2 = 3$, $1 + 3 = 4$ or $6$ elements, and $4$ does not divide $6$. If $M = G$, then $t$ commutes with everything and its class has one element, not three. If $M = \lbrace e \rbrace \cup L$, then $y \in L$ commutes with $t$, so $y \in C_G(t) = \lbrace e, t \rbrace$, which is false. So $M = \lbrace e \rbrace$, the homomorphism $G \to \mathrm{Sym}(K)$ is injective, and since both groups have order $6$ it is an isomorphism: $G \cong \mathrm{Sym}(K) \cong S_3$. Conversely $S_3$ has the three classes $\lbrace e \rbrace$, the three transpositions and the two $3$-cycles.

*Statement 4.* If $|G| \ge 3$, then $k \ne 1$ by Statement 1 and $k \ne 2$ by Statement 2, so $k \ge 3$. $\blacksquare$

*Uses.* [[grp.actions.class-size-is-centraliser-index]], [[grp.actions.class-equation]], [[grp.cosets.quotient-by-centre-cyclic]], [[grp.actions.permutation-representation]], [[grp.actions.normal-subgroup-is-union-of-classes]], [[grp.cosets.lagrange]].
*Packaging.* Direct: a finite case analysis on the arithmetic, then on the groups. The case $n = 4$ rules out a cyclic quotient by the centre ([[tech.rule-out-cyclic-central-quotient]]); the case $n = 6$ finds the kernel $M$ among the unions of classes ([[tech.build-normal-subgroups-from-classes]]) and then identifies $G$ by its faithful action on $K$ and its order ([[tech.identify-by-a-faithful-action-and-order]]).

<!-- unit: kind=proof id=grp.actions.few-classes.proof-element-orders of=grp.actions.few-classes check=attacked -->
**Proof B of the forward direction of Statement 2 (with Statement 1, this gives Statement 4): all non-identity elements would have one prime order.**

*Idea.* If all elements other than $e$ are conjugate, they all have the same order, which must be a prime $p$. For $p = 2$ the group is abelian; for odd $p$ every element would be conjugate to its inverse in a group of odd order.

Let $G$ be finite with exactly two classes, so $|G| \ge 2$ and all elements other than $e$ form one class. Conjugate elements have the same order ([[grp.actions.conjugacy-class]]), so every element other than $e$ has one order $m \ge 2$. For each prime $q$ dividing $|G|$, Cauchy's theorem ([[grp.actions.cauchy]]) gives an element of order $q$, so $q = m$. Hence $m$ is a prime $p$ and $p$ is the only prime dividing $|G|$.

If $p = 2$, then $g^2 = e$ for every $g$, so $G$ is abelian ([[grp.foundations.exponent-two-abelian]]); every class of an abelian group has one element, and two classes means $|G| = 2$.

If $p$ is odd, $|G|$ is a power of $p$ and so odd. Take $x \ne e$. Then $x^{-1} \ne e$, and $x^{-1} \ne x$ because $x^2 \ne e$ (the order $p$ of $x$ is odd). So $x^{-1}$ lies in the one class other than $\lbrace e \rbrace$, which is the class of $x$: $x$ is conjugate to $x^{-1}$. This contradicts Statement 1 of [[grp.actions.self-inverse-classes]]. So $p = 2$ and $|G| = 2$.

The converse is the one line of Proof A: a group of order $2$ is abelian, so each of its two elements is a class. And Statement 4 follows as at the end of Proof A, from Statement 1 and Statement 2: a group of order at least $3$ has neither one class nor two. $\blacksquare$

*Uses.* [[grp.actions.conjugacy-class]], [[grp.actions.cauchy]], [[grp.foundations.exponent-two-abelian]], [[grp.actions.self-inverse-classes]].
*Packaging.* Direct, with the case of odd $p$ by contradiction.

**Comparing the two proofs.** Proof A uses nothing but the sizes of the classes: it is arithmetic followed by identification, and the same arithmetic extends to any number of classes, which is the next theorem. Proof B uses the orders of the elements, Cauchy's theorem and the theorem on self-inverse classes; it sees nothing about three classes, but it explains *which* obstruction rules out large groups with two classes: the inverse of an element would have to be conjugate to it. The ideas are different.

<!-- unit: kind=proof id=grp.actions.unit-fraction-equation-finite.proof-bound-the-smallest-denominator of=grp.actions.unit-fraction-equation-finite check=attacked -->
**Proof A of the lemma: bound the smallest denominator, and induct on $k$ for all $q$ at once.**

*Idea.* The largest of $k$ terms is at least the average, so the smallest denominator is at most $k/q$. Fixing it leaves an equation with one term fewer, but with a different left side; so the statement is proved for every positive rational $q$, not only for $1$.

Induction on $k$, the statement for $k$ being: for every positive rational $q$ there are finitely many solutions with $k$ terms.

*$k = 1$.* $q = 1/m_1$ forces $m_1 = 1/q$: at most one solution.

*From $k - 1$ to $k$, for $k \ge 2$.* Let $(m_1, \dots, m_k)$ be a solution and let $i$ be an index at which $m_i$ is least. Then $1/m_i$ is the largest of the $k$ terms, so $q \le k/m_i$, that is $m_i \le k/q$. Removing the $i$-th term leaves a solution with $k - 1$ terms of

$$q - \frac{1}{m_i} = \sum_{j \ne i} \frac{1}{m_j} ,$$

whose left side is a rational number, positive because it is a sum of $k - 1 \ge 1$ positive terms. So every solution is obtained by choosing an index $i$ ($k$ choices), a positive integer $m \le k/q$ with $q - 1/m > 0$ (finitely many choices), and a solution with $k - 1$ terms of $q - 1/m$ (finitely many, by the induction hypothesis applied to the positive rational $q - 1/m$), and then inserting $m$ in position $i$. So there are finitely many solutions. $\blacksquare$

*Uses.* Nothing beyond arithmetic.
*Packaging.* Induction on $k$, with the statement strengthened from $q = 1$ to every positive rational $q$ ([[tech.strengthen-the-statement-to-induct]]), and an extreme term chosen ([[tech.choose-an-extremal-object]]).

<!-- unit: kind=proof id=grp.actions.unit-fraction-equation-finite.proof-pass-to-a-subsequence of=grp.actions.unit-fraction-equation-finite check=attacked -->
**Proof B of the lemma: an infinite family of solutions would have a part that shrinks to nothing.**

*Idea.* From infinitely many solutions extract a sequence in which each entry is either constant or grows without bound. The growing entries contribute a sum that tends to $0$, but it always equals the same positive number.

Suppose, for a contradiction, that the equation has infinitely many solutions, and list distinct solutions $s^{(1)}, s^{(2)}, \dots$. Treat the positions $1, \dots, k$ in turn. At position $i$, look at the $i$-th entries of the solutions in the current sequence. If they take finitely many values, one value occurs infinitely often; keep only the solutions with that value there. Otherwise they take infinitely many positive integer values, so they are unbounded, and we can keep a subsequence along which they strictly increase. Either way an infinite sequence of distinct solutions remains, and what was arranged at earlier positions is kept. After position $k$, every position is *constant* (the same entry in every solution of the sequence) or *increasing* (strictly increasing along it).

Let $U$ be the set of increasing positions and $c = q - \sum_{i \notin U} 1/m_i$, which is the same for every solution of the sequence. The solutions are distinct, so not every position is constant, and $U$ is not empty. For the $j$-th solution of the sequence,

$$c = \sum_{i \in U} \frac{1}{m_i^{(j)}} .$$

The right side is positive, so $c > 0$. A strictly increasing sequence of positive integers has $j$-th term at least $j$, so the right side is at most $|U|/j$. Hence $0 < c \le |U|/j$ for every $j$, which is impossible. $\blacksquare$

*Uses.* Nothing beyond arithmetic.
*Packaging.* Contradiction, after extracting a subsequence position by position.

**Comparing the two proofs.** Proof A is constructive: it bounds the smallest denominator and so, unwound, bounds every denominator in terms of $k$ and $q$ (Exercise 17 makes the bound explicit). It needs the stronger statement for every $q$, because removing a term changes the left side. Proof B works with $q = 1$ directly and needs no strengthening, but it gives no bound at all: it shows only that an infinite family is impossible. The ideas are different, a greedy bound against a limiting argument.

<!-- unit: kind=proof id=grp.actions.finitely-many-groups-with-k-classes.proof-bounded-denominators of=grp.actions.finitely-many-groups-with-k-classes check=attacked -->
**Proof of the finiteness theorem: the order is one of the denominators.**

*Idea.* Dividing the class equation by $|G|$ gives a solution of $1 = \sum 1/m_i$ with $k$ terms in which $|G|$ itself is a denominator. There are finitely many solutions, so $|G|$ is bounded, and there are finitely many groups of each order.

Let $G$ be finite with exactly $k$ classes, with representatives $x_1 = e, \dots, x_k$ and $c_i = |C_G(x_i)|$. As in Proof A of [[grp.actions.few-classes]], the class sizes $|G|/c_i$ ([[grp.actions.class-size-is-centraliser-index]]) add up to $|G|$ ([[grp.actions.class-equation]]), so $(c_1, \dots, c_k)$ is a solution of $1 = 1/m_1 + \cdots + 1/m_k$ in positive integers. Its entry $c_1 = |C_G(e)| = |G|$. By [[grp.actions.unit-fraction-equation-finite]] the solutions are finitely many, so $|G| \le M_k$.

It remains to see that there are finitely many groups of each order $n$, up to isomorphism. Let $|G| = n$ and choose a bijection $\beta$ from $\lbrace 1, \dots, n \rbrace$ to $G$. Defining $i \ast j = \beta^{-1}(\beta(i)\beta(j))$ makes $\lbrace 1, \dots, n \rbrace$ a group, and $\beta$ is an isomorphism from it to $G$. This group is determined by its multiplication table, a function from pairs of elements of $\lbrace 1, \dots, n \rbrace$ to $\lbrace 1, \dots, n \rbrace$, and there are $n^{n^2}$ such functions. So every group of order $n$ is isomorphic to one of at most $n^{n^2}$ groups, and every finite group with $k$ classes is isomorphic to one of at most $\sum_{n \le M_k} n^{n^2}$ groups. $\blacksquare$

*Uses.* [[grp.actions.class-size-is-centraliser-index]], [[grp.actions.class-equation]], [[grp.actions.unit-fraction-equation-finite]].
*Packaging.* Direct.

No proof of this theorem by a different idea is known to the writer of this lesson. The bound $M_k$ is far from the truth for $k \ge 4$: $M_4 = 42$ ([[grp.actions.eg-unit-fraction-solutions]]), but the largest group with four classes has order $12$ (Exercise 16).

<!-- unit: kind=proof id=grp.actions.commuting-probability-bound.proof-centre-has-index-at-least-four of=grp.actions.commuting-probability-bound check=attacked -->
**Proof of the bound $5/8$: count classes of size $1$ and classes of size at least $2$.**

*Idea.* The central elements are the classes of size $1$; every other class has at least $2$ elements. And the centre of a non-abelian group has index at least $4$.

Let $Z = Z(G)$. The classes with one element are exactly the one-element sets $\lbrace z \rbrace$ with $z \in Z$ ([[grp.actions.conjugacy-class]]); there are $|Z|$ of them. The other classes cover the remaining $|G| - |Z|$ elements and each has at least $2$, so there are at most $(|G| - |Z|)/2$ of them. Hence

$$k \le |Z| + \frac{|G| - |Z|}{2} = \frac{|G| + |Z|}{2} .$$

The group $G/Z$ is not cyclic, since otherwise $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]); groups of order $1$, $2$ and $3$ are cyclic; so $[G:Z] \ge 4$ and $|Z| \le |G|/4$. Hence $k \le (|G| + |G|/4)/2 = \frac{5}{8}|G|$.

*Equality.* If $k = \frac{5}{8}|G|$, both inequalities above are equalities, and in particular $|Z| = |G|/4$. Conversely, let $[G:Z] = 4$ and let $x \notin Z$. Then $Z \le C_G(x) \le G$, with $C_G(x) \ne Z$ because $x \in C_G(x)$, and $C_G(x) \ne G$ because $x$ is not central. From $4 = [G : C_G(x)]\,[C_G(x) : Z]$ ([[grp.cosets.index-multiplicative]]) with both factors greater than $1$, both are $2$. So every class outside $Z$ has exactly $2$ elements ([[grp.actions.class-size-is-centraliser-index]]), and

$$k = |Z| + \frac{|G| - |Z|}{2} = \frac{|G|}{4} + \frac{3|G|}{8} = \frac{5}{8}|G| . \qquad \blacksquare$$

*Uses.* [[grp.actions.conjugacy-class]], [[grp.cosets.quotient-by-centre-cyclic]], [[grp.cosets.index-multiplicative]], [[grp.actions.class-size-is-centraliser-index]].
*Packaging.* Direct; the bound $[G:Z] \ge 4$ rules out a cyclic quotient by the centre ([[tech.rule-out-cyclic-central-quotient]]).

The same bound comes from the formula $k = \frac{1}{|G|}\sum_{x \in G} |C_G(x)|$ of [[grp.actions.commuting-pairs]]: the term is $|G|$ for $x \in Z$ and at most $|G|/2$ otherwise, since $C_G(x)$ is then a proper subgroup. That is the same idea read through orbit–stabiliser (a class of size at least $2$ is a centraliser of index at least $2$), not a second one.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-splitting-in-dihedral check=attacked -->
**Example (the rotations of $D_n$).** Let $n \ge 3$ and $D_n = \lbrace r^i, r^i s : 0 \le i < n \rbrace$ with $r^n = e$, $s^2 = e$ and $s r s^{-1} = r^{-1}$ ([[grp.zoo.dn]]). Let $R = \langle r \rangle$, of index $2$. For $1 \le j \le n - 1$, the class of $r^j$ in $D_n$ is $\lbrace r^j, r^{-j} \rbrace$, and a reflection conjugates $r^j$ to its inverse: $(r^i s)\, r^j\, (r^i s)^{-1} = r^i (s r^j s^{-1}) r^{-i} = r^{-j}$. So the reflection $r^i s$ commutes with $r^j$ exactly when $r^{2j} = e$, that is when $n$ divides $2j$.

- If $r^j \ne r^{-j}$, nothing outside $R$ commutes with $r^j$, and by part (b) of [[grp.actions.class-in-normal-subgroup-of-prime-index]] the class splits into two classes of $R$: here $\lbrace r^j \rbrace$ and $\lbrace r^{-j} \rbrace$, as it must since $R$ is abelian.
- If $n$ is even and $j = n/2$, the class is $\lbrace r^{n/2} \rbrace$ and every reflection commutes with it: part (a).

For $n$ odd, $C_{D_n}(r^j) = R$ for every $j$ from $1$ to $n - 1$, so condition (i) of [[grp.actions.complement-of-index-two-is-one-class]] holds and the $n$ reflections form one class. For $n$ even, $r^{n/2}$ is central and condition (i) fails; indeed the reflections then form two classes, $\lbrace r^{2i} s \rbrace$ and $\lbrace r^{2i+1} s \rbrace$ ([[x.grp.actions.class-equation.07]]).

<!-- unit: kind=example id=grp.actions.eg-unit-fraction-solutions check=attacked,script -->
**Example (the unit-fraction equation for small $k$).** Write the solutions of $1 = 1/m_1 + \cdots + 1/m_k$ with $m_1 \le \cdots \le m_k$.

| $k$ | number of solutions | largest entry $M_k$ |
|---|---|---|
| $1$ | $1$ | $1$ |
| $2$ | $1$ | $2$ |
| $3$ | $3$ | $6$ |
| $4$ | $14$ | $42$ |
| $5$ | $147$ | $1806$ |

For $k = 3$ the solutions are $(2, 3, 6)$, $(2, 4, 4)$ and $(3, 3, 3)$. The centralisers of the three classes of $S_3$ have orders $2, 3, 6$ and those of $C_3$ have orders $3, 3, 3$; no group gives $(2, 4, 4)$, by the case $n = 4$ of Proof A of [[grp.actions.few-classes]]. For $k = 4$ the fourteen solutions are

$$\begin{aligned} &(2,3,7,42),\ (2,3,8,24),\ (2,3,9,18),\ (2,3,10,15),\ (2,3,12,12),\ (2,4,5,20),\ (2,4,6,12),\\ &(2,4,8,8),\ (2,5,5,10),\ (2,6,6,6),\ (3,3,4,12),\ (3,3,6,6),\ (3,4,4,6),\ (4,4,4,4). \end{aligned}$$

Exercise 16 decides which of them come from groups. The values of $M_k$ in the table satisfy $M_{k+1} = M_k(M_k + 1)$ for $k = 1, 2, 3, 4$; the table is computed, and whether the pattern continues is not settled here.

<!-- unit: kind=example id=grp.actions.eg-commuting-probability-examples check=attacked,script -->
**Example (the bound $5/8$ in small groups).** $S_3$ has $|Z| = 1$ and $k = 3$: the bound $(|G| + |Z|)/2 = 7/2$ is not reached, and the commuting probability is $3/6 = 1/2$. $D_4$ and $Q_8$ ([[grp.zoo.q8]]) have centres of order $2$, so index $4$, and $k = 5 = \frac{5}{8} \cdot 8$: they attain the bound. $D_5$ has trivial centre and $k = 4$, a probability of $2/5$.

<!-- unit: kind=false-statement id=grp.actions.false-conjugate-in-group-conjugate-in-subgroup check=attacked,script -->
**False: "if two elements of a subgroup $H$ are conjugate in $G$, they are conjugate in $H$", even for $H$ normal of index $2$.**

*Why it is tempting.* Conjugacy looks like a property of the two elements, not of the group doing the conjugating; and the double transpositions in the pair behave this way.

*Witness.* $G = S_3$ and $H = A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, normal of index $2$. The $3$-cycles $(1\,2\,3)$ and $(1\,3\,2)$ are conjugate in $S_3$, by $(1\,2)$, but $A_3$ is abelian, so its classes have one element each.

*Where the argument fails.* Conjugation by $g = hc$ with $c \in C_G(x)$ can be replaced by conjugation by $h$, but only when the coset of $g$ contains an element of $C_G(x)$. Here $C_{S_3}((1\,2\,3)) = A_3$ meets no coset but $A_3$ itself, which is case (b) of [[grp.actions.class-in-normal-subgroup-of-prime-index]].

<!-- unit: kind=false-statement id=grp.actions.false-splitting-is-all-or-nothing check=attacked -->
**False: "for $N$ normal of index $m$, a class of $G$ inside $N$ either stays one class of $N$ or splits into $m$ classes."**

*Why it is tempting.* It is the prime-index theorem with "prime" dropped, and for $m = 2$ and $m = 3$ it is true.

*Witness.* $G = D_6$, of order $12$, and $N = \langle r^2 \rangle = \lbrace e, r^2, r^4 \rbrace$, normal (it is the set of rotations of order dividing $3$, a union of classes) of index $4$. The class of $r^2$ in $D_6$ is $\lbrace r^2, r^4 \rbrace$, and $N$ is abelian, so it splits into $2$ classes of $N$: neither $1$ nor $4$. As [[grp.actions.class-splitting-in-normal-subgroup]] predicts, $C_{D_6}(r^2) = \langle r \rangle$, so $N\, C_{D_6}(r^2) = \langle r \rangle$ has order $6$ and index $2$.

*No smaller group will do.* A witness needs $N \ne \lbrace e \rbrace$ (the class of $x$ must have more than one element, so $x \ne e$), and $[G:N]$ neither $1$ nor prime, since for prime index the theorem holds; so $[G:N] \ge 4$ and $|G| \ge 8$. Of the orders $8$ to $11$, only $8$ allows a normal subgroup $N \ne \lbrace e \rbrace$ of composite index, and then $|N| = 2$. A normal subgroup of order $2$ is central (its element other than $e$ is a class of one element, since its class lies in $N$ and avoids $e$), so every class inside $N$ has one element and nothing splits.

*Where the argument fails.* The proof of the prime-index theorem uses that $N\,C_G(x)$, a subgroup between $N$ and $G$, must be $N$ or $G$. For composite index there is room in between, and the number of pieces is the index of that intermediate subgroup.

<!-- unit: kind=false-statement id=grp.actions.false-conjugate-to-inverse-forces-order-two check=attacked,script -->
**False: "if $x$ is conjugate to $x^{-1}$, then $x^2 = e$."**

*Why it is tempting.* It is true in every group of odd order, by [[grp.actions.self-inverse-classes]], and true in every abelian group.

*Witness.* In $S_3$, $(1\,2)(1\,2\,3)(1\,2)^{-1} = (2\,1\,3) = (1\,3\,2) = (1\,2\,3)^{-1}$, and $(1\,2\,3)$ has order $3$.

*Where the argument fails.* In Proof B of [[grp.actions.self-inverse-classes]], $g^2 \in C_G(x)$ still holds: here $g = (1\,2)$ and $g^2 = e$. The next step, that $g$ is a power of $g^2$, needs $g$ to have odd order, and $(1\,2)$ has order $2$.

<!-- unit: kind=false-statement id=grp.actions.false-subgroup-has-no-more-classes check=attacked -->
**False: "a subgroup has at most as many conjugacy classes as the group."**

*Why it is tempting.* A subgroup is smaller, and for abelian groups the number of classes is the order.

*Witness.* $D_5$, of order $10$, has $4$ classes: $\lbrace e \rbrace$, $\lbrace r, r^4 \rbrace$, $\lbrace r^2, r^3 \rbrace$ and the five reflections. Its subgroup $\langle r \rangle \cong C_5$ is abelian and has $5$ classes.

*No smaller group will do.* If $G$ is abelian then $k(H) = |H| \le |G| = k(G)$. If $G$ is not abelian and $H$ is a proper subgroup, then $k(H) \le |H| \le |G|/2$ by Lagrange's theorem, so a witness needs $k(G) < |G|/2$. The non-abelian groups of order less than $10$ have order $6$ or $8$: groups of prime order are cyclic, and groups of order $4$ and $9$ are abelian ([[x.grp.actions.class-equation.08]]). A non-abelian group of order $6$ has $[G : Z(G)] \ge 4$ (as in the proof of [[grp.actions.commuting-probability-bound]]) and this index divides $6$, so $Z(G) = \lbrace e \rbrace$; the other $5$ elements fall into classes whose sizes divide $6$ and exceed $1$, which forces sizes $2$ and $3$. So it has $3$ classes, and $3 = 6/2$. A non-abelian group $G$ of order $8$ has $[G : Z(G)] \ge 4$ (as in the proof of [[grp.actions.commuting-probability-bound]]), and $Z(G) \ne \lbrace e \rbrace$, because otherwise the $7$ non-identity elements would fall into classes of sizes dividing $8$ and greater than $1$, all even. So $|Z(G)| = 2$. A non-central $x$ has $C_G(x)$ containing $Z(G)$ and $x$, so $|C_G(x)| \ge 4$ and its class has at most $2$ elements; hence exactly $2$, and $k(G) = 2 + 6/2 = 5 > 4$.

*Where the argument fails.* Each class of $G$ meets $H$ in a union of classes of $H$, and one class of $G$ can contain several classes of $H$: here $\lbrace r, r^4 \rbrace$ and $\lbrace r^2, r^3 \rbrace$ each split in two. Meanwhile classes of $G$ that miss $H$ (the reflections) count for $G$ only.

<!-- unit: kind=false-statement id=grp.actions.false-any-sum-of-divisors-is-a-class-equation check=attacked -->
**False: "every way of writing $n$ as a sum of divisors of $n$, at least one of them $1$, is the class equation of some group of order $n$."**

*Why it is tempting.* A class equation is such a sum, by [[grp.actions.class-equation]], and the conditions look like the only ones.

*Witness.* $4 = 1 + 1 + 2$. A group of order $4$ with this class equation would have a centre of $2$ elements (the classes of size $1$), so a quotient $G/Z(G)$ of order $2$, which is cyclic; then $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]) and all its classes would have one element. Likewise $6 = 1 + 1 + 2 + 2$ fails: the centre would have index $3$, and a group of order $3$ is cyclic.

*Where the argument fails.* A class equation carries more structure than divisibility. The number of $1$s is $|Z(G)|$, which is a subgroup of every centraliser, so it divides every $|C_G(x)|$; every class size divides $[G : Z(G)]$; and $[G:Z(G)]$ is never prime.

<!-- unit: kind=false-statement id=grp.actions.false-every-group-has-non-trivial-centre check=attacked,script -->
**False: "the class equation shows that every finite group with more than one element has a non-trivial centre."**

*Why it is tempting.* For a group of prime power order the class equation does show it ([[grp.actions.eg-centre-of-a-p-group]]), and the argument seems to use nothing special.

*Witness.* $S_3$: its class equation is $6 = 1 + 2 + 3$, and $Z(S_3) = \lbrace e \rbrace$.

*Where the argument fails.* The argument needs one prime $p$ dividing $|G|$ and every class size greater than $1$; then $p$ divides $|Z(G)|$. In $S_3$ the sizes $2$ and $3$ have no common prime factor.

<!-- unit: kind=false-statement id=grp.actions.false-equal-centraliser-orders-conjugate check=attacked -->
**False: "two elements whose centralisers have the same order are conjugate."**

*Why it is tempting.* Conjugate elements have conjugate centralisers, of the same order, and the class size is determined by the centraliser order; it looks as though the order should determine the class.

*Witness.* In $C_2$ the two elements both have centraliser $C_2$ and are not conjugate. With non-central elements: in $D_4$, $C_{D_4}(r) = \langle r \rangle$ and $C_{D_4}(s) = \lbrace e, s, r^2, r^2 s \rbrace$ both have order $4$, but $r$ is a rotation and $s$ a reflection, in different classes. In $Q_8$, $i$ and $j$ behave the same way.

*No smaller group will do, for non-central elements.* A group of order less than $8$ with a non-central element is non-abelian, so it has order $6$ (groups of prime order are cyclic and groups of order $4$ are abelian, [[x.grp.actions.class-equation.08]]). Its centre has index at least $4$ (its quotient by the centre is not cyclic, [[grp.cosets.quotient-by-centre-cyclic]]) and dividing $6$, so the centre is $\lbrace e \rbrace$; the other $5$ elements fall into classes whose sizes divide $6$ and exceed $1$, so of sizes $2$ and $3$. So the centralisers of its non-central elements have orders $3$ and $2$, one order for each class.

*Where the argument fails.* The centraliser order fixes the size of the class, not the class: several classes can have the same size.

<!-- unit: kind=false-statement id=grp.actions.false-complement-one-class-for-infinite-groups check=attacked -->
**False: "Part 2 of the theorem on the complement of an index-2 subgroup holds for infinite groups" (finiteness dropped).**

*Why it is tempting.* Part 1 holds for every group, and condition (i) makes sense for every group.

*Witness.* The infinite dihedral group ([[grp.zoo.infinite-dihedral]]), with elements $r^k$ and $r^k s$ for $k \in \mathbb{Z}$, where $r$ has infinite order, $s^2 = e$ and $s r s^{-1} = r^{-1}$. Let $H = \langle r \rangle$, of index $2$. For $k \ne 0$, $(r^i s)\, r^k\, (r^i s)^{-1} = r^{-k} \ne r^k$, so no element outside $H$ commutes with $r^k$, and condition (i) holds. But

$$r^j (r^k s) r^{-j} = r^{k + 2j} s, \qquad (r^j s)(r^k s)(r^j s)^{-1} = r^{2j - k} s ,$$

so conjugation never changes the parity of $k$: the elements outside $H$ form two classes, $\lbrace r^k s : k \text{ even} \rbrace$ and $\lbrace r^k s : k \text{ odd} \rbrace$.

*Where the argument fails.* Steps 1 and 2 of Proof A survive: the map $h \mapsto h a h^{-1}$ from $H$ to $G \setminus H$ is injective. Step 3 compares the sizes of two finite sets; for infinite sets an injection need not be onto, and here its image is only half of $G \setminus H$. Testing a counting proof in this way, by running it in an infinite group, is [[tech.test-against-infinite-groups]].

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $D_4 = \lbrace e, r, r^2, r^3, s, rs, r^2 s, r^3 s \rbrace$, with $r^4 = e$, $s^2 = e$ and $s r s^{-1} = r^{-1}$, the conjugacy classes are $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$ and $\lbrace rs, r^3 s \rbrace$. Let $R = \langle r \rangle$ and $K = \lbrace e, r^2, s, r^2 s \rbrace$, both of index $2$. For each of $R$ and $K$, list the classes of $D_4$ contained in it, and say which of them are single classes of the subgroup and which split. How many classes do $R$ and $K$ have?

<details>
<summary>Solution</summary>

**Answer.** $R$ contains $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$ and $\lbrace r, r^3 \rbrace$; the last splits into $\lbrace r \rbrace$ and $\lbrace r^3 \rbrace$. $K$ contains $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$ and $\lbrace s, r^2 s \rbrace$; the last splits into $\lbrace s \rbrace$ and $\lbrace r^2 s \rbrace$. Each subgroup has $4$ classes.

A class of $D_4$ lies in $R$ or $K$ or misses it, because $R$ and $K$ are normal (index $2$), hence unions of classes. Both subgroups are abelian: $R$ is cyclic, and $K$ has order $4$ with $s$ and $r^2$ commuting ($r^2$ is central). So every class of $R$ or $K$ has one element, and a class of $D_4$ with two elements splits. This agrees with [[grp.actions.class-in-normal-subgroup-of-prime-index]]: $C_{D_4}(r) = R$ and $C_{D_4}(s) = K$, so nothing outside the subgroup commutes with $r$ or with $s$ (case (b), two pieces), while $r^2$ commutes with everything (case (a)). Each subgroup has $4$ elements and so $4$ classes, fewer than the $5$ of $D_4$.

**Techniques.** None from the registry. The subgroups are abelian, so their classes are read off at once, and the prime-index theorem is applied as a check.

**Where else.** The same reading for $A_n$ inside $S_n$ is [[grp.permutations.class-splitting-in-an]]. In $D_4$ the reflections outside $R$ do not form one class, because condition (i) of [[grp.actions.complement-of-index-two-is-one-class]] fails at the central $r^2$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** Two elements of a finite group $G$ are chosen independently and uniformly at random. True or false?

(a) For some finite group, the probability that they commute is $3/4$.
(b) For some group of order $16$, the probability that they commute is exactly $5/8$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

The probability is $k(G)/|G|$ by [[grp.actions.commuting-pairs]].

(a) For an abelian group it is $1$. For a non-abelian group it is at most $5/8 < 3/4$ by [[grp.actions.commuting-probability-bound]]. So $3/4$ never occurs.

(b) Take $G = D_4 \times C_2$. An element $(a, b)$ is central exactly when $a$ is central in $D_4$ and $b$ is central in $C_2$, because $(a,b)(a',b') = (a',b')(a,b)$ holds for all $(a', b')$ exactly when $aa' = a'a$ for all $a'$ and $bb' = b'b$ for all $b'$. So $Z(G) = \lbrace e, r^2 \rbrace \times C_2$ has $4$ elements and index $4$. By the equality case of [[grp.actions.commuting-probability-bound]], $k(G) = \frac{5}{8} \cdot 16 = 10$, and the probability is $5/8$.

**Techniques.** None from the registry. The bound and its equality case are applied directly.

**Where else.** The values $5/8$ for $D_4$ and $Q_8$, and $1/2$ for $S_3$, are in [[grp.actions.eg-commuting-probability-examples]]. Any $G \times A$ with $[G : Z(G)] = 4$ and $A$ abelian also attains $5/8$, by the same computation of the centre.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Let $x = (1\,2)(3\,4)$ in $S_4$ and $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, a normal subgroup of index $6$.

(a) Find $|C_{S_4}(x)|$, the subgroup $V_4\, C_{S_4}(x)$, and the number of classes of $V_4$ into which the class of $x$ in $S_4$ breaks.
(b) Do the same for $y = (1\,2\,3)$ and the normal subgroup $A_4$.

<details>
<summary>Solution</summary>

**Answer.** (a) $|C_{S_4}(x)| = 8$; $V_4\,C_{S_4}(x) = C_{S_4}(x)$, of order $8$; $3$ pieces. (b) $|C_{S_4}(y)| = 3$; $A_4\,C_{S_4}(y) = A_4$; $2$ pieces.

(a) The class of $x$ in $S_4$ is the three double transpositions ([[grp.permutations.conjugacy-is-cycle-type]]), so $|C_{S_4}(x)| = 24/3 = 8$. It contains $V_4$, which is abelian, so $V_4\, C_{S_4}(x) = C_{S_4}(x)$ has order $8$ and index $3$. By [[grp.actions.class-splitting-in-normal-subgroup]] the class breaks into $[S_4 : V_4\,C_{S_4}(x)] = 3$ classes of $V_4$, each of size $3/3 = 1$: the three one-element classes of the abelian group $V_4$. Here the number of pieces, $3$, is a proper divisor of the index $6$.

(b) The class of $y$ is the eight $3$-cycles, so $|C_{S_4}(y)| = 3$, and the centraliser is $\langle y \rangle \subseteq A_4$. So $A_4\,C_{S_4}(y) = A_4$, of index $2$, and the class breaks into $2$ classes of $A_4$, of $4$ elements each, as in the pair.

**Techniques.** None from the registry. The general splitting theorem is applied with centralisers found from class sizes.

**Where else.** The witness [[grp.actions.false-splitting-is-all-or-nothing]] is the same computation in $D_6$. The structure of $C_{S_4}(x)$, a copy of $D_4$, is used in [[grp.zoo.s4]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** The classes of $S_5$ that consist of even permutations are those of $e$ ($1$ element), of $(1\,2)(3\,4)$ ($15$), of $(1\,2\,3)$ ($20$) and of $(1\,2\,3\,4\,5)$ ($24$).

(a) Find the sizes of the conjugacy classes of $A_5$.
(b) Are $\sigma = (1\,2\,3\,4\,5)$ and $\sigma^2$ conjugate in $A_5$?

<details>
<summary>Solution</summary>

**Answer.** (a) $1, 15, 20, 12, 12$, so $60 = 1 + 12 + 12 + 15 + 20$. (b) No.

(a) $A_5$ is normal of index $2$ in $S_5$, so [[grp.actions.class-in-normal-subgroup-of-prime-index]] applies to each class with $p = 2$. The odd permutation $(1\,2)$ commutes with $(1\,2)(3\,4)$, and the odd permutation $(4\,5)$ commutes with $(1\,2\,3)$ (disjoint cycles commute), so those two classes stay whole, of sizes $15$ and $20$. The centraliser of $\sigma$ in $S_5$ has $120/24 = 5$ elements and contains the $5$ powers of $\sigma$, so it is $\langle \sigma \rangle$, which consists of even permutations. So nothing outside $A_5$ commutes with $\sigma$, and its class splits into two classes of $A_5$ with $24/2 = 12$ elements each.

(b) By the relabelling rule ([[grp.permutations.conjugacy-is-cycle-type]]), $\tau = (2\,3\,5\,4)$ conjugates $\sigma$ to $(1\,3\,5\,2\,4) = \sigma^2$: it sends $1, 2, 3, 4, 5$ to $1, 3, 5, 2, 4$. The elements of $S_5$ conjugating $\sigma$ to $\sigma^2$ form the coset $\tau\, C_{S_5}(\sigma) = \tau \langle \sigma \rangle$, because $g\sigma g^{-1} = \tau\sigma\tau^{-1}$ exactly when $\tau^{-1} g$ commutes with $\sigma$. Since $\tau$ is a $4$-cycle, it is odd, and $\sigma$ is even, every element of $\tau\langle\sigma\rangle$ is odd. So no element of $A_5$ conjugates $\sigma$ to $\sigma^2$.

**Techniques.** [[tech.fibres-are-cosets]]: in (b), the set of elements carrying $\sigma$ to $\sigma^2$ under conjugation is a coset of the centraliser, so one conjugating element decides the parity of all of them.

**Where else.** The general rule for $A_n$ is [[grp.permutations.class-splitting-in-an]]; the class equation of $A_5$ by centralisers is [[x.grp.actions.class-equation.12]], and it leads to [[grp.permutations.a5-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** Let $G$ be a finite group. True or false?

(a) A union of conjugacy classes of $G$ that contains $e$, and whose number of elements divides $|G|$, is a subgroup of $G$.
(b) A union of conjugacy classes of $G$ that is a subgroup is a normal subgroup.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True.

(a) Try the smallest groups. In a group of order $1$, $2$ or $3$ the only sizes dividing the order are $1$ and the order itself, giving $\lbrace e \rbrace$ and $G$. In $C_4 = \lbrace 0, 1, 2, 3 \rbrace$ under addition every subset is a union of classes, since the group is abelian, and $\lbrace 0, 1 \rbrace$ has $2$ elements, $2$ divides $4$, and $1 + 1 = 2 \notin \lbrace 0, 1 \rbrace$. So $C_4$ is a witness, of the smallest possible order. A non-abelian witness: in $D_6$ the three reflections $s, r^2 s, r^4 s$ form a class ([[x.grp.actions.class-equation.07]]), and together with $e$ they make $4$ elements, with $4$ dividing $12$; but $s \cdot r^2 s = s r^2 s^{-1} = r^{-2}$ is not among them.

(b) If $N$ is a subgroup and a union of classes, then for $n \in N$ and $g \in G$ the element $gng^{-1}$ lies in the class of $n$, which lies in $N$. So $N$ is normal. This is one direction of [[grp.actions.normal-subgroup-is-union-of-classes]].

**Techniques.** [[tech.search-the-small-groups-first]]: (a) is settled by testing the groups of orders $1$ to $4$ in turn.

**Where else.** The useful direction, that the order of a normal subgroup is a sum of class sizes including $1$, is [[tech.build-normal-subgroups-from-classes]], used in [[x.grp.actions.class-equation.06]] and in Proof A of [[grp.actions.few-classes]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.06 form=true-false marking=rule level=2 check=attacked -->
**Exercise 6.** True or false?

(a) Let $G$ be finite, $H \trianglelefteq G$ of index $2$, and $x \in H$ with $|C_G(x)|$ odd. Then the class of $x$ in $G$ is the union of two classes of $H$.
(b) In a finite group of even order, every element is conjugate to its inverse.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False.

(a) If the class did not split, we would be in case (a) of [[grp.actions.class-in-normal-subgroup-of-prime-index]], where $|C_G(x)| = 2\,|C_H(x)|$ is even. Since $|C_G(x)|$ is odd, we are in case (b), and the class is the union of two classes of $H$.

(b) In $C_4 = \lbrace 0, 1, 2, 3 \rbrace$ under addition, $1$ and its inverse $3$ are different, and every class of an abelian group has one element. So $1$ is not conjugate to its inverse. What is true for even order is weaker: some class other than $\lbrace e \rbrace$ is closed under inverses ([[grp.actions.self-inverse-classes]]); in $C_4$ it is $\lbrace 2 \rbrace$.

**Techniques.** None from the registry. Part (a) is the prime-index theorem read in the contrapositive; part (b) is settled by a witness.

**Where else.** The odd-order case of (b) is the opposite extreme, [[grp.actions.self-inverse-classes]]; groups in which every element is conjugate to its inverse include all $S_n$ ([[grp.permutations.conjugacy-is-cycle-type]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** Let $H \trianglelefteq G$ with $[G:H] = p$ prime, let $x \in H$, and suppose some $c \in G \setminus H$ commutes with $x$. The lines below, in the right order, prove that $\mathrm{cl}_G(x) = \mathrm{cl}_H(x)$. Two lines do not belong. Give the order, and name the two lines that do not belong.

- **A.** So $K$ is a subgroup with $H \le K \le G$, and $[G:H] = [G:K]\,[K:H]$.
- **B.** Since $p$ is prime, $K = H$ or $K = G$; and $K \ne H$, because $c \in K$ and $c \notin H$.
- **C.** Put $C = C_G(x)$ and $K = HC$. Because $H$ is normal in $G$, $HC$ is a subgroup of $G$.
- **D.** Hence $gxg^{-1} = h(dxd^{-1})h^{-1} = hxh^{-1}$, which lies in $\mathrm{cl}_H(x)$.
- **E.** So $G = HC$. Let $g \in G$, and write $g = hd$ with $h \in H$ and $d \in C$.
- **F.** This shows $\mathrm{cl}_G(x) \subseteq \mathrm{cl}_H(x)$; the reverse inclusion holds because $H \subseteq G$.
- **G.** Since $c$ commutes with $x$, so does every element of the coset $cH$.
- **H.** Since $p$ is prime, $C$ is cyclic of order $p$.

<details>
<summary>Solution</summary>

**Answer.** C, A, B, E, D, F. Lines G and H do not belong.

C defines $K$ and says why it is a subgroup; A records where it sits and the multiplicativity of the index ([[grp.cosets.index-multiplicative]]); B uses that $p$ is prime and that $c$ lies in $K$ but not in $H$; E draws the conclusion $G = HC$ and writes a general element accordingly; D computes the conjugate, using that $d$ commutes with $x$; F concludes.

Line G is false in general: $ch$ commutes with $x$ only when $h$ does. In $S_4$ with $H = A_4$ and $x = (1\,2)(3\,4)$, the element $c = (1\,2)$ commutes with $x$ but $c \cdot (1\,2\,3) = (2\,3)$ does not. Line H is false and unused: $C_G(x)$ has nothing to do with $p$; in the same example $C_{S_4}(x)$ has order $8$.

**Techniques.** None from the registry. The exercise orders Proof A of the prime-index theorem.

**Where else.** The same factorisation $G = H\,G_x$ is the criterion of [[grp.actions.transitive-subgroup-factorisation]], and for Sylow subgroups it is the Frattini argument ([[grp.sylow.frattini-argument]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.08 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 8.** Supply the missing step (2) in this proof.

> Let $N \trianglelefteq G$, let $x \in N$, let $g \in G$ and let $y = gxg^{-1}$.
> (1) The map $\varphi(z) = gzg^{-1}$ is a bijection from $G$ to $G$, with inverse $z \mapsto g^{-1} z g$.
> (2) ...
> (3) Hence $\varphi$ restricts to a bijection from $\mathrm{cl}_N(x)$ onto $\mathrm{cl}_N(y)$, and the two classes have the same size.
> (4) Every class of $N$ contained in $\mathrm{cl}_G(x)$ is $\mathrm{cl}_N(y)$ for some such $y$, so all of them have the size of $\mathrm{cl}_N(x)$.

<details>
<summary>Solution</summary>

**Answer.** (2) $\varphi$ maps $\mathrm{cl}_N(x)$ onto $\mathrm{cl}_N(y)$. For $n \in N$, $\varphi(nxn^{-1}) = (gng^{-1})\, y\, (gng^{-1})^{-1}$, and as $n$ runs over $N$, $gng^{-1}$ runs over $gNg^{-1}$, which is all of $N$ because $N$ is normal.

The step must say both that $\varphi$ carries each element of $\mathrm{cl}_N(x)$ into $\mathrm{cl}_N(y)$ and that every element of $\mathrm{cl}_N(y)$ is reached; the second half is where normality is used. Without normality $gNg^{-1}$ is a different subgroup, and $\varphi$ carries $\mathrm{cl}_N(x)$ onto the class of $y$ in $gNg^{-1}$, which need not be a class of $N$. Step (3) then follows because the restriction of an injective map is injective.

**Techniques.** None from the registry. The step is a computation with the conjugation map.

**Where else.** This is item 2 of [[grp.actions.class-splitting-in-normal-subgroup]], and the same computation proves part 1 of [[grp.actions.normal-subgroup-orbits-equal-size]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The following argument claims to show that there are finitely many finite groups with exactly $k$ conjugacy classes. Exactly one step is wrong. Which, and why? Give a group showing that the conclusion of step (4) is false.

> Let $G$ be finite with exactly $k$ classes, with representatives $x_1 = e, x_2, \dots, x_k$, and let $c_i = |C_G(x_i)|$.
> (1) The class sizes $|G|/c_i$ add up to $|G|$, so $1 = 1/c_1 + \cdots + 1/c_k$.
> (2) Let $c$ be the least of the $c_i$. Then $1/c$ is the largest of the $k$ terms, so $1 \le k/c$, that is $c \le k$.
> (3) Since $c$ is the least of the $c_i$ and $c \le k$, every $c_i$ is at most $k$.
> (4) In particular $|G| = c_1 \le k$.
> (5) There are only finitely many groups of each order, so there are only finitely many groups with $k$ classes.

<details>
<summary>Solution</summary>

**Answer.** Step (3) is wrong. From $c \le c_i$ and $c \le k$ nothing follows about how large $c_i$ can be: the inequality gives a lower bound on $c_i$, not an upper one. Witness: $S_3$ has $k = 3$ classes with centraliser orders $2, 3, 6$; the least is $2 \le 3$, but $c_1 = |S_3| = 6 > 3$, so the conclusion of step (4) fails.

Steps (1), (2) and (5) are correct. The repair is [[grp.actions.unit-fraction-equation-finite]]: fixing the least term and solving for the rest with one term fewer bounds the other denominators one at a time, though not by $k$.

**Techniques.** None from the registry. The flaw is located by testing the conclusion of step (4) on one group.

**Where else.** Bounding the least denominator first is Proof A of [[grp.actions.unit-fraction-equation-finite]]; the same equation with three terms appears in [[x.grp.actions.orbit-stabiliser.16]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.10 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 10.** Find a finite group $G$, a normal subgroup $N$ of index $5$, and an element $x \in N$ whose class in $G$ is the union of five classes of $N$.

<details>
<summary>Solution</summary>

**Answer.** Let $G$ be the set of maps $t \mapsto at + b$ of the field $\mathbb{F}_{11}$ with $a \in \lbrace 1, 3, 9, 5, 4 \rbrace$ and $b \in \mathbb{F}_{11}$, let $N$ be the translations $t \mapsto t + b$, and let $x$ be $t \mapsto t + 1$.

The set $A = \lbrace 1, 3, 9, 5, 4 \rbrace$ is the set of powers of $3$ modulo $11$ ($3^2 = 9$, $3^3 = 27 \equiv 5$, $3^4 \equiv 15 \equiv 4$, $3^5 \equiv 12 \equiv 1$), a subgroup of order $5$ of the multiplicative group of $\mathbb{F}_{11}$. Write $(a, b)$ for $t \mapsto at + b$. Composition gives $(a, b)(c, d) = (ac, ad + b)$, and $(a,b)^{-1} = (a^{-1}, -a^{-1}b)$, so $G$ is a group of order $55$; it is the semidirect product of $C_{11}$ by $C_5$ acting through multiplication by $A$ ([[grp.products.semidirect-product]]). The map $(a, b) \mapsto a$ is a homomorphism onto $A$ with kernel $N$, so $N$ is normal of index $5$.

Conjugating: $(a,b)(1,1)(a,b)^{-1} = (a, a + b)(a^{-1}, -a^{-1}b) = (1, a)$. So the class of $x$ in $G$ is $\lbrace t \mapsto t + a : a \in A \rbrace$, with $5$ elements. $N$ is abelian, so these are five classes of $N$. In the terms of [[grp.actions.class-in-normal-subgroup-of-prime-index]]: $(a, b)$ commutes with $x$ only when $a = 1$, so $C_G(x) = N$, nothing outside $N$ commutes with $x$, and case (b) gives $p = 5$ pieces.

**Techniques.** [[tech.build-a-semidirect-product]]: a group with a normal subgroup of index $5$ on which the quotient acts without fixing $x$ is built from $C_{11}$ and an automorphism of order $5$.

**Where else.** The same construction over $\mathbb{F}_5$ gives the group of order $20$ in [[grp.actions.eg-affine-maps-of-the-line]] and [[grp.zoo.f20]]; over $\mathbb{F}_7$ with an automorphism of order $3$ it gives [[grp.zoo.c7-c3]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** (a) Prove that a group of odd order has an odd number of conjugacy classes.
(b) Does a group with an odd number of conjugacy classes have odd order?

<details>
<summary>Solution</summary>

(a) Let $|G|$ be odd. The rule $K \mapsto K^{-1}$ sends classes to classes ([[grp.actions.inverse-of-class-is-class]]), and $(K^{-1})^{-1} = K$, so it is a bijection of the set of classes that is its own inverse. By [[grp.actions.self-inverse-classes]] its only fixed point is $\lbrace e \rbrace$. So the classes other than $\lbrace e \rbrace$ fall into pairs $\lbrace K, K^{-1} \rbrace$ with $K \ne K^{-1}$, their number is even, and $k(G)$ is odd.

(b) No. $S_3$ has order $6$ and three classes.

**Techniques.** [[tech.pair-off-with-an-involution]]: the classes are paired by inversion, and only $\lbrace e \rbrace$ is paired with itself.

**Where else.** The same pairing of elements finds an element of order $2$ in a group of even order ([[grp.actions.eg-p-equals-two-by-inverses]]); it is Proof A of [[grp.actions.self-inverse-classes]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group and $N \trianglelefteq G$. Prove that $k(G) \ge k(G/N)$, and that $k(G) \ge k(G/N) + 1$ when $N \ne \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

Write $\bar g = gN$. Conjugation passes to the quotient: $\bar g\, \bar x\, \bar g^{-1} = \overline{g x g^{-1}}$. So the image of the class $\mathrm{cl}_G(x)$ under $g \mapsto \bar g$ is the class of $\bar x$ in $G/N$, and every class of $G/N$, say that of $\bar x$, is the image of a class of $G$, that of $x$. Choose for each class of $G/N$ one class of $G$ mapping onto it. Different classes of $G/N$ get different classes of $G$, so $k(G) \ge k(G/N)$.

Now let $N \ne \lbrace e \rbrace$. The class $\lbrace \bar e \rbrace$ of $G/N$ is the image of every class of $G$ contained in $N$, and at least two classes of $G$ lie in $N$: $\lbrace e \rbrace$ and the class of some $n \in N$ with $n \ne e$ (it lies in $N$ because $N$ is normal). In the choice above only one of them was used. So $k(G) \ge k(G/N) + 1$. $\blacksquare$

**Techniques.** None from the registry. The classes of $G$ are mapped onto those of $G/N$ and counted.

**Where else.** This inequality finishes two cases of Exercise 16. A quotient can have as many classes as its order, while the group has few: $S_3 / A_3 \cong C_2$ has $2$ classes and $S_3$ only $3$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be finite and $H \le G$ of index $2$ such that $C_G(h) \subseteq H$ for every $h \in H$ other than $e$.

(a) Prove that every element $a \notin H$ has order $2$ and satisfies $a h a^{-1} = h^{-1}$ for every $h \in H$.
(b) Prove that $H$ is abelian of odd order.
(c) Conversely, let $A$ be an abelian group of odd order and $G = A \rtimes \langle t \rangle$, where $t$ has order $2$ and acts on $A$ by inversion. Prove that $G \setminus A$ is a single conjugacy class.

<details>
<summary>Solution</summary>

(a) The hypothesis is condition (i) of [[grp.actions.complement-of-index-two-is-one-class]], so (ii) holds by Part 2, and by Part 3 every $a \notin H$ has $C_G(a) = \lbrace e, a \rbrace$ and order $2$. Let $h \in H$. Then $ah \notin H$ (otherwise $a = (ah)h^{-1} \in H$), so $ah$ has order $2$ as well: $ahah = e$. Since $a^{-1} = a$, this reads $a h a^{-1} = h^{-1}$.

(b) Fix $a \notin H$. Conjugation by $a$ is an automorphism of $H$ ($H$ is normal, by index $2$), and by (a) it is the map $h \mapsto h^{-1}$. So inversion respects products on $H$: $(hk)^{-1} = h^{-1} k^{-1}$, that is $k^{-1} h^{-1} = h^{-1} k^{-1}$, for all $h, k \in H$. Since inversion is a bijection, every two elements of $H$ commute: $H$ is abelian. If $|H|$ were even, Cauchy's theorem ([[grp.actions.cauchy]]) would give $h \in H$ of order $2$; then $a h a^{-1} = h^{-1} = h$, so $a \in C_G(h) \subseteq H$, which is false. So $|H|$ is odd.

(c) Inversion is an automorphism of $A$ because $A$ is abelian, and applying it twice gives the identity, so sending $t$ to inversion defines a homomorphism from $\langle t \rangle$ to $\mathrm{Aut}(A)$, and the semidirect product exists ([[grp.products.semidirect-product]]); $A$ has index $2$. If $A = \lbrace e \rbrace$, then $G \setminus A = \lbrace t \rbrace$ is one class, since $t$ is central; so let $A \ne \lbrace e \rbrace$. Its elements are $b$ and $bt$ with $b \in A$, and $t b t^{-1} = b^{-1}$. Let $h \in A$, $h \ne e$. Elements of $A$ commute with $h$. For $b \in A$, $(bt) h (bt)^{-1} = b (t h t^{-1}) b^{-1} = b h^{-1} b^{-1} = h^{-1}$. If $h^{-1} = h$ then $h^2 = e$, so the order of $h$ divides $2$ and the odd number $|A|$, hence $h = e$, which is excluded. So no element outside $A$ commutes with $h$: $C_G(h) = A$. By Part 2 of [[grp.actions.complement-of-index-two-is-one-class]], $G \setminus A$ is one class. $\blacksquare$

*The two directions together.* Under the hypothesis of (a) and (b), fix $a \notin H$. Since $H$ has index $2$ and $a \notin H$, $G = H \cup Ha$ with the two cosets disjoint, so every element of $G$ is $h a^{\epsilon}$ for exactly one $h \in H$ and one $\epsilon \in \lbrace 0, 1 \rbrace$. By (a), $a^2 = e$ and $a h' a^{-1} = h'^{-1}$, so $a^{\epsilon} h' = h'^{(-1)^{\epsilon}} a^{\epsilon}$ and

$$(h a^{\epsilon})(h' a^{\delta}) = h\, h'^{(-1)^{\epsilon}}\, a^{\epsilon + \delta} ,$$

with $a^{\epsilon + \delta}$ read using $a^2 = e$. In $H \rtimes \langle t \rangle$, with $t$ acting by inversion, the product of $(h, t^{\epsilon})$ and $(h', t^{\delta})$ is $(h\, h'^{(-1)^{\epsilon}},\ t^{\epsilon + \delta})$ by the same rule. So $(h, t^{\epsilon}) \mapsto h a^{\epsilon}$ is a bijective homomorphism $H \rtimes \langle t \rangle \to G$, and $G$ is the group of (c) with $A = H$, which (b) shows is abelian of odd order. So the groups of the theorem are exactly these "generalised dihedral" groups of an abelian group of odd order; $D_n$ with $n$ odd is the case $A = C_n$.

**Techniques.** [[tech.build-a-semidirect-product]] for the converse (c).

**Where else.** An inversion map that respects products forces commutativity, as in [[grp.foundations.exponent-two-abelian]], where inversion is the identity. For $A$ cyclic the groups of (c) are the dihedral groups $D_n$ with $n$ odd ([[grp.zoo.dn]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.14 form=example-hunt marking=rule level=3 check=attacked -->
**Exercise 14.** Find a finite group $G$ of the smallest possible order with a subgroup $H$ of index $2$ such that $G \setminus H$ is a single conjugacy class and $H$ is not cyclic. Say why no smaller group will do.

<details>
<summary>Solution</summary>

**Answer.** Order $18$: $H = C_3 \times C_3$ and $G = H \rtimes \langle t \rangle$ with $t$ of order $2$ acting by inversion.

*No smaller group.* By [[grp.actions.complement-of-index-two-is-one-class]], Part 2, the hypothesis is condition (i) on centralisers, and by Exercise 13 (b) $H$ is then abelian of odd order. An abelian group of odd order less than $9$ has order $1$, $3$, $5$ or $7$, and a group of order $1$ or of prime order is cyclic. So a non-cyclic $H$ has $|H| \ge 9$ and $|G| \ge 18$.

*The example.* $C_3 \times C_3$ is abelian of odd order $9$ and not cyclic, since every element $v$ satisfies $3v = 0$ (writing it additively) so no element has order $9$. By Exercise 13 (c), $G \setminus H$ is one class, of $9$ elements. The whole class equation is $18 = 1 + 2 + 2 + 2 + 2 + 9$: the eight elements of $H$ other than $0$ pair into the classes $\lbrace v, -v \rbrace$.

**Techniques.** [[tech.build-a-semidirect-product]].

**Where else.** The smallest instance with $H$ cyclic and non-trivial is $S_3 = D_3$ (with $H = \lbrace e \rbrace$, $G = C_2$ already qualifies); the family is studied in [[grp.zoo.dn]] for $H$ cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $G$ be a finite group and $H$ a subgroup of index $2$. Prove that

$$\tfrac{1}{2}\, k(H) \le k(G) \le 2\, k(H) .$$

<details>
<summary>Solution</summary>

$H$ is normal, being of index $2$, so every class of $G$ lies inside $H$ or inside $G \setminus H$.

*Left inequality.* Every class of $H$ lies in a class of $G$ contained in $H$, and by [[grp.actions.class-in-normal-subgroup-of-prime-index]] each class of $G$ contained in $H$ is the union of one or two classes of $H$. So $k(H) \le 2 \times (\text{number of classes of } G \text{ in } H) \le 2\,k(G)$.

*Right inequality.* The classes of $G$ inside $H$ number at most $k(H)$, since each contains at least one class of $H$. It remains to show that at most $k(H)$ classes of $G$ lie in $G \setminus H = aH$. Let $H$ act on $aH$ by conjugation (it maps $aH$ to itself, by Part 1 of [[grp.actions.complement-of-index-two-is-one-class]]). Each class of $G$ in $aH$ is a union of orbits of $H$, so the number of such classes is at most the number $m$ of orbits. By orbit counting ([[grp.actions.orbit-counting]]),

$$m = \frac{1}{|H|} \sum_{h \in H} \bigl|\lbrace y \in aH : hy = yh \rbrace\bigr| = \frac{1}{|H|} \sum_{h \in H} |C_G(h) \cap aH| .$$

Now $C_G(h) \cap aH$ is empty or a coset of $C_H(h) = C_G(h) \cap H$ in $C_G(h)$: if $c$ lies in it, then $aH = cH$ and $C_G(h) \cap cH = c\,(C_G(h) \cap H)$. So each term is at most $|C_H(h)|$, and

$$m \le \frac{1}{|H|} \sum_{h \in H} |C_H(h)| = k(H) ,$$

the last equality being [[grp.actions.commuting-pairs]] for the group $H$. So $k(G) \le k(H) + k(H) = 2\,k(H)$. $\blacksquare$

The right bound is reached by $H = \lbrace e \rbrace$ in $C_2$. The left one is never reached: $\lbrace e \rbrace$ is a class of $G$ in $H$ that does not split, and at least one class of $G$ lies outside $H$. Still $k(H) > k(G)$ can happen: $C_5$ in $D_5$ has $5$ classes against $4$ ([[grp.actions.false-subgroup-has-no-more-classes]]).

**Techniques.** [[tech.count-orbits-by-averaging]] for the classes outside $H$; [[tech.restrict-the-action-to-a-subgroup]], since each class of $G$ in $aH$ breaks into orbits of $H$.

**Where else.** Orbit counting is [[grp.actions.orbit-counting]], and counting classes as an average of centraliser orders is [[grp.actions.commuting-pairs]]; restricting an action to a subgroup and counting its orbits is also how [[grp.actions.orbits-on-cosets-are-double-cosets]] is read.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.16 form=explore marking=judged level=4 check=attacked -->
**Exercise 16.** Which finite groups have exactly four conjugacy classes?

(a) List the solutions of $1 = 1/m_1 + 1/m_2 + 1/m_3 + 1/m_4$ in positive integers with $m_1 \le m_2 \le m_3 \le m_4$, and keep those in which every $m_i$ divides $m_4$.
(b) Find groups with four classes, and state a conjecture.
(c) Prove it.

<details>
<summary>Solution</summary>

**Answer.** Exactly $C_4$, $V_4$, $D_5$ and $A_4$.

(a) The fourteen solutions are listed in [[grp.actions.eg-unit-fraction-solutions]]. Twelve survive the divisibility test; $(2, 3, 10, 15)$ and $(3, 4, 4, 6)$ fail it.

(b) The abelian groups of order $4$ have four one-element classes, centraliser orders $(4,4,4,4)$. $D_5$ has the classes $\lbrace e \rbrace$, $\lbrace r, r^4 \rbrace$, $\lbrace r^2, r^3 \rbrace$ and the five reflections, so $(2, 5, 5, 10)$. $A_4$ has class equation $12 = 1 + 3 + 4 + 4$, so $(3, 3, 4, 12)$: Case 1 of [[grp.actions.pair-a4-in-s4-and-v4-in-a4]] finds its classes $\lbrace e \rbrace$, the three double transpositions, and two classes of four $3$-cycles. Conjecture: these four are all.

(c) Let $G$ have four classes and $n = |G|$. Its centraliser orders, sorted, form a surviving solution with $m_4 = n$, as in Proof A of [[grp.actions.few-classes]]. Let $z$ be the number of entries equal to $n$; these are the central classes, so $z = |Z(G)|$. Two tests use the centre.

- *T1.* If $G$ is not abelian, $n/z = [G:Z(G)]$ is not prime, since a group of prime order is cyclic ([[grp.cosets.quotient-by-centre-cyclic]]).
- *T2.* If $x$ is not central, $Z(G)$ is a subgroup of $C_G(x)$ and $x \in C_G(x) \setminus Z(G)$, so $z$ divides $|C_G(x)|$ and $|C_G(x)| \ge 2z$.

$(2,3,12,12)$: $z = 2$ does not divide $3$. $(2,4,8,8)$: $z = 2$ and $2 < 2z$. $(2,6,6,6)$: $n/z = 2$. $(3,3,6,6)$: $n/z = 3$. All four fail. $(4,4,4,4)$: $G$ is abelian of order $4$; if it has an element of order $4$ it is $C_4$, and otherwise every element other than $e$ has order $2$, the product $ab$ of two of them is the third, and $G \cong V_4$.

The other seven candidates have $z = 1$. Two more facts: an element $x$ lies in $C_G(x)$, so its order divides $|C_G(x)|$; and an element $t$ with $|C_G(t)| = 2$ has $C_G(t) = \lbrace e, t \rbrace$, so $t$ has order $2$ and commutes with no other element except $e$. Below, a class is named by the centraliser order of its elements.

- $(2,3,8,24)$, class sizes $12, 8, 3$. Let $x$ be in the class with centraliser order $8$. The elements of $C_G(x)$ have orders dividing $8$, so none is in the class with centraliser order $3$ (whose elements have order $3$), and none is in the class with centraliser order $2$ (whose elements commute with nothing but $e$ and themselves). So $C_G(x) \subseteq \lbrace e \rbrace \cup \mathrm{cl}(x)$, which has $4 < 8$ elements. Impossible.
- $(2,3,9,18)$, class sizes $9, 6, 2$. Let $x$ have centraliser order $9$. $C_G(x)$ has order $3^2$, so it is abelian ([[x.grp.actions.class-equation.08]]), and its elements have orders dividing $9$, so none has centraliser order $2$. Hence $C_G(x)$ is the union of $\lbrace e \rbrace$ and the classes with centraliser orders $9$ and $3$ ($1 + 2 + 6 = 9$ elements). Take $y$ with centraliser order $3$; then $y \in C_G(x)$, which is abelian, so $C_G(y) \supseteq C_G(x)$ has at least $9$ elements. Impossible.
- $(2,4,6,12)$, class sizes $6, 3, 2$. By Cauchy's theorem ([[grp.actions.cauchy]]) there is $y$ of order $3$; $3$ divides $|C_G(y)|$, which is not $12$ because the centre is trivial, so $y$ has centraliser order $6$. Again by Cauchy, $C_G(y)$ contains some $u$ of order $2$. Then $u$ commutes with $y \notin \lbrace e, u \rbrace$, so its centraliser order is not $2$; it is not $6$, because that class consists of conjugates of $y$, of order $3$; it is not $12$; so it is $4$. But $y \in C_G(u)$ has order $3$, which does not divide $4$. Impossible.
- $(2,4,5,20)$ and $(2,3,7,42)$. Let $p = 5$ or $7$ respectively and let $x$ have centraliser order $p$. The elements of $C_G(x)$ other than $e$ have order $p$, so they lie in classes whose centraliser order is divisible by $p$, which is only the class of $x$. Comparing sizes ($1 + 4 = 5$, $1 + 6 = 7$), $P = C_G(x) = \lbrace e \rbrace \cup \mathrm{cl}(x)$: a subgroup of order $p$ that is a union of classes, hence normal ([[grp.actions.normal-subgroup-is-union-of-classes]]). $P$ is abelian and contains $x$, so $P \subseteq C_G(P) \subseteq C_G(x) = P$. Conjugation gives a homomorphism $G \to \mathrm{Aut}(P)$ with kernel $C_G(P) = P$ ([[grp.homs.n-over-c]]), so $G/P$ is isomorphic to a subgroup of $\mathrm{Aut}(P)$, which is isomorphic to the multiplicative group of $\mathbb{Z}/p$ ([[grp.homs.aut-of-cyclic]]) and so abelian. Hence $G/P$ is abelian of order $4$ or $6$, with that many classes, and by Exercise 12, $k(G) \ge 5$ or $k(G) \ge 7$. Impossible.
- $(2,5,5,10)$, class sizes $5, 2, 2$. Let $x$ have centraliser order $5$; $x$ has order $5$, so $P = \langle x \rangle = C_G(x)$ has index $2$ and is normal. Let $t$ have centraliser order $2$; $t$ has order $2$, and $t \notin P$. Then $t x t^{-1} = x^j$ for some $j$, and $x = t^2 x t^{-2} = x^{j^2}$, so $j^2 \equiv 1 \pmod 5$ and $j \equiv \pm 1$. If $j \equiv 1$, then $t \in C_G(x) = P$, which is false. So $t x t^{-1} = x^{-1}$. The elements of $G$ are $x^i$ and $x^i t$ for $0 \le i < 5$, and they multiply by the rules $x^5 = e$, $t^2 = e$, $t x t^{-1} = x^{-1}$, which are the rules of $D_5$; so $x^i t^\epsilon \mapsto r^i s^\epsilon$ is an isomorphism $G \cong D_5$.
- $(3,3,4,12)$, class sizes $4, 4, 3$. The elements of the two classes of size $4$ have centraliser order $3$, so they have order $3$: there are $8$ elements of order $3$, lying in $4$ subgroups of order $3$ (each holds two of them, and two different ones meet only in $e$). Let $\Omega$ be the set of these four subgroups, and let $G$ act on $\Omega$ by conjugation, with kernel $M$. $M$ is normal, so it is a union of classes containing $e$ whose size divides $12$: the possible sizes are $1$, $1 + 3 = 4$ and $12$ (the sums $5$, $8$, $9$ do not divide $12$). If some $Q \in \Omega$ is normal in $G$, then the class of an element of order $3$ in $Q$ lies in $Q$ and has at most $2$ elements, not $4$. If $M = G$, every $Q$ is normal. If $|M| = 4$, take any $Q \in \Omega$. Since $M$ is normal, $MQ = QM$ is a subgroup ([[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]]); $M \cap Q$ is a subgroup of both, so its order divides $4$ and $3$ and it is $\lbrace e \rbrace$; so $|MQ| = |M||Q|/|M \cap Q| = 12$ ([[grp.cosets.product-formula]]), that is $MQ = G$. As $M$ is the kernel it normalises $Q$, and so does $Q$; hence $G = MQ$ normalises $Q$. Both are impossible, so $M = \lbrace e \rbrace$ and $G$ is isomorphic to a subgroup $L$ of $\mathrm{Sym}(\Omega) \cong S_4$ of order $12$ ([[grp.actions.permutation-representation]]). $L$ has index $2$, so it is normal and $S_4/L$ has order $2$; hence $\sigma^2 \in L$ for every $\sigma \in S_4$. Every $3$-cycle $c$ is a square, $c = (c^2)^2$, so $L$ contains the eight $3$-cycles and $e$. Then $L \cap A_4$ is a subgroup of $A_4$ ([[grp.permutations.alternating-group]]) with at least $9$ elements, so it is $A_4$, and $L = A_4$.

So the groups with exactly four classes are $C_4$, $V_4$, $D_5$ and $A_4$.

*What else a reader might find.* For five classes the same first steps apply: the $147$ solutions of the equation with five terms, the divisibility test and the tests T1 and T2 on the centre. Identifying the survivors takes more work than above, and is not done here; the candidates include $(3, 4, 4, 8, 24)$ and $(3, 4, 5, 5, 60)$, which are the centraliser orders of $S_4$ and of $A_5$, and recognising those two groups from their class sizes needs arguments well beyond the ones used for four classes. The five candidates with trivial centre that were ruled out above show that the arithmetic alone is far from deciding: each passes the divisibility test and both tests on the centre, and each needed an argument about elements.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]] (test T1); [[tech.build-normal-subgroups-from-classes]] (the kernel $M$ in the case of order $12$, found among the unions of classes; the subgroups $P$ are shown normal by the converse fact, as in Exercise 5 (b), which is not the move); [[tech.act-on-normal-subgroup-by-automorphisms]] (the candidates of orders $20$ and $42$); [[tech.identify-by-a-faithful-action-and-order]] (order $12$).

**Where else.** The cases of two and three classes are [[grp.actions.few-classes]] and [[x.grp.actions.orbit-stabiliser.16]]. The groups of small order are classified in [[grp.classification.order-up-to-15]], which this solution did not need.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Prove that a finite group with exactly $k$ conjugacy classes has order at most $k^{2^{k-1}}$.

<details>
<summary>Solution</summary>

*Claim.* Let $a, b$ be positive integers and $q = a/b$. If $q = 1/m_1 + \cdots + 1/m_k$ with positive integers $m_i$, then every $m_i \le (kb)^{2^{k-1}}$.

The claim is proved by induction on $k$, for all $a$ and $b$ at once.

*$k = 1$.* $m_1 = 1/q = b/a \le b$.

*From $k - 1$ to $k$, for $k \ge 2$.* Let $m$ be the least of the $m_i$. As in Proof A of [[grp.actions.unit-fraction-equation-finite]], $m \le k/q = kb/a \le kb$, and $kb \le (kb)^{2^{k-1}}$ because $kb \ge 1$. The other $k - 1$ entries satisfy

$$q - \frac{1}{m} = \frac{am - b}{bm} ,$$

a positive rational number, so $am - b \ge 1$, and it is written with denominator $b' = bm \le kb^2$. By the induction hypothesis for $k - 1$, with numerator $am - b$ and denominator $b'$, each of them is at most

$$\bigl((k-1)\, b'\bigr)^{2^{k-2}} \le \bigl(k \cdot kb^2\bigr)^{2^{k-2}} = (kb)^{2 \cdot 2^{k-2}} = (kb)^{2^{k-1}} .$$

This proves the claim.

*The groups.* If $G$ has exactly $k$ classes, the centraliser orders of representatives form a solution of $1 = 1/m_1 + \cdots + 1/m_k$ that contains $|G|$, as in the proof of [[grp.actions.finitely-many-groups-with-k-classes]]. Apply the claim with $a = b = 1$: $|G| \le k^{2^{k-1}}$. $\blacksquare$

For $k = 1, 2, 3$ the bound is $1^1 = 1$, $2^2 = 4$ and $3^4 = 81$, against the true largest orders $1$, $2$, $6$ ([[grp.actions.few-classes]]); for $k = 4$ it is $4^8 = 65536$, against $12$ (Exercise 16). The bound is far from sharp.

**Techniques.** [[tech.strengthen-the-statement-to-induct]]: the claim is made for every positive rational with a named denominator, because removing a term changes both; [[tech.choose-an-extremal-object]]: the least denominator is bounded first.

**Where else.** Proof A of [[grp.actions.unit-fraction-equation-finite]] is the same induction without the bookkeeping. The equation $1 = \sum 1/m_i$ with a bound on its terms also classifies the finite rotation groups ([[grp.linear.finite-subgroups-of-so3]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.18 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 18.** For each of the following sums, find a group whose class equation it is, or show that there is none. The order of the group would be the total.

(a) $1 + 1 + 2 + 2 + 2$; (b) $1 + 2 + 2 + 5$; (c) $1 + 1 + 2$; (d) $1 + 1 + 1 + 3$; (e) $1 + 1 + 1 + 1 + 2 + 2$; (f) $1 + 3 + 6 + 6 + 8$.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_4$ (or $Q_8$). (b) $D_5$. (c) None. (d) None. (e) None. (f) $S_4$.

In a class equation the number of terms equal to $1$ is $|Z(G)|$, the number of one-element classes. If $G$ is not abelian, $G/Z(G)$ is not cyclic ([[grp.cosets.quotient-by-centre-cyclic]]), so $[G:Z(G)]$ is not prime, since a group of prime order is cyclic. A sum with a term greater than $1$ can only belong to a non-abelian group.

(c) Total $4$, centre of order $2$, index $2$, which is prime. None. (d) Total $6$, centre of order $3$, index $2$. None. (e) Total $8$, centre of order $4$, index $2$. None.

(a) $D_4$ has the classes $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$ ([[x.grp.actions.class-equation.07]]). (b) $D_5$ has $\lbrace e \rbrace$, $\lbrace r, r^4 \rbrace$, $\lbrace r^2, r^3 \rbrace$ and the five reflections. (f) In $S_4$ the classes are the cycle types ([[grp.permutations.conjugacy-is-cycle-type]]): $e$, three double transpositions, six transpositions, six $4$-cycles and eight $3$-cycles.

**Techniques.** [[tech.rule-out-cyclic-central-quotient]]: (c), (d) and (e) each give a centre of prime index.

**Where else.** The same test is T1 in Exercise 16 and the reason behind [[grp.actions.false-any-sum-of-divisors-is-a-class-equation]]; class equations of standard small groups are computed in [[grp.actions.eg-class-equation-of-a4]] and [[x.grp.actions.class-equation.06]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.19 form=prove marking=judged level=2 check=attacked -->
**Exercise 19.** Let $G$ and $H$ be finite groups. Prove that the conjugacy classes of $G \times H$ are the sets $K \times L$ with $K$ a class of $G$ and $L$ a class of $H$, and deduce that $k(G \times H) = k(G)\, k(H)$. Deduce also that the probability that two elements, chosen independently and uniformly, commute is the product of the same probabilities for $G$ and for $H$.

<details>
<summary>Solution</summary>

In $G \times H$ ([[grp.products.direct-product]]) products and inverses are taken in each coordinate, so

$$(g, h)\,(x, y)\,(g, h)^{-1} = (g x g^{-1},\ h y h^{-1}) .$$

As $(g, h)$ runs over $G \times H$, the two coordinates run over all pairs independently, so the class of $(x, y)$ is $\lbrace (g x g^{-1}, h y h^{-1}) : g \in G, h \in H \rbrace = \mathrm{cl}_G(x) \times \mathrm{cl}_H(y)$. Every pair of a class $K$ of $G$ and a class $L$ of $H$ arises this way, from any $x \in K$ and $y \in L$, and different pairs $(K, L)$ give disjoint sets $K \times L$. So the classes of $G \times H$ correspond to the pairs $(K, L)$, and there are $k(G)\,k(H)$ of them.

By [[grp.actions.commuting-pairs]] the probability is $k(G \times H)/|G \times H| = \bigl(k(G)/|G|\bigr) \bigl(k(H)/|H|\bigr)$. $\blacksquare$

For example $k(S_3 \times C_3) = 3 \cdot 3 = 9$, and $D_4 \times C_2$ has $5 \cdot 2 = 10$ classes, as found by another route in Exercise 2.

**Techniques.** None from the registry. Conjugation in a direct product is computed coordinate by coordinate.

**Where else.** Centres of direct products are found the same way in Exercise 2. Nothing like this holds for semidirect products: the group of order $18$ in Exercise 14 has $6$ classes, while its factors $C_3 \times C_3$ and $C_2$ have $9$ and $2$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.classes-and-subgroups.20 form=find-flaw marking=rule level=1 check=attacked,script -->
**Exercise 20.** The following argument claims to show that $S_3$ has a non-trivial centre. Exactly one step is wrong. Which, and why?

> (1) The class equation of $S_3$ reads $6 = |Z(S_3)| + s$, where $s$ is the sum of the sizes of the classes with more than one element.
> (2) Each class size divides $6$, so each size greater than $1$ is $2$, $3$ or $6$.
> (3) Each class size greater than $1$ is divisible by $2$, and so is $6$; hence $2$ divides $s$.
> (4) Hence $2$ divides $|Z(S_3)| = 6 - s$.
> (5) Since $|Z(S_3)| \ge 1$, it follows that $|Z(S_3)| \ge 2$, and the centre is not trivial.

<details>
<summary>Solution</summary>

**Answer.** Step (3) is wrong. Step (2) leaves $3$ as a possible size, and it occurs: the three transpositions form a class of size $3$, which is odd. In fact the class equation is $6 = 1 + 2 + 3$, and $Z(S_3) = \lbrace e \rbrace$.

Steps (1) and (2) are true, and (4) and (5) follow correctly from what comes before them. The same argument is valid for a group of order $p^n$ with $p$ prime, where every class size greater than $1$ is a power of $p$ greater than $1$ ([[grp.actions.eg-centre-of-a-p-group]]).

**Techniques.** None from the registry. The flaw is found by computing one class.

**Where else.** [[grp.actions.false-every-group-has-non-trivial-centre]] states the general error; [[grp.actions.fixed-point-congruence]] is the correct version for $p$-groups acting on any finite set.

</details>

## Techniques in this lesson

**[[tech.act-by-conjugation-on-elements]]: orbits are classes, stabilisers are centralisers.** The move is made, and named in the Packaging line, in item 1 of the proof of [[grp.actions.class-splitting-in-normal-subgroup]], in case (b) of Proof B of [[grp.actions.class-in-normal-subgroup-of-prime-index]] and in Step 2 of Proof A of [[grp.actions.complement-of-index-two-is-one-class]]. Elsewhere the lesson uses its outcome, the formula $|\mathrm{cl}_G(x)| = [G : C_G(x)]$ of [[grp.actions.class-size-is-centraliser-index]], without making the move again, and those units do not tag it. Where else: [[grp.actions.class-equation]]; [[grp.actions.commuting-pairs]]; [[grp.actions.eg-centre-of-a-p-group]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act, and watch each orbit break up.** Item 1 of the proof of [[grp.actions.class-splitting-in-normal-subgroup]] and case (b) of Proof B of [[grp.actions.class-in-normal-subgroup-of-prime-index]] (the classes of a normal subgroup inside a class of $G$), Step 2 of Proof A of [[grp.actions.complement-of-index-two-is-one-class]] (the orbit of $a$ under $H$ alone), and Exercise 15. Exercises 1, 3 and 4 apply the splitting theorems that this move proves, without making the move again, so their solutions do not tag it. Where else: [[grp.actions.normal-subgroup-orbits-equal-size]]; [[grp.actions.orbits-on-cosets-are-double-cosets]]; [[grp.permutations.class-splitting-in-an]].

**[[tech.frattini-argument]]: correct an element of $G$ by one of $N$ so that it fixes the point.** Used in item 3 of the proof of [[grp.actions.class-splitting-in-normal-subgroup]], where the stabiliser of a piece is found to be $N\,C_G(x)$. Proof A of the prime-index theorem, and Exercise 7, which orders its lines, go the other way, from $G = H\,C_G(x)$ to $\mathrm{cl}_H(x) = \mathrm{cl}_G(x)$; that converse is [[grp.actions.transitive-subgroup-factorisation]], not this move, and neither unit tags it. Where else: [[grp.actions.transitive-subgroup-factorisation]]; [[grp.sylow.frattini-argument]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion and let the count give the rest.** Proof B of the prime-index theorem; Step 3 of Proof A and the end of Proof B of the theorem on the complement. Where else: [[grp.actions.regular-criteria]]; [[x.grp.actions.orbit-stabiliser.03]].

**[[tech.pair-off-with-an-involution]]: inversion pairs things off.** Proof A of [[grp.actions.self-inverse-classes]] (on a class, and on the whole group) and Exercise 11 (on the set of classes). Where else: [[grp.actions.eg-p-equals-two-by-inverses]]; [[grp.actions.cauchy]] for $p = 2$.

**[[tech.rule-out-cyclic-central-quotient]]: $G/Z(G)$ is never cyclic and non-trivial.** The case $n = 4$ of Proof A of [[grp.actions.few-classes]]; the bound $[G:Z(G)] \ge 4$ in [[grp.actions.commuting-probability-bound]]; test T1 of Exercise 16; Exercise 18. The witness to [[grp.actions.false-any-sum-of-divisors-is-a-class-equation]] uses the same fact without naming the move. Where else: [[x.grp.actions.class-equation.08]]; [[x.grp.actions.class-equation.14]].

**[[tech.identify-by-a-faithful-action-and-order]]: embed by a faithful action and compare orders.** The case $n = 6$ of Proof A of [[grp.actions.few-classes]] (on the class of size $3$) and the case of order $12$ in Exercise 16 (on the four subgroups of order $3$). Where else: [[grp.actions.n-factorial]]; [[grp.actions.simple-group-embeds-in-an]].

**[[tech.build-normal-subgroups-from-classes]]: a normal subgroup is a union of classes containing $\lbrace e \rbrace$, of order dividing $|G|$.** The kernel in the case $n = 6$ of Proof A of [[grp.actions.few-classes]]; the kernel $M$ in the case of order $12$ of Exercise 16. (Part (b) of Exercise 5 proves the converse fact, that a subgroup which is a union of classes is normal, and its solution names the move only under "Where else". The subgroups $P$ of Exercise 16, for orders $20$ and $42$, are shown normal by that converse fact, so they are not credited here.) Where else: [[x.grp.actions.class-equation.06]]; [[x.grp.actions.class-equation.12]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: conjugation maps $G$ to $\mathrm{Aut}(N)$ with kernel $C_G(N)$.** The candidates of orders $20$ and $42$ in Exercise 16. Where else: [[grp.actions.normal-of-smallest-prime-order-is-central]]; [[grp.homs.n-over-c]].

**[[tech.strengthen-the-statement-to-induct]] and [[tech.choose-an-extremal-object]]: bound the least term, then induct with a stronger statement.** Proof A of [[grp.actions.unit-fraction-equation-finite]] and Exercise 17. Where else: [[x.grp.actions.orbit-stabiliser.16]], where the same least-term bound is applied by hand; [[grp.linear.finite-subgroups-of-so3]].

**[[tech.search-the-small-groups-first]]: test on the smallest groups in turn.** Exercise 5 (a). Where else: [[x.grp.actions.class-equation.13]]; [[grp.zoo.counterexamples]].

**[[tech.test-against-infinite-groups]]: does a counting proof survive in an infinite group?** [[grp.actions.false-complement-one-class-for-infinite-groups]], in the infinite dihedral group; the unit names the move in its last paragraph. Where else: [[grp.actions.false-derangement-in-infinite-groups]]; [[grp.actions.false-index-three-is-normal-in-an-infinite-group]].

**[[tech.build-a-semidirect-product]]: build the group you need from a normal subgroup and an automorphism.** Exercises 10, 13 (c) and 14. Where else: [[grp.zoo.f20]]; [[grp.zoo.c7-c3]].

**[[tech.fibres-are-cosets]]: the elements with a given effect form a coset.** Exercise 4 (b): the elements conjugating $\sigma$ to $\sigma^2$ form a coset of the centraliser. Where else: [[grp.actions.transporter-is-coset]]; [[grp.homs.first-isomorphism]].

**[[tech.count-orbits-by-averaging]]: the number of orbits is the average number of fixed points.** Exercise 15, for the classes of $G$ outside $H$. Where else: [[grp.actions.orbit-counting]]; [[grp.actions.commuting-pairs]].

One move that recurs here is not in the registry: write $1$ (or a class equation divided by $|G|$) as a sum of unit fractions and bound the denominators. It is used in Proof A of [[grp.actions.few-classes]], in Proof A of [[grp.actions.unit-fraction-equation-finite]] (Proof B uses only the equation and bounds nothing), in the proof of [[grp.actions.finitely-many-groups-with-k-classes]], which is its most direct use, in Exercises 9, 16 and 17, and in [[x.grp.actions.orbit-stabiliser.16]]. It is proposed to the registry. Exercises 1, 2, 3, 6, 7, 8, 9, 12, 19 and 20 use no registered technique; each says so in its solution, with what it uses in its place.

## Connections

- **What the lesson uses.** The conjugation action and its class equation ([[grp.actions.conjugation-action]], [[grp.actions.class-equation]]); orbit–stabiliser; the behaviour of a normal subgroup acting on an orbit of the whole group ([[grp.actions.normal-subgroup-orbits-equal-size]]); Cauchy's theorem ([[grp.actions.cauchy]]) for Proof B on two classes and for Exercises 13 and 16; and from earlier clusters the product formula, the second isomorphism theorem and the fact that $G/Z(G)$ is never cyclic and non-trivial.
- **What it generalises and specialises.** [[grp.actions.class-splitting-in-normal-subgroup]] is [[grp.actions.normal-subgroup-orbits-equal-size]] for the conjugation action, with the number of pieces computed. The prime-index theorem is its case $[G:N] = p$, and the rule for $A_n$ inside $S_n$ ([[grp.permutations.class-splitting-in-an]]) is the case $p = 2$ of the prime-index theorem. Part (a) of the prime-index theorem is an instance of [[grp.actions.transitive-subgroup-factorisation]].
- **How the halves meet.** Under the hypothesis of [[grp.actions.complement-of-index-two-is-one-class]], every class of $G$ inside $H$ other than $\lbrace e \rbrace$ splits into two classes of $H$, by part (b) of the prime-index theorem, while the elements outside $H$ form one class; the groups with this property are the generalised dihedral groups of Exercise 13. The theorem on self-inverse classes feeds Proof B of [[grp.actions.few-classes]] and Exercise 11.
- **What uses it.** [[grp.actions.few-classes]] and [[grp.actions.finitely-many-groups-with-k-classes]] are first steps towards classifying groups by their number of classes; the bound $5/8$ completes the question left open in [[grp.actions.commuting-pairs]]. The splitting of classes in normal subgroups of prime index is how the classes of $A_5$ are found before [[grp.permutations.a5-simple]] (Exercise 4).
- **What it is easily confused with.** Being conjugate in $G$ and being conjugate in a subgroup; "stays whole or splits into $[G:N]$" for composite index; "conjugate to its inverse" and "of order $2$"; the number of classes of a subgroup and of the group; the order of a centraliser and the class itself. Each is a false statement above with a witness.
- No connection was looked for outside group theory, except that the unit-fraction equation is a question of elementary number theory and the same equation with three terms governs [[grp.linear.finite-subgroups-of-so3]].

## Check record

**Attack, round 1.** On 5 December 2026 one attacker, given only this file and not the script, read the whole lesson and examined every unit. It re-derived by hand every proof, the classification of the groups with three and four classes, the case analysis of Proof A of [[grp.actions.few-classes]], every witness and every argument that no smaller group will do. By its own throwaway script it recomputed the counts $1, 1, 3, 14, 147$ of solutions of the unit-fraction equation and the largest entries $1, 2, 6, 42, 1806$, the fourteen solutions for $k = 4$ and the twelve that survive the divisibility test, the class sizes $1, 2, 2, 2, 2, 9$ of the group of order $18$, and $k^{2^{k-1}}$ for $k \le 5$. It raised 12 objections: 1 error, 3 gaps, 3 unclear, 5 nits. The writer checked each one, recomputing in a scratch script where it made a concrete claim. All 12 were accepted and fixed; none is open and no unit is disputed. Every unit is now marked `attacked`.

**The objections, and what was done about each.**

1. [[x.grp.actions.classes-and-subgroups.17]], error. The remark after the proof gave the bound $k^{2^{k-1}}$ as $1, 2, 9$ for $k = 1, 2, 3$; it is $1, 4, 81$. The old script asserted the bound against the true largest denominators, but not the numbers printed in the remark, so it did not catch them. Accepted and fixed: the remark now reads $1^1 = 1$, $2^2 = 4$, $3^4 = 81$ against $1, 2, 6$, and $4^8 = 65536$ against $12$, and says the bound is far from sharp. No other unit used these numbers. The script now asserts $1, 4, 81, 65536$, and that groups of orders $1, 2, 6, 12$ with $1, 2, 3, 4$ classes exist; that these orders are the largest rests on [[grp.actions.few-classes]] and Exercise 16 and is not checked.
2. [[grp.actions.eg-splitting-in-dihedral]], [[x.grp.actions.classes-and-subgroups.05]], [[x.grp.actions.classes-and-subgroups.18]], gap. All three take the classes of $D_n$ (for $n$ even, the two classes of reflections; in $D_6$, the class $\lbrace s, r^2 s, r^4 s \rbrace$; the classes of $D_4$) from [[x.grp.actions.class-equation.07]], which was not in `assumes`. Accepted and fixed: it is now in `assumes`, with a reason naming the three units. It is an exercise of the earlier lesson 06 of this cluster, solved there for both parities of $n$. The text of the three units is unchanged.
3. [[x.grp.actions.classes-and-subgroups.16]], gap. Part (b) took the class equation $12 = 1 + 3 + 4 + 4$ of $A_4$ from [[grp.actions.eg-class-equation-of-a4]], not in `assumes`. Accepted and fixed by citing this lesson's own pair instead: Case 1 of [[grp.actions.pair-a4-in-s4-and-v4-in-a4]] finds the classes of $A_4$, namely $\lbrace e \rbrace$, the three double transpositions and two classes of four $3$-cycles. So no new entry in `assumes` is needed.
4. [[x.grp.actions.classes-and-subgroups.13]], gap. The sentence "so the groups of the theorem are exactly these generalised dihedral groups" needed the step from parts (a) and (b) to an isomorphism with $H \rtimes \langle t \rangle$; as written, part (c) proved only the converse. Accepted and fixed: a paragraph "The two directions together" now shows that every element of $G$ is $h a^{\epsilon}$ for exactly one pair $(h, \epsilon)$, since $G = H \cup Ha$ with the cosets disjoint; it computes $(h a^{\epsilon})(h' a^{\delta}) = h\,h'^{(-1)^{\epsilon}} a^{\epsilon + \delta}$ from $a^2 = e$ and $a h' a^{-1} = h'^{-1}$; and it concludes that $(h, t^{\epsilon}) \mapsto h a^{\epsilon}$ is an isomorphism. The connection "How the halves meet", which rests on this sentence, is now covered. The script checks the isomorphism for $D_3$, $D_5$ and $D_7$ (instances only).
5. [[x.grp.actions.classes-and-subgroups.16]], nit. In the candidate $(3, 3, 4, 12)$ with $|M| = 4$, the product formula was applied without saying that $M \cap Q = \lbrace e \rbrace$ or that $MQ$ is a subgroup. Accepted and fixed: the solution now says that $MQ$ is a subgroup because $M$ is normal ([[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]]), and that $M \cap Q$ has order dividing both $4$ and $3$, so it is $\lbrace e \rbrace$. The script asserts in $A_4$ that each of the four subgroups of order $3$ meets $V_4$ only in $e$ and that the action on the four is faithful (instances only).
6. [[x.grp.actions.classes-and-subgroups.16]], unclear. The remark claimed that the same method "decides" the groups with five classes and that the tests "carry over", which is not shown; those groups include $S_4$ and $A_5$, and recognising them takes far more. Accepted and fixed: the remark now says only that the first steps apply (the $147$ solutions, the divisibility test, T1 and T2), that identifying the survivors takes more work and is not done here, and that the candidates include $(3, 4, 4, 8, 24)$ and $(3, 4, 5, 5, 60)$, the centraliser orders of $S_4$ and $A_5$. No list of the groups with five classes is given, since nothing here proves one. The script asserts the $147$, the two centraliser tuples, and that both are solutions passing the divisibility test.
7. [[grp.actions.few-classes.proof-element-orders]], nit. The title claimed Statement 2 and Statement 4, while the proof showed only that two classes force order $2$. Accepted and fixed: the title now names the forward direction of Statement 2, and the proof ends with the converse in one line and with Statement 4 from Statements 1 and 2, as in Proof A.
8. [[grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes]] (the paragraph comparing the two proofs), unclear. "Any divisor of $[G:N]$ that the subgroups between $N$ and $G$ allow" read as if every intermediate subgroup gave a splitting, and "both use that $HC_G(x)$ is a subgroup" was true of Proof B only in case (a). Accepted and fixed: the paragraph now says that Proof A in both cases, and Proof B in case (a), use the subgroup $HC_G(x)$, and that the number of pieces $[G : N\,C_G(x)]$ is a divisor of $[G:N]$, being the index of the subgroup $N\,C_G(x)$ that contains $N$, and need not be $1$ or $[G:N]$ when the index is composite.
9. [[x.grp.actions.classes-and-subgroups.02]], [[x.grp.actions.classes-and-subgroups.06]], [[x.grp.actions.classes-and-subgroups.11]], unclear. They were marked `script`, but parts 2(a), 6(a) and 11(a) are claims about every finite group, which a script can test only on instances. Accepted: the three are now marked `attacked` only, and the Script paragraph below says what is asserted for them (the witnesses $D_4 \times C_2$ to 2(b), $C_4$ to 6(b) and $S_3$ to 11(b), and 11(a) on instances). By the same rule the writer also removed the mark `script` from [[x.grp.actions.classes-and-subgroups.18]], whose answers "none" to (c), (d) and (e) are claims about every group of orders $4$, $6$ and $8$; the attacker did not raise this.
10. The section "Techniques in this lesson", nit. It listed [[tech.restrict-the-action-to-a-subgroup]] for Exercises 1, 3 and 4, [[tech.frattini-argument]] for Exercise 7 and [[tech.build-normal-subgroups-from-classes]] for Exercise 5 (b), while those solutions tag none of them; and it listed [[tech.identify-by-a-faithful-action-and-order]] and [[tech.build-normal-subgroups-from-classes]] for Proof A of [[grp.actions.few-classes]], whose Packaging line named neither. Accepted and fixed, by making the section follow the units: the section now says that Exercises 1, 3 and 4 apply the splitting theorems without making the move again, that Exercise 7 only orders the lines of Proof A of the prime-index theorem, and that Exercise 5 (b) proves the fact behind the move without making it. The Packaging line of Proof A of [[grp.actions.few-classes]] now names the three moves it makes (a cyclic quotient by the centre ruled out for $n = 4$; the kernel found among unions of classes and the group identified by a faithful action for $n = 6$). For the same agreement the Packaging lines of the proof of the bound $5/8$ and of Proof B of the theorem on the complement now name [[tech.rule-out-cyclic-central-quotient]] and [[tech.compare-sizes-to-force-equality]], which the section already listed for them. Round 2 found that this fix was incomplete: three entries of the section still credited units that did not name the technique (round 2, item 1).
11. The Check record, nit. Its first Script paragraph listed the example on $D_n$ among the claims of units marked `script`, while that unit was marked `none` and the second paragraph called the same check instances only. Accepted and fixed: the Script paragraph below has been rewritten to agree with the marks.
12. [[x.grp.actions.classes-and-subgroups.14]], nit. "The smallest instance with $H$ cyclic is $S_3 = D_3$" is false as worded: $G = C_2$ with $H = \lbrace e \rbrace$ satisfies the hypothesis. Accepted and fixed: it now reads "with $H$ cyclic and non-trivial", and notes that $C_2$ with $H = \lbrace e \rbrace$ already qualifies. The script asserts both.

**Changed after round 1.** The text of these units changed: [[grp.actions.few-classes.proof-unit-fractions]] (its Packaging line), [[grp.actions.few-classes.proof-element-orders]] (the title and the last paragraph), [[grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes]] (the comparison paragraph), [[grp.actions.commuting-probability-bound.proof-centre-has-index-at-least-four]] and [[grp.actions.complement-of-index-two-is-one-class.proof-bound-the-centraliser]] (their Packaging lines), and Exercises 13, 14, 16 and 17. Exercises 2, 6, 11 and 18 changed only their check marks. So did the front matter (`assumes`), the section "Techniques in this lesson", this record and the script. All of this except the script was re-examined in round 2.

**Attack, round 2.** On 5 December 2026 a fresh attacker, given the file, examined the units changed after round 1, the front matter, the section "Techniques in this lesson" and this record; it did not re-read the units that round 1 left unchanged, and its report does not say that it read `checks/classes_and_subgroups.py`. It re-derived each changed unit independently, and by its own throwaway script recomputed the counts $1, 1, 3, 14, 147$ and largest entries $1, 2, 6, 42, 1806$ of the unit-fraction equation, the fourteen solutions for $k = 4$ and the twelve that pass the divisibility test (the two that fail are $(2, 3, 10, 15)$ and $(3, 4, 4, 6)$), $z$ and the class sizes of each survivor, and $k^{2^{k-1}} = 1, 4, 81, 65536$. It found every case of Exercise 16, the induction of Exercise 17 and every fix of round 1 sound. It raised 7 objections: 0 errors, 0 gaps, 1 unclear, 6 nits. The writer checked each against the text; all 7 were accepted and fixed, none is open and no unit is disputed.

1. The section "Techniques in this lesson", unclear. Three entries credited units that do not name the technique: [[tech.act-by-conjugation-on-elements]] was named by no unit at all, though credited to the pair, both splitting theorems, the theorem on the complement and [[grp.actions.few-classes]]; [[tech.restrict-the-action-to-a-subgroup]] was credited to both splitting theorems and the pair, but only Exercise 15 tagged it; [[tech.frattini-argument]] was credited to Proof A of the prime-index theorem, whose Packaging line is "Direct, in two cases". Accepted and fixed, unit by unit. Item 1 of [[grp.actions.class-splitting-in-normal-subgroup.proof-act-on-the-pieces]], case (b) of [[grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes]] and Step 2 of [[grp.actions.complement-of-index-two-is-one-class.proof-count-distinct-conjugates]] do make both conjugation moves (a subgroup alone acts by conjugation on an orbit of $G$, and its orbits and stabilisers are read off), so their Packaging lines now name both, and the section credits exactly these and Exercise 15. The pair and the statements have no Packaging line and are no longer credited; the section says that the other units use the formula $|\mathrm{cl}_G(x)| = [G : C_G(x)]$ without making the move. Proof A of the prime-index theorem proves the converse of the Frattini factorisation, which is [[grp.actions.transitive-subgroup-factorisation]] and not the registry's move, so the credit is dropped and the section says so; Exercise 7 is mentioned in the same sentence. A check of every technique in the front matter against the units found two more credits of the same kind, which the attacker did not raise: [[tech.test-against-infinite-groups]] was credited only to [[grp.actions.false-complement-one-class-for-infinite-groups]], which did not name it, so that unit now names it in one sentence; and [[tech.rule-out-cyclic-central-quotient]] was credited to [[grp.actions.false-any-sum-of-divisors-is-a-class-equation]], which does not name it, so the section now says that the unit uses the fact without naming the move.
2. The last paragraph of the section "Techniques in this lesson", nit. It said the unregistered unit-fraction move is used in both proofs of [[grp.actions.unit-fraction-equation-finite]], but Proof B bounds nothing; and it left out the proof of [[grp.actions.finitely-many-groups-with-k-classes]]. Accepted and fixed: it now names Proof A only, says Proof B uses only the equation, and adds the proof of the finiteness theorem as the most direct use.
3. [[x.grp.actions.classes-and-subgroups.16]] with the section "Techniques in this lesson", nit. The solution tagged [[tech.build-normal-subgroups-from-classes]] for the subgroups $P$ and $M$. $M$ is found by that move, among the unions of classes of order dividing $12$; $P$ is a subgroup shown to be a union of classes and then called normal, which is the converse fact, and the section says of Exercise 5 (b) that the converse is not the move. Accepted and fixed: the solution and the section now credit the kernel $M$ only, and both say that $P$ uses the converse fact, as in Exercise 5 (b).
4. The front matter, the note in `checks.attack`, nit. It called the round-1 gap in Exercise 13 "the converse step", while item 4 of round 1 says the missing step was the forward one, from (a) and (b) to an isomorphism with $H \rtimes \langle t \rangle$. Accepted and fixed: the note now says the forward step.
5. The front matter, the reasons in `assumes`, nit. The reasons for [[grp.cosets.permutable-subgroups]], [[grp.cosets.product-is-subgroup]] and [[grp.cosets.product-formula]] did not mention the case $(3, 3, 4, 12)$ of Exercise 16, which round 1 made cite them; the reason for [[x.grp.actions.class-equation.08]] named only Exercise 16, while the false statements on the classes of a subgroup and on centraliser orders also cite it, for orders $9$ and $4$; and Proof A of [[grp.actions.few-classes]] cited [[x.grp.actions.orbit-stabiliser.16]] as "the arithmetic of", without an entry in `assumes`. Accepted and fixed: the four reasons now name those units. The proof does its arithmetic in full and takes nothing from the earlier exercise, so its citation now reads as a comparison rather than being added to `assumes`.
6. [[grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes]], nit. Part (a) of the theorem asserts $G = H\,C_G(x)$, which Proof B did not state, and the theorem's "exactly one" needs the two cases to be exclusive, which Proof B did not say. Accepted and fixed: the proof now opens by saying that either some element of $C_G(x)$ lies outside $H$ or $C_G(x) \subseteq H$, exactly one, and these are the hypotheses of (a) and (b); in (a) it now concludes $HC = G$, since $HC$ is a subset of $G$ with $|G|$ elements, and states $[C : C_H(x)] = p$.
7. [[x.grp.actions.classes-and-subgroups.13]], nit. In (a) the solution cited Part 3 of the theorem on the complement, which is stated when (i) and (ii) hold, while the exercise gives only (i); and in (c) it made the existence of the semidirect product depend on inversion having order $2$. Accepted and fixed: (a) now says that the hypothesis is (i), so (ii) holds by Part 2, before using Part 3; (c) now says that inversion is an automorphism of $A$ whose square is the identity, which is all the semidirect product needs, and treats $A = \lbrace e \rbrace$ in a sentence of its own.

**Changed after round 2.** The text of these units changed: the Packaging lines of [[grp.actions.class-splitting-in-normal-subgroup.proof-act-on-the-pieces]] and [[grp.actions.complement-of-index-two-is-one-class.proof-count-distinct-conjugates]]; [[grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes]] (the opening sentence on the two cases, the end of case (a), and the Packaging line); the citation of [[x.grp.actions.orbit-stabiliser.16]] in [[grp.actions.few-classes.proof-unit-fractions]]; the last paragraph of [[grp.actions.false-complement-one-class-for-infinite-groups]]; parts (a) and (c) of the solution of Exercise 13; and the Techniques line of Exercise 16. So did the front matter (the reasons in `assumes` and `checks.attack`), the section "Techniques in this lesson" and this record. No concrete claim changed, so the script did not. None of these round-2 changes has been re-examined by an attacker; the units keep the mark `attacked` from the earlier rounds, as after round 1.

**Script.** `checks/classes_and_subgroups.py` builds the groups as permutation groups or from explicit multiplication rules and computes classes, centralisers and centres by brute force. It asserts every concrete claim of the units marked `script`: the pair (the classes of $S_4$ in $A_4$ and of $A_4$ in $V_4$, the class of $(1\,2\,3)$ in $A_4$ as listed, the centralisers); the counts, largest entries and lists of solutions of the unit-fraction equation for $k \le 5$; the class counts and centres in the example on the bound $5/8$; the witnesses to the false statements on conjugacy in $A_3$, on inverses in $S_3$ and on the centre of $S_3$; and the answers to Exercises 1, 3, 4, 9, 10 and 20. The remark in the example on the unit-fraction equation that no group gives $(2, 4, 4)$ is taken from Proof A of [[grp.actions.few-classes]]; the script asserts only that $C_4$ and $V_4$ do not give it.

It also asserts instances only, which do not earn the mark `script`: the example on $D_n$, for $n = 3$ to $10$; the general splitting theorem for $89$ choices of $(G, N, x)$ with $G$ among $S_4$, $A_4$, $D_6$ and $S_5$; the prime-index theorem for seven pairs, including the group of order $55$; the theorem on the complement for $S_3$, $D_5$, $D_7$ and the group of order $18$, and its failure for $D_4$, $D_6$ and $C_4$; the theorem on self-inverse classes for groups of orders $3$, $5$, $9$, $21$ and several of even order; the bound $5/8$ and its equality case for nine non-abelian groups; the least-denominator bound of Proof A of the lemma for $k \le 5$; Exercise 2 (the witness $D_4 \times C_2$ to (b); (a) is argued); Exercise 6 (the witness $C_4$ to (b); (a) is argued); Exercise 11 (the witness $S_3$ to (b), and (a) for four groups of odd order); Exercises 12 and 15 for a few pairs of groups; Exercise 13, the isomorphism of "The two directions together" for $D_3$, $D_5$ and $D_7$; Exercise 17, the bound against the true largest denominators for $k \le 5$, the recursion behind it, and the numbers of the remark; Exercise 18 (the witnesses to (a), (b) and (f), and for (c), (d) and (e) only that the centre would have index $2$); the formula of Exercise 19 for $S_3 \times C_3$ and $D_4 \times C_2$; and, for the false statement on sums of divisors, that $C_4$, $V_4$, $C_6$ and $S_3$ do not have the class equations $1 + 1 + 2$ and $1 + 1 + 2 + 2$ (that no group has them is argued, not checked). Where a unit claims that no smaller group will do, or claims a classification, the script asserts the witnesses and the arithmetic but not the argument over all groups, and the unit is not marked `script`: the false statements on $D_6$, $D_5$ and $D_4$, and Exercises 5 (the witnesses $C_4$ and $D_6$ are asserted), 14 (the group of order $18$, its class equation, that $G \setminus H$ is one class, and the remark that $C_2$ with $H = \lbrace e \rbrace$ and $S_3$ with $H = A_3$ qualify) and 16 (asserted: the twelve survivors of the divisibility test, the eight survivors of tests T1 and T2, the centraliser orders of $C_4$, $V_4$, $D_5$ and $A_4$, the class sizes behind each remaining candidate, the class counts $5$ and $7$ of the affine groups of orders $20$ and $42$, which the solution does not use, the four subgroups of order $3$ of $A_4$ with the faithful action on them, and the numbers in the remark on five classes); for the infinite dihedral group it asserts the two conjugation identities only in finite dihedral groups $D_n$ with $n$ even. The script runs in about ten seconds.
