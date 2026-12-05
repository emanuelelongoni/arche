---
id: lesson.grp.foundations.subgroups
title: Subgroups and the subgroup tests
cluster: grp.foundations
state: draft
assumes:
  - id: grp.foundations.group
    reason: The definition of a subgroup asks that a subset be a group under the restricted product, and formulation (b) of the definition of a group, with its three operations, is the form the subgroup tests check.
  - id: grp.foundations.closed-subset
    reason: The proof of the subgroup tests uses that an equation holding for all elements of G, here associativity, holds for the elements of a subset closed under the product.
  - id: grp.foundations.identity-and-inverse-unique
    reason: The proof that a subgroup has the identity and the inverses of G uses that an element of a group has only one inverse; the proof of the subgroup tests uses it to get (b^-1)^-1 = b.
  - id: grp.foundations.cancellation
    reason: The proof that a subgroup has the identity of G cancels f from ff = fe; both proofs of the finite subgroup test cancel (a^i = a^j gives a^(j-i) = e, and ax = ay gives x = y); the proof that the union of two subgroups is a subgroup only when one contains the other, and the solutions of Exercises 10, 12, 13, 15 and 18, cancel a factor.
  - id: grp.foundations.inverse-of-product
    reason: The solutions of Exercises 11(b) and 13(a) use (xy)^-1 = y^-1 x^-1.
  - id: grp.foundations.translations-are-bijections
    reason: Proof B of the finite subgroup test uses that x -> ax is injective on G, and restricts it to the finite subset.
  - id: grp.foundations.integer-powers
    reason: The set of powers of an element, and the proofs of the theorem on it and of Proof A of the finite subgroup test, use a^k for every integer k.
  - id: grp.foundations.laws-of-exponents
    reason: The proof that the powers of an element form a subgroup uses a^j a^k = a^(j+k) and (a^k)^-1 = a^-k; Proof A of the finite subgroup test uses a a^(n-1) = a^n; Exercises 6, 7 and 13 compute with powers.
  - id: grp.foundations.order-of-element
    reason: Proof A of the finite subgroup test uses the order of an element and that a^n = e for a of order n; so does Exercise 7; the remark after Exercise 13 speaks of the order of a conjugate.
  - id: grp.foundations.distinct-powers
    reason: Statement 3 of the theorem on the powers of an element counts them; the false statement on unions of subgroups uses that an element of order n has n different powers; the false statement on closed subsets and Exercise 18(b) use that the powers of an element of infinite order are pairwise different.
  - id: grp.foundations.order-divides-group-order
    reason: The false statement on unions of two subgroups (minimality of its witness) and Exercise 11(c) use that the order of an element of a finite group divides the order of the group, to see that a group of prime order is the set of powers of each of its elements other than e; Exercises 11(c) and 18(e) use it in a group of order 4.
  - id: grp.foundations.powers-of-a-power
    reason: The example on the powers of a sixth root of unity quotes its prediction that the powers of g^2 are those of g when g has odd order; Exercise 7 reproves the case it needs, that g is a power of g^k when k is coprime to the order of g.
  - id: grp.foundations.order-of-conjugate
    reason: Exercise 13 uses its statement 1, (x g x^-1)^k = x g^k x^-1 for every integer k.
  - id: grp.foundations.exponent-two-abelian
    reason: Exercise 11(c) uses that a group in which every square is e is abelian, for the groups of order 4 that are not cyclic.
  - id: grp.foundations.square-law-abelian
    reason: The false statement on squares says where the abelian argument fails, using that (gh)^2 = g^2 h^2 holds exactly when g and h commute.
  - id: grp.foundations.units-of-a-monoid
    reason: The false statement that a group inside a monoid shares its identity says that the groups inside a monoid that do share its identity are exactly the subgroups of its group of units.
  - id: grp.foundations.eg-residues-under-addition
    reason: The residues modulo n under addition are used in the examples, in the false statement on a group inside a group, and in Exercises 2, 3 and 18.
  - id: grp.foundations.eg-invertible-matrices
    reason: The examples, and Exercises 1 and 6, work inside the group of invertible matrices GL_n.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 18 uses that a cyclic group of order n has exactly one subgroup of each order dividing n, and no other subgroups.
  - id: grp.cosets.coset
    reason: The solutions of Exercises 15 and 18 use left cosets gA, and that of Exercise 14(d) right cosets Hg, with the facts that two cosets of one subgroup are equal or disjoint and that left cosets have as many elements as the subgroup.
  - id: grp.cosets.index
    reason: Exercise 15 concludes that a subgroup has index 2, that is, exactly two left cosets.
  - id: grp.cosets.lagrange
    reason: Only as a pointer or a second route, never needed. The false statement on squares remarks that 9 does not divide 12; the solution of Exercise 10 and the Where else of Exercise 11 give it as a second route; the solution of Exercise 9 names it to reject line B; the comparison of the two proofs of the finite subgroup test points to it.
  - id: grp.classification.order-up-to-15
    reason: The false statement on squares uses the list of the groups of order less than 12 to say that no smaller group is a witness.
  - id: grp.zoo.s3
    reason: The examples list the subgroups of S_3; Exercises 1, 6, 11 and 12 and the remark in the false statement on squares compute with permutations of three points, composed right to left.
  - id: grp.zoo.v4
    reason: Witness to the false statements on unions of two and of three subgroups; Exercises 15 and 18.
  - id: grp.zoo.d4
    reason: The pair, the example of a finite group of matrices, the false statement on squares and Exercises 2 and 15 use the eight symmetries of a square.
  - id: grp.zoo.q8
    reason: The example of a finite group of matrices realises Q_8 in GL_2(C); Exercises 2 and 15 use its subgroups.
  - id: grp.zoo.a4
    reason: Witness to the false statement that the squares form a subgroup.
  - id: grp.zoo.dic3
    reason: Second witness to the false statement that the squares form a subgroup.
  - id: grp.zoo.dn
    reason: The example of a finite group of matrices and the false statement on squares (D_5) use the dihedral groups.
  - id: grp.zoo.circle
    reason: The roots of unity in the examples, in the chain of 2-power roots of unity and in Exercise 19.
  - id: grp.zoo.q-and-q-mod-z
    reason: Exercise 19 works in the rationals modulo 1, and Exercise 17 and the false statement on subgroups of Q in the rationals.
  - id: grp.zoo.euclidean-plane
    reason: The example of a finite group of matrices places the symmetries of a regular polygon inside the isometries of the plane.
  - id: grp.zoo.cn
    reason: Exercises 7 and 18 use cyclic groups of small order.
techniques: [tech.pigeonhole-on-powers, tech.compare-sizes-to-force-equality, tech.take-least-exponent-and-divide, tech.bezout-on-exponents, tech.define-the-smallest-such-object, tech.realise-inside-a-concrete-group, tech.check-well-definedness, tech.test-against-infinite-groups, tech.search-the-small-groups-first, tech.drop-a-hypothesis, tech.look-at-the-smallest-case, tech.transport-structure-along-an-isomorphism, tech.tabulate-and-guess]
connections:
  - from: grp.foundations.finite-subgroup-test
    rel: same-idea-as
    to: grp.foundations.finite-cancellative-monoid
    reason: Proof B of the finite subgroup test is the argument of Proof A of the theorem on finite cancellative monoids (an injective translation of a finite set is onto) run inside a finite subset of a group; Proof A here repeats the repetition of powers of Proof B there.
  - from: grp.foundations.subgroups-of-z.proof-least-positive-element
    rel: same-idea-as
    to: grp.foundations.order-of-element.proof-divide-by-the-least-exponent
    reason: The exponents k with g^k = e form a subgroup of Z, and the proof that |g| divides each of them divides by the least positive one, exactly as Proof A divides each member of H by its least positive member.
  - from: grp.foundations.subgroups-of-cyclic
    rel: generalises
    to: grp.foundations.subgroups-of-z
    reason: Z is the infinite cyclic group generated by 1, and its subgroups nZ are the sets of powers of the powers of the generator.
  - from: grp.foundations.generated-subgroup
    rel: uses
    to: grp.foundations.intersection-of-subgroups
    reason: The subgroup generated by a set S is the intersection of all subgroups that contain S, which is a subgroup by the theorem on intersections.
  - from: grp.foundations.powers-form-a-subgroup
    rel: specialises
    to: grp.foundations.generated-subgroup
    reason: Statement 2 of the theorem shows that the set of powers of a is the smallest subgroup containing a, which is the subgroup generated by the one-element set with element a.
  - from: grp.foundations.finitely-generated-has-maximal
    rel: uses
    to: grp.foundations.union-of-chain
    reason: The proof applies Zorn's lemma to the proper subgroups containing a given one; that the union of a chain of them is a subgroup is the theorem here.
  - from: grp.foundations.false-group-needs-ambient-identity
    rel: contrasts-with
    to: grp.foundations.subgroup-identity
    reason: Inside a group, a subset that is a group under the restricted product has the identity of the group; inside a monoid it need not, because the proof cancels in the ambient structure.
  - from: grp.foundations.union-of-two-subgroups
    rel: contrasts-with
    to: grp.foundations.intersection-of-subgroups
    reason: Every intersection of subgroups is a subgroup, but a union of two is one only when the two are nested.
checks:
  scripts: [checks/subgroups.py]
  attack: {date: 2026-12-05, objections: 15, open: 0, note: "two rounds: round 1 read the whole lesson, front matter included; round 2 the 8 units changed after round 1, the opening paragraph of Examples and false neighbours and the Connections section"}
---

# Subgroups and the subgroup tests

Throughout, $G$ is a group with identity $e$, written multiplicatively. Powers $a^k$ are defined for every integer $k$ ([[grp.foundations.integer-powers]]), and the laws of exponents ([[grp.foundations.laws-of-exponents]]) are used without comment. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. For a subset $H$ of a group written multiplicatively, $H^{-1}$ means $\lbrace h^{-1} : h \in H \rbrace$ and $gH$ means $\lbrace gh : h \in H \rbrace$.

A group often sits inside a larger one: the even integers inside the integers, the rotations of a square inside all its symmetries, the matrices of determinant $1$ inside the invertible matrices. This lesson says what that means, gives the tests that decide it in a few lines, and shows what survives the two ways of combining subgroups, intersection and union.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-evens-and-rotations check=attacked,script -->
**Two groups inside groups, and two near misses.**

*Case 1: inside the integers under addition.* Let $E$ be the set of even integers and $N$ the set of non-negative integers, both inside $(\mathbb{Z}, +)$.

- $E$: a sum of two even integers is even; $0$ is even; the negative of an even integer is even. So the sum of $\mathbb{Z}$ restricts to an operation on $E$, $0$ is neutral for it, and every element of $E$ has its negative in $E$.
- $N$: a sum of two non-negative integers is non-negative, and $0 \in N$. But $3 \in N$ and $-3 \notin N$; no element $x$ of $N$ satisfies $3 + x = 0$, since $3 + x \ge 3$.

*Case 2: inside the symmetries of a square.* Label the corners of a square $1, 2, 3, 4$ anticlockwise, and write each of its eight symmetries as a permutation of the corners ([[grp.zoo.d4]]). The rotations are $e$, $r = (1\,2\,3\,4)$, $r^2 = (1\,3)(2\,4)$ and $r^3 = (1\,4\,3\,2)$. The reflections are $s = (2\,4)$, $rs = (1\,2)(3\,4)$, $r^2 s = (1\,3)$ and $r^3 s = (1\,4)(2\,3)$.

- The rotations: $r^i r^j = r^{i+j}$, with the exponent read modulo $4$ because $r^4 = e$; so a product of two rotations is a rotation. The identity $e$ is a rotation, and the inverse of $r^i$ is $r^{4-i}$, again a rotation.
- The reflections: each is its own inverse; for instance $s s = e$. But a product of two reflections is a rotation: $s \cdot r^2 s = (2\,4)(1\,3) = (1\,3)(2\,4) = r^2$, and $s \cdot s = e$. The identity is not a reflection.

**Prompt.** In each case one subset is a group under the operation of the big group and the other is not. Which of the three properties (closed under the operation, contains the identity, closed under taking inverses) does each of the four subsets have? Does any one of the properties follow from the other two? Does any one follow from closure under the operation alone?

<details>
<summary>What the two cases share</summary>

| Subset | closed under the operation | contains the identity | closed under inverses |
|---|---|---|---|
| even integers | yes | yes | yes |
| non-negative integers | yes | yes | no |
| rotations of the square | yes | yes | yes |
| reflections of the square | no | no | yes |

The two subsets that are groups have all three properties, and those are exactly what is needed: associativity holds for all elements of the big group, so it holds in the subset. The two near misses fail in opposite ways. The non-negative integers are closed under the operation but not under inverses; the reflections are closed under inverses but not under the operation. So neither of these two properties follows from the other.

The identity is different: it follows from the other two, as long as the subset is not empty. If $h$ is in the subset and the subset is closed under inverses and products, then $e = h h^{-1}$ is in it. The reflections are not closed under products and miss $e$; the non-negative integers contain $0$ although they are not closed under negation, so containing the identity does not give inverses either. Nor does closure under the operation follow from the other two: the reflections together with the identity, $\lbrace e, s, rs, r^2 s, r^3 s \rbrace$, contain $e$ and the inverse of each of their elements, but $s \cdot rs = (2\,4)(1\,2)(3\,4) = (1\,4\,3\,2) = r^3$ is not among them. So of the three properties only one, the identity, follows from the other two, and only for a non-empty subset. These observations are the subgroup tests ([[grp.foundations.subgroup-tests]]).

In a finite group, closure under the operation alone is enough for a non-empty subset ([[grp.foundations.finite-subgroup-test]]): the rotations form a finite set closed under products, and that already forces the identity and inverses into it. The non-negative integers show that in an infinite group it is not enough.

</details>

## Statements

<!-- unit: kind=definition id=grp.foundations.subgroup check=attacked -->
**Definition (subgroup).** A *subgroup* of $G$ is a subset $H \subseteq G$ such that the product of any two elements of $H$ lies in $H$, and $H$ is a group under the product of $G$ restricted to $H$. We write $H \le G$.

- *Proper and trivial.* $H < G$ means $H \le G$ and $H \ne G$; such an $H$ is a *proper* subgroup. Every group has the subgroups $G$ and $\lbrace e \rbrace$, the *trivial* subgroup.
- *The set of all subgroups.* $\operatorname{Sub}(G)$ denotes the set of all subgroups of $G$.
- *Equivalent formulations.* By statements 2, 3 and 4 of [[grp.foundations.subgroup-tests]], each of the following says the same as $H \le G$:
  - (b) $e \in H$, and $H$ is closed under the product and under $a \mapsto a^{-1}$; that is, $H$ is closed under the three group operations of formulation (b) of [[grp.foundations.group]];
  - (c) the *two-step test*: $H$ is not empty, and $ab \in H$ and $a^{-1} \in H$ for all $a, b \in H$;
  - (d) the *one-step test*: $H$ is not empty, and $a b^{-1} \in H$ for all $a, b \in H$.

  If $H$ is finite, closure under the product and $H \ne \emptyset$ suffice ([[grp.foundations.finite-subgroup-test]]).

*Remarks.*

- A subgroup is not empty, since it contains its own identity; by [[grp.foundations.subgroup-identity]] that identity is $e$, and the inverse of $h$ in $H$ is $h^{-1}$.
- *Subgroups of subgroups.* If $H \subseteq K$ are both subgroups of $G$, then $H \le K$: the product of $K$ is the product of $G$ restricted to $K$, so restricting it further to $H$ gives the product of $G$ restricted to $H$, under which $H$ is a group. Conversely, if $H \le K$ and $K \le G$, then $H \le G$, for the same reason. So $\le$ is transitive, and for subgroups of one group it agrees with inclusion.
- The operation must be the one of $G$. A subset of $G$ that is a group under some other operation is not a subgroup ([[grp.foundations.false-group-inside-is-subgroup]]).

<!-- unit: kind=theorem id=grp.foundations.subgroup-identity check=attacked -->
**Lemma (a subgroup has the identity and the inverses of the group).** Let $H \subseteq G$ be closed under the product, and suppose that $H$ is a group under the restricted product, with identity $f$. Then $f = e$, and for each $h \in H$ the inverse of $h$ in $H$ is $h^{-1}$, its inverse in $G$.

The hypothesis that $G$ is a group, and not only a monoid, is needed: [[grp.foundations.false-group-needs-ambient-identity]].

<!-- unit: kind=theorem id=grp.foundations.subgroup-tests check=attacked -->
**Theorem (the subgroup tests).** For a subset $H$ of $G$ the following are equivalent.

1. $H \le G$.
2. $e \in H$; and $ab \in H$ and $a^{-1} \in H$ for all $a, b \in H$.
3. $H \ne \emptyset$; and $ab \in H$ and $a^{-1} \in H$ for all $a, b \in H$.
4. $H \ne \emptyset$; and $a b^{-1} \in H$ for all $a, b \in H$.

Statement 4 with $a^{-1} b$ in place of $a b^{-1}$ is also equivalent; the proof is the same with the factors in the other order. The condition $H \ne \emptyset$ cannot be dropped from 3 or 4: the empty set satisfies the rest of each vacuously (Exercise 8).

<!-- unit: kind=theorem id=grp.foundations.finite-subgroup-test check=attacked -->
**Theorem (the finite subgroup test).** Let $H$ be a non-empty finite subset of $G$ with $ab \in H$ for all $a, b \in H$. Then $H \le G$.

More generally, the same conclusion holds for a non-empty subset $H$, finite or not, that is closed under the product and in which every element has finite order; Proof A below proves this form. Neither finiteness, in the first form, nor finite order, in the general form, can simply be dropped ([[grp.foundations.false-closed-subset-is-subgroup]] gives witnesses), and a witness must have both features: a non-empty closed subset that is not a subgroup is infinite and contains an element of infinite order. Nor can non-emptiness be dropped, since the empty set is closed under the product and is not a subgroup.

<!-- unit: kind=theorem id=grp.foundations.powers-form-a-subgroup check=attacked -->
**Theorem (the powers of an element form a subgroup).** Let $a \in G$ and let

$$\langle a \rangle = \lbrace a^k : k \in \mathbb{Z} \rbrace$$

be the set of its powers.

1. $\langle a \rangle$ is a subgroup of $G$, and it is abelian.
2. Every subgroup of $G$ that contains $a$ contains $\langle a \rangle$. So $\langle a \rangle$ is the smallest subgroup of $G$ containing $a$.
3. The listing $a^k$, $k \in \mathbb{Z}$, repeats elements exactly when $a$ has finite order. If $|a| = n$ is finite, $\langle a \rangle$ has exactly $n$ elements, $e, a, \dots, a^{n-1}$; if $a$ has infinite order, $\langle a \rangle$ is infinite. In both cases $|\langle a \rangle| = |a|$.
4. For every integer $m$, $\langle a^m \rangle \le \langle a \rangle$; in particular $\langle a^2 \rangle \le \langle a \rangle$.

$\langle a \rangle$ is the *cyclic subgroup generated by $a$*. Lesson [[lesson.grp.foundations.order-of-power]] described the sets $\langle a^k \rangle$ before they were known to be subgroups ([[grp.foundations.powers-of-a-power]]); by statement 1 each of them is one. Groups that equal $\langle a \rangle$ for some $a$ are the cyclic groups of [[grp.foundations.cyclic-group]].

<!-- unit: kind=theorem id=grp.foundations.intersection-of-subgroups check=attacked -->
**Theorem (intersections of subgroups).** Let $(H_i)_{i \in I}$ be a non-empty family of subgroups of $G$, finite or infinite. Then $\bigcap_{i \in I} H_i$ is a subgroup of $G$.

Consequently, for every subset $S$ of $G$ there is a smallest subgroup containing $S$: the intersection of all subgroups of $G$ that contain $S$ (the family is not empty, since $G$ is in it). It is the subgroup generated by $S$, [[grp.foundations.generated-subgroup]], the subject of [[lesson.grp.foundations.generated-subgroup]]. For $S$ with the one element $a$, it is $\langle a \rangle$, by statement 2 of [[grp.foundations.powers-form-a-subgroup]].

<!-- unit: kind=theorem id=grp.foundations.union-of-two-subgroups check=attacked -->
**Theorem (unions of two subgroups).** Let $H, K \le G$. Then $H \cup K$ is a subgroup of $G$ if and only if $H \subseteq K$ or $K \subseteq H$.

Consequently no group is the union of two proper subgroups.

Three subgroups behave differently: [[grp.foundations.false-never-union-of-three]].

<!-- unit: kind=theorem id=grp.foundations.subgroups-of-z check=attacked -->
**Theorem (the subgroups of the integers).** For an integer $n$ write $n\mathbb{Z} = \lbrace nk : k \in \mathbb{Z} \rbrace$.

1. For every integer $n$, $n\mathbb{Z}$ is a subgroup of $(\mathbb{Z}, +)$, and $n\mathbb{Z} = (-n)\mathbb{Z}$.
2. Every subgroup $H$ of $(\mathbb{Z}, +)$ equals $n\mathbb{Z}$ for exactly one integer $n \ge 0$: $n = 0$ if $H = \lbrace 0 \rbrace$, and otherwise $n$ is the least positive element of $H$.

So the subgroups of $\mathbb{Z}$ are $\lbrace 0 \rbrace = 0\mathbb{Z}$, $\mathbb{Z} = 1\mathbb{Z}$, $2\mathbb{Z}$, $3\mathbb{Z}$, and so on, each listed once. The same is false for the rationals: [[grp.foundations.false-subgroups-of-q-are-multiples]].

<!-- unit: kind=theorem id=grp.foundations.union-of-chain check=attacked -->
**Theorem (unions of chains).** Let $(H_i)_{i \in I}$ be a non-empty family of subgroups of $G$ that is a *chain*: for all $i, j \in I$, $H_i \subseteq H_j$ or $H_j \subseteq H_i$. Then $\bigcup_{i \in I} H_i$ is a subgroup of $G$. In particular, if $H_1 \subseteq H_2 \subseteq H_3 \subseteq \cdots$ are subgroups of $G$, their union is a subgroup.

Without the chain condition the union need not be a subgroup ([[grp.foundations.false-union-of-subgroups]]). A version with no surrounding group, in which the groups $G_1 \le G_2 \le \cdots$ are given one inside the next and the union is to be made into a group, is Exercise 16.

## Proofs

<!-- unit: kind=proof id=grp.foundations.subgroup-identity.proof-idempotent-is-identity of=grp.foundations.subgroup-identity check=attacked -->
**Proof that a subgroup has the identity and the inverses of the group.**

*Idea.* The identity $f$ of $H$ satisfies $ff = f$. In $G$ the element $f$ has an inverse, and cancelling one factor $f$ leaves $f = e$.

Since $f$ is the identity of $H$ and $f \in H$, we have $ff = f$, where the product is that of $G$, because the operation of $H$ is the restriction of the operation of $G$. Also $fe = f$ in $G$. So $ff = fe$, and cancelling $f$ on the left in the group $G$ ([[grp.foundations.cancellation]]) gives $f = e$.

Let $h \in H$ and let $h'$ be its inverse in $H$, so that $h h' = f$ and $h' h = f$. Since $f = e$, these say $h h' = e = h' h$ in $G$. So $h'$ is an inverse of $h$ in $G$. An element of a group has only one inverse ([[grp.foundations.identity-and-inverse-unique]]), so $h' = h^{-1}$. $\blacksquare$

*Uses.* [[grp.foundations.cancellation]], [[grp.foundations.identity-and-inverse-unique]].
*Packaging.* Direct.

The cancellation needs $f$ to have an inverse in the surrounding structure. Inside a monoid it may have none, and then the lemma fails ([[grp.foundations.false-group-needs-ambient-identity]]). Any element of $H$ would serve in place of $f$: from $fh = h = eh$, cancelling $h$ on the right gives $f = e$ as well. That is the same idea, cancellation in $G$, applied to another equation.

<!-- unit: kind=proof id=grp.foundations.subgroup-tests.proof-tests-are-equivalent of=grp.foundations.subgroup-tests check=attacked -->
**Proof of the subgroup tests.**

*Idea.* Statements 2 and 3 are the definition with what the lemma gives written out. From closure under $(a, b) \mapsto a b^{-1}$ alone, the identity, the inverses and the products come back one after another: $e = a a^{-1}$, then $b^{-1} = e b^{-1}$, then $ab = a (b^{-1})^{-1}$.

*1 implies 2.* Let $H \le G$. By definition $H$ is closed under the product. By [[grp.foundations.subgroup-identity]], the identity of $H$ is $e$, so $e \in H$, and the inverse in $H$ of each $a \in H$ is $a^{-1}$, so $a^{-1} \in H$.

*2 implies 3.* $e \in H$, so $H \ne \emptyset$.

*3 implies 4.* Let $a, b \in H$. Then $b^{-1} \in H$ by closure under inverses, and $a b^{-1} \in H$ by closure under the product.

*4 implies 2.* Since $H \ne \emptyset$, choose $a \in H$. Applying the hypothesis to the pair $a, a$ gives $e = a a^{-1} \in H$. Now let $b \in H$; applying the hypothesis to the pair $e, b$ gives $b^{-1} = e b^{-1} \in H$. Finally let $a, b \in H$. Then $b^{-1} \in H$, as just shown, and applying the hypothesis to the pair $a, b^{-1}$ gives $a (b^{-1})^{-1} \in H$. Since $b b^{-1} = e = b^{-1} b$, the element $b$ is an inverse of $b^{-1}$, and inverses are unique ([[grp.foundations.identity-and-inverse-unique]]), so $(b^{-1})^{-1} = b$ and $ab \in H$.

*2 implies 1.* $H$ is closed under the product, so the product restricts to an operation on $H$. Associativity is an equation that holds for all elements of $G$, so it holds for all elements of $H$ ([[grp.foundations.closed-subset]]). The element $e$ lies in $H$ and satisfies $ea = a = ae$ for every $a \in H$, so it is an identity of $H$. Each $a \in H$ has $a^{-1} \in H$ with $a a^{-1} = e = a^{-1} a$, so it has an inverse in $H$. So $H$ is a group under the restricted product, that is, $H \le G$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup-identity]], [[grp.foundations.identity-and-inverse-unique]], [[grp.foundations.closed-subset]].
*Packaging.* A cycle of implications, each direct.

<!-- unit: kind=proof id=grp.foundations.finite-subgroup-test.proof-inverse-is-a-power of=grp.foundations.finite-subgroup-test check=attacked -->
**Proof A of the finite subgroup test: the inverse is a positive power.**

*Idea.* Every positive power of an element of $H$ lies in $H$. If $a$ has order $n$, then $a^{-1} = a^{n-1}$, so the inverse is a positive power, or is $e = a^n$ itself.

Let $a \in H$. By induction on $k \ge 1$, $a^k \in H$: $a^1 = a$, and if $a^k \in H$ then $a^{k+1} = a^k a \in H$ by closure.

*$a$ has finite order.* If every element of $H$ has finite order, as in the general form of the theorem, there is nothing to show. If $H$ is finite, the powers $a, a^2, a^3, \dots$ all lie in the finite set $H$, so two of them coincide: $a^i = a^j$ with $1 \le i < j$. Then $a^i e = a^i a^{j-i}$, and cancelling $a^i$ gives $a^{j-i} = e$ with $j - i \ge 1$. So $a$ has finite order; call it $n$, so $n \ge 1$ and $a^n = e$ ([[grp.foundations.order-of-element]]).

*$e$ and $a^{-1}$ lie in $H$.* First, $e = a^n$ with $n \ge 1$, so $e \in H$. Next, if $n = 1$ then $a = e$ and $a^{-1} = e \in H$. If $n \ge 2$ then $a^{n-1}$ is a positive power of $a$, so it lies in $H$, and $a \cdot a^{n-1} = a^n = e = a^{n-1} \cdot a$; by uniqueness of inverses, $a^{-1} = a^{n-1} \in H$.

So $H$ is non-empty and closed under the product and under inverses, and $H \le G$ by statement 3 of [[grp.foundations.subgroup-tests]]. $\blacksquare$

*Uses.* [[grp.foundations.laws-of-exponents]], [[grp.foundations.cancellation]], [[grp.foundations.order-of-element]], [[grp.foundations.identity-and-inverse-unique]], [[grp.foundations.subgroup-tests]].
*Packaging.* Direct, with an induction on the exponent and a pigeonhole on the powers ([[tech.pigeonhole-on-powers]]).

<!-- unit: kind=proof id=grp.foundations.finite-subgroup-test.proof-translation-injective-on-subset of=grp.foundations.finite-subgroup-test check=attacked -->
**Proof B of the finite subgroup test: left multiplication permutes $H$.**

*Idea.* Multiplying every element of $H$ on the left by a fixed $a \in H$ maps the finite set $H$ into itself without collisions, so it is onto. Then $a$ itself, and $e$ too once it is known to lie in $H$, are values of the map.

Fix $a \in H$ and define $\lambda : H \to H$ by $\lambda(x) = ax$. The values lie in $H$ because $H$ is closed under the product. The map $x \mapsto ax$ is injective on all of $G$ ([[grp.foundations.translations-are-bijections]]), so $\lambda$ is injective. An injective map from a finite set to itself is surjective, since its image has as many elements as the set ([[tech.compare-sizes-to-force-equality]]). So $\lambda$ is onto $H$.

*$e \in H$.* The element $a$ lies in $H$, so $a = \lambda(x) = ax$ for some $x \in H$. Then $ax = ae$, and cancelling $a$ gives $x = e$. So $e \in H$.

*$a^{-1} \in H$.* Now $e \in H$, so $e = \lambda(y) = ay$ for some $y \in H$. Multiplying $ay = e$ on the left by $a^{-1}$ gives $y = a^{-1}$. So $a^{-1} \in H$.

The element $a \in H$ was arbitrary, so $H$ is closed under inverses, and $H \le G$ by statement 3 of [[grp.foundations.subgroup-tests]]. $\blacksquare$

*Uses.* [[grp.foundations.translations-are-bijections]], [[grp.foundations.cancellation]], [[grp.foundations.subgroup-tests]].
*Packaging.* Direct; a counting argument on a finite set.

**Comparing the two proofs.** Proof A uses finiteness only through the powers of one element at a time: it needs every element of $H$ to have finite order, and nothing about the size of $H$. So it proves the general form of the theorem, for instance that a non-empty set of roots of unity closed under multiplication is a subgroup of the non-zero complex numbers, however many elements it has. Proof B uses the size of $H$ as a whole: it needs $H$ finite, but it says more about one element, that $aH = H$ for every $a \in H$. That is the first step of the counting with cosets that leads to Lagrange's theorem ([[grp.cosets.lagrange]]). With small changes both arguments run in a finite monoid in which cancellation holds, and there they show that such a monoid is a group: Proof B corresponds to [[grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto]] and Proof A to [[grp.foundations.finite-cancellative-monoid.proof-powers-repeat]].

<!-- unit: kind=proof id=grp.foundations.powers-form-a-subgroup.proof-exponent-laws of=grp.foundations.powers-form-a-subgroup check=attacked -->
**Proof that the powers of an element form a subgroup.**

*Idea.* The laws of exponents turn products and inverses of powers of $a$ into sums and negatives of exponents, and the integers are closed under both.

*Statement 1.* $\langle a \rangle$ contains $a^0 = e$, so it is not empty. For $a^j, a^k \in \langle a \rangle$, the laws of exponents give $a^j (a^k)^{-1} = a^j a^{-k} = a^{j-k} \in \langle a \rangle$. By statement 4 of [[grp.foundations.subgroup-tests]], $\langle a \rangle \le G$. It is abelian because $a^j a^k = a^{j+k} = a^{k+j} = a^k a^j$.

*Statement 2.* Let $K \le G$ with $a \in K$. By induction, $a^k \in K$ for every $k \ge 1$: $a^1 = a$, and $a^{k+1} = a^k a$ is a product of two elements of $K$. Also $a^0 = e \in K$ by statement 2 of [[grp.foundations.subgroup-tests]], and for $k \ge 1$, $a^{-k} = (a^k)^{-1} \in K$ because $K$ is closed under inverses. So $\langle a \rangle \subseteq K$. Since $\langle a \rangle$ is itself a subgroup containing $a$, it is the smallest.

*Statement 3.* This is [[grp.foundations.distinct-powers]]: if $|a| = n$ is finite, then $a^i = a^j$ exactly when $n$ divides $i - j$, so $e, a, \dots, a^{n-1}$ are $n$ different elements and every power equals one of them, while $a^0 = a^n$ is a repetition; if $a$ has infinite order, the powers are pairwise different.

*Statement 4.* $\langle a^m \rangle$ is a subgroup of $G$ by statement 1 applied to $a^m$. Each of its elements is $(a^m)^k = a^{mk}$, a power of $a$, so $\langle a^m \rangle \subseteq \langle a \rangle$. Two subgroups of $G$, one inside the other, are a subgroup and a subgroup of it (the remark on subgroups of subgroups under [[grp.foundations.subgroup]]). $\blacksquare$

*Uses.* [[grp.foundations.laws-of-exponents]], [[grp.foundations.subgroup-tests]], [[grp.foundations.distinct-powers]], [[grp.foundations.subgroup]].
*Packaging.* Direct; statement 2 by induction on the exponent.

<!-- unit: kind=proof id=grp.foundations.intersection-of-subgroups.proof-test-in-each-member of=grp.foundations.intersection-of-subgroups check=attacked -->
**Proof that an intersection of subgroups is a subgroup.**

*Idea.* The one-step test is a condition on pairs of elements. A pair in the intersection is a pair in every member, and every member passes the test.

Write $D = \bigcap_{i \in I} H_i$. Each $H_i$ is a subgroup, so $e \in H_i$ for every $i$ ([[grp.foundations.subgroup-tests]], statement 2), and $e \in D$; here the family must be non-empty for $D$ to be defined as a subset of $G$. Let $a, b \in D$. For each $i \in I$, both $a$ and $b$ lie in $H_i$, so $a b^{-1} \in H_i$ by statement 4 of the tests. So $a b^{-1}$ lies in every $H_i$, that is, in $D$. By statement 4 of the tests, $D \le G$.

For the consequence: let $S \subseteq G$ and let $D_S$ be the intersection of all subgroups of $G$ containing $S$; the family contains $G$, so it is not empty. $D_S$ is a subgroup by the first part, it contains $S$ because every member does, and it lies inside every subgroup containing $S$ because it is the intersection of all of them. $\blacksquare$

*Uses.* [[grp.foundations.subgroup-tests]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.foundations.union-of-two-subgroups.proof-pick-one-from-each-difference of=grp.foundations.union-of-two-subgroups check=attacked -->
**Proof of the theorem on unions of two subgroups.**

*Idea.* If neither subgroup contains the other, take $h$ in $H$ but not in $K$, and $k$ in $K$ but not in $H$. The product $hk$ cannot lie in $H$, since then $k$ would, and cannot lie in $K$, since then $h$ would.

*If.* If $H \subseteq K$ then $H \cup K = K$, a subgroup; if $K \subseteq H$ then $H \cup K = H$.

*Only if.* Suppose that neither $H \subseteq K$ nor $K \subseteq H$. Then there are $h \in H$ with $h \notin K$, and $k \in K$ with $k \notin H$. Both lie in $H \cup K$. If $H \cup K$ were a subgroup, $hk$ would lie in $H \cup K$, so in $H$ or in $K$.

- If $hk \in H$, then $k = h^{-1}(hk)$ is a product of two elements of $H$, so $k \in H$, which is false.
- If $hk \in K$, then $h = (hk) k^{-1}$ is a product of two elements of $K$, so $h \in K$, which is false.

So $H \cup K$ is not a subgroup.

*The consequence.* Suppose $G = H \cup K$ with $H$ and $K$ proper subgroups. Then $H \cup K$ is a subgroup, namely $G$, so by what was proved $H \subseteq K$ or $K \subseteq H$. In the first case $G = H \cup K = K$, and in the second $G = H$; either way one of them is not proper, a contradiction. $\blacksquare$

*Uses.* [[grp.foundations.subgroup-tests]] (closure under products and inverses).
*Packaging.* The "only if" is a contrapositive: from "neither contains the other" to "the union is not closed". The consequence is by contradiction.

The same idea can be packaged directly: if $H \cup K$ is a subgroup and $K \not\subseteq H$, fix $k \in K$ outside $H$; for each $h \in H$ the product $hk$ lies in $H \cup K$ but not in $H$, so it lies in $K$, and $h = (hk)k^{-1} \in K$. So $H \subseteq K$. Exercise 14 gives the consequence a second proof, by another route: an element outside a proper subgroup multiplies everything into the complement.

<!-- unit: kind=proof id=grp.foundations.subgroups-of-z.proof-least-positive-element of=grp.foundations.subgroups-of-z check=attacked -->
**Proof A of the theorem on the subgroups of $\mathbb{Z}$: divide by the least positive member.**

*Idea.* A non-zero subgroup $H$ of $\mathbb{Z}$ has a least positive element $n$. Divide any member $m$ by $n$: the remainder $m - qn$ is again a member, non-negative and smaller than $n$, so it is $0$.

*Statement 1.* $0 = n \cdot 0 \in n\mathbb{Z}$, and for $nk, nl \in n\mathbb{Z}$, the difference $nk - nl = n(k - l)$ lies in $n\mathbb{Z}$. In additive notation the one-step test asks for $a - b \in H$, so $n\mathbb{Z} \le \mathbb{Z}$ by statement 4 of [[grp.foundations.subgroup-tests]]. Also $nk = (-n)(-k)$, so $n\mathbb{Z} \subseteq (-n)\mathbb{Z}$, and with $-n$ in place of $n$ the reverse inclusion holds; so $n\mathbb{Z} = (-n)\mathbb{Z}$.

*Statement 2, existence.* Let $H \le \mathbb{Z}$. If $H = \lbrace 0 \rbrace$, then $H = 0\mathbb{Z}$. Otherwise $H$ has an element $m \ne 0$, and $-m \in H$ as well, so $H$ has a positive element. Let $n$ be the least positive element of $H$.

- $n\mathbb{Z} \subseteq H$. By induction on $k \ge 0$, $nk \in H$: $n \cdot 0 = 0 \in H$, and $n(k+1) = nk + n$ is a sum of two members. For $k < 0$, $nk = -(n(-k))$ is the negative of a member. So every multiple of $n$ lies in $H$.
- $H \subseteq n\mathbb{Z}$. Let $m \in H$. Division with remainder gives integers $q$ and $r$ with $m = qn + r$ and $0 \le r < n$. Now $qn \in H$ by the previous point, so $r = m - qn \in H$. If $r$ were positive it would be a positive element of $H$ smaller than $n$, against the choice of $n$. So $r = 0$ and $m = qn \in n\mathbb{Z}$.

*Statement 2, uniqueness.* For $n \ge 1$, the positive elements of $n\mathbb{Z}$ are $n, 2n, 3n, \dots$, so the least of them is $n$; and $0\mathbb{Z} = \lbrace 0 \rbrace$ has no positive element. So $n \ge 0$ can be read off from $n\mathbb{Z}$: it is $0$ if the subgroup is $\lbrace 0 \rbrace$, and its least positive element otherwise. Two values of $n \ge 0$ with the same $n\mathbb{Z}$ are therefore equal. $\blacksquare$

*Uses.* [[grp.foundations.subgroup-tests]]; division with remainder in $\mathbb{Z}$.
*Packaging.* Direct, with a least element ([[tech.take-least-exponent-and-divide]]); the step $r = 0$ is by contradiction with minimality.

<!-- unit: kind=proof id=grp.foundations.subgroups-of-z.proof-gcd-of-the-members of=grp.foundations.subgroups-of-z check=attacked -->
**Proof B of statement 2: the greatest common divisor of finitely many members is a member.**

*Idea.* A subgroup of $\mathbb{Z}$ contains every integer combination $c_1 m_1 + \dots + c_k m_k$ of its members, so by Bézout's identity it contains the greatest common divisor of any finitely many of them. A list whose greatest common divisor is as small as possible gives a member dividing all the others.

Bézout's identity, taken as known from arithmetic: for integers $m_1, \dots, m_k$, not all $0$, their greatest common divisor $\gcd(m_1, \dots, m_k)$ equals $c_1 m_1 + \dots + c_k m_k$ for some integers $c_1, \dots, c_k$.

Let $H \le \mathbb{Z}$ with $H \ne \lbrace 0 \rbrace$; the case $H = \lbrace 0 \rbrace$ is as in Proof A, and so is statement 1.

*Integer combinations of members are members.* For $m \in H$ and an integer $c$, $cm \in H$: for $c \ge 0$ by induction on $c$, as in Proof A, and for $c < 0$ as the negative of $(-c)m$. A sum of members is a member. So every integer combination of members is a member.

*A smallest greatest common divisor.* Consider all finite lists $m_1, \dots, m_k$ of non-zero elements of $H$, with $k \ge 1$; there is at least one, since $H \ne \lbrace 0 \rbrace$. Each list has a greatest common divisor, a positive integer. Choose a list whose greatest common divisor $g$ is as small as possible. By Bézout's identity and the previous paragraph, $g \in H$.

*$g$ divides every member.* Let $m \in H$. If $m = 0$, then $g$ divides $m$. If $m \ne 0$, the list $m_1, \dots, m_k, m$ is also a list of non-zero members, so its greatest common divisor $g'$ satisfies $g' \ge g$ by the choice of $g$. But $g'$ divides $m_1, \dots, m_k$, so it divides $g$, and so $g' \le g$. Hence $g' = g$, and $g = g'$ divides $m$.

So $H \subseteq g\mathbb{Z}$, and $g\mathbb{Z} \subseteq H$ because $g \in H$. So $H = g\mathbb{Z}$ with $g \ge 1$. Uniqueness is as in Proof A. $\blacksquare$

*Uses.* [[grp.foundations.subgroup-tests]]; Bézout's identity.
*Packaging.* Direct, with an extremal choice (a list of least greatest common divisor).

**Comparing the two proofs.** Proof A needs only division with remainder; Proof B needs Bézout's identity, whose usual proof is Proof A applied to the set of integer combinations of $m_1, \dots, m_k$. So at bottom both rest on the least element of a set of positive integers, and they are less different than they look. What Proof B shows that Proof A hides is how the generator is reached: as an integer combination of finitely many members. That form gives $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$ at once (Exercise 5). Proof A is the one that generalises to other settings: the same division by the least positive exponent finds the order of an element ([[grp.foundations.order-of-element.proof-divide-by-the-least-exponent]]) and the subgroups of every cyclic group ([[grp.foundations.subgroups-of-cyclic]]). Neither proof works in $\mathbb{Q}$, where a subgroup can have positive elements and no least one, nor a member of which all the others are integer multiples ([[grp.foundations.false-subgroups-of-q-are-multiples]]).

<!-- unit: kind=proof id=grp.foundations.union-of-chain.proof-two-elements-in-one-member of=grp.foundations.union-of-chain check=attacked -->
**Proof that the union of a chain of subgroups is a subgroup.**

*Idea.* Any two elements of the union lie in two members of the chain, and one of those two members contains the other; so both elements lie in a single member, where the test can be run.

Write $U = \bigcup_{i \in I} H_i$. The family is non-empty, so some $H_i$ exists, and $e \in H_i \subseteq U$. Let $a, b \in U$, say $a \in H_i$ and $b \in H_j$. Since the family is a chain, $H_i \subseteq H_j$ or $H_j \subseteq H_i$; let $H_k$ be the larger of the two. Then $a, b \in H_k$, so $a b^{-1} \in H_k \subseteq U$ by statement 4 of [[grp.foundations.subgroup-tests]]. By the same statement, $U \le G$. A sequence $H_1 \subseteq H_2 \subseteq \cdots$ is a chain, since for $i \le j$ the inclusions $H_i \subseteq H_{i+1} \subseteq \cdots \subseteq H_j$ give $H_i \subseteq H_j$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup-tests]].
*Packaging.* Direct.

The chain condition is used once, to put two elements in one member. A union of finitely many subgroups is a subgroup when one of them contains all the others, and by [[grp.foundations.union-of-two-subgroups]] that is the only way for two of them; for three it is not ([[grp.foundations.false-never-union-of-three]]).

## Examples and false neighbours

All but the last of the false statements at the end of this section are the main theorems with one hypothesis dropped, or with the surrounding structure changed. Dropping $H \ne \emptyset$ from the tests: Exercise 8. Dropping finiteness from the finite subgroup test: [[grp.foundations.false-closed-subset-is-subgroup]]. Dropping "the operation of $G$" from the definition: [[grp.foundations.false-group-inside-is-subgroup]]. Dropping "$G$ is a group" from the lemma on the identity: [[grp.foundations.false-group-needs-ambient-identity]]. Dropping the chain condition: [[grp.foundations.false-union-of-subgroups]]. Replacing two subgroups by three: [[grp.foundations.false-never-union-of-three]]. Replacing $\mathbb{Z}$ by $\mathbb{Q}$: [[grp.foundations.false-subgroups-of-q-are-multiples]]. The theorem on intersections has two hypotheses. Dropping that the family is non-empty leaves the intersection undefined as a subset of $G$; with the convention that the intersection of an empty family is $G$, the theorem holds for the empty family too. Dropping that the members are subgroups gives nothing, since a family with one member is its own intersection; but the same argument shows that an intersection of subsets closed under the product is again closed under the product. The last false statement, on squares, is a natural set that looks like a subgroup.

<!-- unit: kind=example id=grp.foundations.eg-subgroups-of-numbers-and-matrices check=attacked -->
**Example (subgroups among numbers and matrices).** In each line the smaller set is a subgroup of the larger, by the test named.

- *The two extremes.* In every group $G$: $\lbrace e \rbrace \le G$ and $G \le G$. Statement 2 of [[grp.foundations.subgroup-tests]] holds for both at once.
- *Under addition.* $n\mathbb{Z} \le \mathbb{Z} \le \mathbb{Q} \le \mathbb{R} \le \mathbb{C}$. For the last three inclusions, the sum and the negative of integers, of rationals, of reals are again integers, rationals, reals, and $0$ belongs to each.
- *Positive reals.* $\mathbb{R}_{>0} = \lbrace x \in \mathbb{R} : x > 0 \rbrace \le \mathbb{R}^{\ast}$, the non-zero reals under multiplication: if $x, y > 0$ then $x y^{-1} = x / y > 0$, and $1 > 0$. The negative reals are not a subgroup: $(-1)(-1) = 1$ is not negative, so they are not closed, and they do not contain $1$.
- *Signs and roots of unity.* $\lbrace 1, -1 \rbrace \le \mathbb{Q}^{\ast} \le \mathbb{R}^{\ast} \le \mathbb{C}^{\ast}$. In $\mathbb{C}^{\ast}$ the unit circle $\lbrace z : |z| = 1 \rbrace$ is a subgroup, since $|z w^{-1}| = |z| / |w| = 1$; inside it, for each $n \ge 1$, the $n$-th roots of unity $\mu_n = \lbrace z : z^n = 1 \rbrace$ form a subgroup, since $(z w^{-1})^n = z^n (w^n)^{-1} = 1$, using that $\mathbb{C}^{\ast}$ is commutative ([[grp.zoo.circle]]).
- *Matrices.* $GL_n(\mathbb{R}) \le GL_n(\mathbb{C})$ ([[grp.foundations.eg-invertible-matrices]]): a real matrix $B$ with $\det B \ne 0$ has inverse $(\det B)^{-1} \operatorname{adj} B$, whose entries are real, so for real invertible $A$ and $B$ the product $A B^{-1}$ is real and invertible. The *special linear group* $SL_n(\mathbb{R}) = \lbrace A : \det A = 1 \rbrace$ is a subgroup of $GL_n(\mathbb{R})$, because $\det(A B^{-1}) = \det A / \det B = 1$. The matrices of determinant $2$ are not: $\det(AB) = 4$ for two of them, and the identity matrix has determinant $1$.
- *Non-examples in $\mathbb{Z}$.* The odd integers: $1 + 1 = 2$ is even, and $0$ is not odd. The natural numbers $0, 1, 2, \dots$: closed under addition, with $0$, but $-1$ is missing.

<!-- unit: kind=example id=grp.foundations.eg-subgroups-of-small-groups check=attacked,script -->
**Example (every subgroup of three small groups).**

*$\mathbb{Z}/6$, the residues modulo $6$ under addition* ([[grp.foundations.eg-residues-under-addition]]). Four subgroups: $\lbrace 0 \rbrace$, $\lbrace 0, 3 \rbrace$, $\lbrace 0, 2, 4 \rbrace$ and $\mathbb{Z}/6$. Each is closed under addition and contains the negatives of its elements. There are no others. A subgroup contains all multiples of each of its elements (statement 2 of [[grp.foundations.powers-form-a-subgroup]], in additive notation). The multiples of $1$ or of $5$ are all six residues; those of $2$ or of $4$ are $0, 2, 4$; those of $3$ are $0, 3$. A subgroup containing $3$ and one of $2, 4$ contains $3 - 2 = 1$ or $3 - 4 = 5$, and so everything.

*$V_4$, the four-group* ([[grp.zoo.v4]]), with elements $e, a, b, c$, where each of $a, b, c$ squares to $e$ and the product of any two of them is the third. Five subgroups: $\lbrace e \rbrace$, $\lbrace e, a \rbrace$, $\lbrace e, b \rbrace$, $\lbrace e, c \rbrace$ and $V_4$. A subgroup containing two of $a, b, c$ contains their product, the third, so it is $V_4$.

*$S_3$* ([[grp.zoo.s3]]). Six subgroups: $\lbrace e \rbrace$; the three subgroups $\lbrace e, (1\,2) \rbrace$, $\lbrace e, (1\,3) \rbrace$, $\lbrace e, (2\,3) \rbrace$; the subgroup $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ of rotations of a triangle; and $S_3$. There are no others. A subgroup containing two different transpositions contains their product, a $3$-cycle; for instance $(1\,2)(1\,3) = (1\,3\,2)$. A subgroup containing a $3$-cycle $c$ contains $e, c, c^2$, and if it also contains a transposition $t$, it contains $ct$ and $c^2 t$, which are the other two transpositions; so it is $S_3$. So a subgroup other than $S_3$ either has no $3$-cycle and at most one transposition, or has the two $3$-cycles and no transposition.

The number of subgroups is not the number of elements in $\mathbb{Z}/6$ ($4$ against $6$) or in $V_4$ ($5$ against $4$); in $S_3$ both are $6$. And two subgroups of the same size need not be the same subgroup.

<!-- unit: kind=example id=grp.foundations.eg-powers-of-a-sixth-root-of-unity check=attacked,script -->
**Example (the powers of a root of unity).** Let $\omega = \cos(2\pi/6) + i \sin(2\pi/6)$, a complex number with $\omega^6 = 1$ and $\omega^k \ne 1$ for $1 \le k \le 5$; so $|\omega| = 6$ in $\mathbb{C}^{\ast}$. By [[grp.foundations.powers-form-a-subgroup]], $\langle \omega \rangle = \lbrace 1, \omega, \omega^2, \omega^3, \omega^4, \omega^5 \rbrace$, six elements, although the listing $\omega^k$, $k \in \mathbb{Z}$, names each of them infinitely often: $\omega^{k} = \omega^{k+6}$. Its subgroups of powers are

$$\langle \omega^2 \rangle = \langle \omega^4 \rangle = \lbrace 1, \omega^2, \omega^4 \rbrace, \qquad \langle \omega^3 \rangle = \lbrace 1, -1 \rbrace, \qquad \langle \omega^5 \rangle = \langle \omega \rangle, \qquad \langle \omega^0 \rangle = \lbrace 1 \rbrace ,$$

with $\omega^3 = -1$. So $\langle \omega^2 \rangle$ is a proper subgroup of $\langle \omega \rangle$, while for $\eta = \omega^2$, of order $3$, $\langle \eta^2 \rangle = \langle \omega^4 \rangle = \langle \eta \rangle$: squaring loses nothing when the order is odd, as [[grp.foundations.powers-of-a-power]] predicts. In $\mathbb{Q}^{\ast}$, by contrast, $\langle 2 \rangle = \lbrace 2^k : k \in \mathbb{Z} \rbrace = \lbrace \dots, \tfrac14, \tfrac12, 1, 2, 4, \dots \rbrace$ is infinite, and $\langle 4 \rangle$ is a proper subgroup of it, as $2 \notin \langle 4 \rangle$.

<!-- unit: kind=example id=grp.foundations.eg-finite-groups-of-matrices check=attacked,script -->
**Example (finite groups of matrices: the symmetries of a square and $Q_8$).** The finite subgroup test turns a closure computation into a proof that a set of matrices is a group.

*The symmetries of a square.* Let $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, the quarter turn, and $S = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$, the reflection in the horizontal axis. The eight matrices $R^k$ and $R^k S$, $0 \le k \le 3$, are different, and the product of any two of them is again one of them; the relations behind this are $R^4 = I$, $S^2 = I$ and $S R = R^{-1} S$. They form a non-empty finite subset of $GL_2(\mathbb{R})$ closed under multiplication, so by [[grp.foundations.finite-subgroup-test]] they form a subgroup of $GL_2(\mathbb{R})$, with no need to check inverses separately. Each of the eight is an isometry of the plane, so they also form a subgroup of the group of isometries of the plane ([[grp.zoo.euclidean-plane]]): the symmetries of the square with corners $(1, 0)$, $(0, 1)$, $(-1, 0)$, $(0, -1)$, a copy of $D_4$ ([[grp.zoo.d4]]). The same reasoning, with the rotation by $2\pi/n$ in place of $R$, places $D_n$ inside the isometries of the plane ([[grp.zoo.dn]]).

*The quaternion group.* In $GL_2(\mathbb{C})$ let

$$\mathbf{i} = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}, \qquad \mathbf{j} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \qquad \mathbf{k} = \mathbf{i}\mathbf{j} = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} .$$

Then $\mathbf{i}^2 = \mathbf{j}^2 = \mathbf{k}^2 = -I$, and the eight matrices $\pm I, \pm \mathbf{i}, \pm \mathbf{j}, \pm \mathbf{k}$ are closed under multiplication: for instance $\mathbf{j}\mathbf{i} = -\mathbf{k}$, $\mathbf{j}\mathbf{k} = \mathbf{i}$, $\mathbf{k}\mathbf{i} = \mathbf{j}$. By the finite subgroup test they form a subgroup of $GL_2(\mathbb{C})$ of order $8$, a copy of $Q_8$ ([[grp.zoo.q8]]). Its elements other than $\pm I$ have order $4$, and $-I$ is its only element of order $2$.

<!-- unit: kind=example id=grp.foundations.eg-rotation-scaling-matrices check=attacked,script -->
**Example (a copy of the non-zero complex numbers among the real matrices).** For real $a, b$, not both $0$, let

$$M(a, b) = \begin{pmatrix} a & b \\ -b & a \end{pmatrix} ,$$

and let $T$ be the set of all these matrices. Since $\det M(a, b) = a^2 + b^2 > 0$, $T \subseteq GL_2(\mathbb{R})$. It is a subgroup, by the two-step test:

- $T$ is not empty: $M(1, 0) = I$.
- *Products.* Multiplying out, $M(a, b) M(c, d) = M(ac - bd,\ ad + bc)$, and the product has determinant $(a^2 + b^2)(c^2 + d^2) \ne 0$, so its two entries are not both $0$.
- *Inverses.* $M(a, b)^{-1} = M\!\left(\dfrac{a}{a^2 + b^2},\ \dfrac{-b}{a^2 + b^2}\right)$, as multiplying by $M(a, b)$ confirms.

The rule for products is the rule $(a + bi)(c + di) = (ac - bd) + (ad + bc)i$ for complex numbers, so $T$ is a copy of $\mathbb{C}^{\ast}$ inside $GL_2(\mathbb{R})$, and in particular $T$ is abelian although $GL_2(\mathbb{R})$ is not. The group axioms of $T$ were not checked one by one: sitting inside a known group, $T$ needed only the test.

<!-- unit: kind=example id=grp.foundations.eg-chain-of-roots-of-unity check=attacked -->
**Example (a union of a chain of finite subgroups).** In $\mathbb{C}^{\ast}$ let $\mu_{2^k} = \lbrace z : z^{2^k} = 1 \rbrace$ for $k \ge 0$. If $z^{2^k} = 1$ then $z^{2^{k+1}} = (z^{2^k})^2 = 1$, so

$$\mu_1 \subseteq \mu_2 \subseteq \mu_4 \subseteq \mu_8 \subseteq \cdots ,$$

a chain of subgroups, each finite. By [[grp.foundations.union-of-chain]] their union $\mu_{2^\infty} = \lbrace z : z^{2^k} = 1 \text{ for some } k \ge 0 \rbrace$ is a subgroup of $\mathbb{C}^{\ast}$. It is infinite: $\zeta_k = \cos(2\pi/2^k) + i \sin(2\pi/2^k)$ has order $2^k$, so the $\zeta_k$ are different for different $k$. Yet every element has finite order, a power of $2$. And $\mu_{2^\infty}$ is none of the $\mu_{2^k}$, because $\zeta_{k+1} \notin \mu_{2^k}$. By the general form of [[grp.foundations.finite-subgroup-test]], every non-empty subset of $\mu_{2^\infty}$ closed under multiplication is a subgroup, although such a subset may be infinite. This is the Prüfer $2$-group of [[grp.zoo.q-and-q-mod-z]].

<!-- unit: kind=false-statement id=grp.foundations.false-closed-subset-is-subgroup check=attacked -->
**False: "a non-empty subset of a group that is closed under the operation is a subgroup".**

*Why it is tempting.* It holds in every finite group ([[grp.foundations.finite-subgroup-test]]), and in the rotations of a square, the first example most people meet, closure is the only thing one checks.

*Witness.* The positive integers in $(\mathbb{Z}, +)$: a sum of positive integers is positive, but $0$ is not positive, and neither is $-1$. A multiplicative witness: $\lbrace 2^k : k \ge 0 \rbrace$ in $\mathbb{Q}^{\ast}$, which is closed under multiplication and misses $\tfrac12$.

*Every witness is infinite and contains an element of infinite order.* If every element of a non-empty closed subset has finite order, Proof A of the finite subgroup test applies word for word and the subset is a subgroup. So a witness has an element $a$ of infinite order; then $a, a^2, a^3, \dots$ lie in it and are pairwise different ([[grp.foundations.distinct-powers]]), so the witness is infinite.

*Where the argument fails.* In Proof A ([[grp.foundations.finite-subgroup-test.proof-inverse-is-a-power]]) the step "$a$ has finite order" fails: $1$ has infinite order in $\mathbb{Z}$, so no positive multiple of $1$ is $0$ and its inverse $-1$ is not a positive multiple. In Proof B ([[grp.foundations.finite-subgroup-test.proof-translation-injective-on-subset]]) the step "injective, hence onto" fails: $x \mapsto 1 + x$ maps the positive integers injectively into themselves and misses $1$.

<!-- unit: kind=false-statement id=grp.foundations.false-group-inside-is-subgroup check=attacked -->
**False: "a subset of a group that is a group under some operation is a subgroup".**

*Why it is tempting.* "A group sitting inside a group" sounds like a definition of a subgroup.

*Witness.* The positive reals $\mathbb{R}_{>0}$ are a group under multiplication and a subset of $(\mathbb{R}, +)$, but not a subgroup of $(\mathbb{R}, +)$: they do not contain $0$, and the negative of a positive real is not positive. A finite witness: for $n \ge 2$, the set $\lbrace 0, 1, \dots, n - 1 \rbrace$ of integers is a group under addition modulo $n$ ([[grp.foundations.eg-residues-under-addition]]) and a subset of $(\mathbb{Z}, +)$, but not a subgroup of it: $1 + (n - 1) = n$ is not in the set.

*Where the argument fails.* The definition of [[grp.foundations.subgroup]] asks that the subset be a group under the restriction of the operation of $G$. Under addition of reals, $\mathbb{R}_{>0}$ is closed but has no neutral element; under addition of integers, the set $\lbrace 0, \dots, n - 1 \rbrace$ is not even closed. Addition modulo $n$ is a different operation, which agrees with addition of integers only on pairs whose sum is less than $n$.

<!-- unit: kind=false-statement id=grp.foundations.false-group-needs-ambient-identity check=attacked,script -->
**False: "a subset of a monoid that is a group under the restricted operation contains the identity of the monoid".** In particular, false: "a set of residues modulo $n$ that is a group under multiplication modulo $n$ contains $1$".

*Why it is tempting.* Inside a group it is true ([[grp.foundations.subgroup-identity]]), and the residues modulo $n$ under multiplication form a monoid with identity $1$ that looks much like a group.

*Witness.* The residues $2, 4, 6, 8$ modulo $10$. Their products are

$$2 \cdot 2 = 4, \quad 2 \cdot 4 = 8, \quad 2 \cdot 6 = 2, \quad 2 \cdot 8 = 6, \quad 4 \cdot 4 = 6, \quad 4 \cdot 6 = 4, \quad 4 \cdot 8 = 2, \quad 6 \cdot 6 = 6, \quad 6 \cdot 8 = 8, \quad 8 \cdot 8 = 4 ,$$

all modulo $10$. So the set is closed; multiplication of residues is associative and commutative; $6$ is neutral, since $6x \equiv x$ for each of the four; and $2 \cdot 8 \equiv 4 \cdot 4 \equiv 6 \cdot 6 \equiv 6$ gives each element an inverse. It is a group with identity $6$, and in fact the powers $2, 4, 8, 6$ of $2$ run through all four elements. It does not contain $1$.

A second witness among matrices: the real $2 \times 2$ matrices $A_t$ with all four entries equal to $t \ne 0$. Then $A_s A_t = A_{2st}$, the matrix $A_{1/2}$ is neutral, and $A_t$ has inverse $A_{1/(4t)}$ in this set. It is a group under matrix multiplication, inside the monoid of all real $2 \times 2$ matrices, and does not contain the identity matrix; its identity $A_{1/2}$ is not invertible as a matrix.

*Where the argument fails.* The proof of [[grp.foundations.subgroup-identity]] cancels $f$ from $ff = fe$, which needs $f$ to have an inverse in the surrounding structure. Here $6 \cdot 6 \equiv 6 \cdot 1$ but $6 \not\equiv 1$: $6$ is not a unit modulo $10$, and $A_{1/2}$ has determinant $0$. The groups inside a monoid $M$ that do contain its identity are exactly the subgroups of its group of units ([[grp.foundations.units-of-a-monoid]]): each element of such a group has an inverse there, which is a two-sided inverse in $M$.

<!-- unit: kind=false-statement id=grp.foundations.false-union-of-subgroups check=attacked,script -->
**False: "the union of two subgroups is a subgroup".**

*Why it is tempting.* The intersection of two subgroups is one ([[grp.foundations.intersection-of-subgroups]]), and the union of a chain is one ([[grp.foundations.union-of-chain]]).

*Witness.* In $V_4 = \lbrace e, a, b, c \rbrace$ ([[grp.zoo.v4]]), the subgroups $\lbrace e, a \rbrace$ and $\lbrace e, b \rbrace$ have union $\lbrace e, a, b \rbrace$, which does not contain $ab = c$. In $S_3$, $\lbrace e, (1\,2) \rbrace \cup \lbrace e, (1\,3) \rbrace$ misses $(1\,2)(1\,3) = (1\,3\,2)$.

*$V_4$ is a smallest witness.* By [[grp.foundations.union-of-two-subgroups]], a witness needs two subgroups neither of which contains the other. In a group of order $1$ there is one subgroup. In a group $G$ of prime order $p$, every element $g \ne e$ has order dividing $p$ ([[grp.foundations.order-divides-group-order]]) and different from $1$, so $|g| = p$ and the $p$ powers of $g$ are all of $G$ ([[grp.foundations.distinct-powers]]); so every subgroup other than $\lbrace e \rbrace$ is $G$. So no group of order at most $3$ is a witness, and $V_4$, of order $4$, is one. The cyclic group of order $4$ is not: its subgroups $\lbrace e \rbrace \subset \lbrace e, a^2 \rbrace \subset \langle a \rangle$ form a chain.

*Where the argument fails.* For a chain, two elements of the union lie in one member. Here $a$ and $b$ lie in no common member, and their product escapes both.

<!-- unit: kind=false-statement id=grp.foundations.false-never-union-of-three check=attacked,script -->
**False: "no group is the union of three proper subgroups".**

*Why it is tempting.* It is true for two ([[grp.foundations.union-of-two-subgroups]]), and three subgroups seem no more able to cover a group than two.

*Witness.* $V_4 = \lbrace e, a \rbrace \cup \lbrace e, b \rbrace \cup \lbrace e, c \rbrace$. Larger witnesses: $Q_8 = \langle \mathbf{i} \rangle \cup \langle \mathbf{j} \rangle \cup \langle \mathbf{k} \rangle$, three subgroups of order $4$ ([[grp.zoo.q8]]); and $D_4$, with rotations $e, r, r^2, r^3$ and reflections $s, rs, r^2s, r^3s$, is the union of $\lbrace e, r, r^2, r^3 \rbrace$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$.

*Where the argument fails.* For two subgroups, $h \in H \setminus K$ and $k \in K \setminus H$ give a product $hk$ in neither $H$ nor $K$, and there is nowhere else for it to go. With a third subgroup $L$ it can go into $L$: in $V_4$, $ab = c$. Not every group is a union of three proper subgroups. A cyclic group is not a union of any proper subgroups, since a generator lies in none of them. And Exercise 15 shows that three proper subgroups covering a group all have index $2$, which rules out $S_3$, whose only subgroup with two cosets is the subgroup of rotations.

<!-- unit: kind=false-statement id=grp.foundations.false-subgroups-of-q-are-multiples check=attacked -->
**False: "every subgroup of $(\mathbb{Q}, +)$ is $r\mathbb{Z} = \lbrace rk : k \in \mathbb{Z} \rbrace$ for some rational $r \ge 0$".**

*Why it is tempting.* It is true for $\mathbb{Z}$ ([[grp.foundations.subgroups-of-z]]), and the rationals are the integers with denominators allowed.

*Witness.* $\mathbb{Q}$ itself. If $\mathbb{Q} = r\mathbb{Z}$, then $r \ne 0$ because $\mathbb{Q} \ne \lbrace 0 \rbrace$, and $r/2 \in \mathbb{Q} = r\mathbb{Z}$ gives $r/2 = rk$ for an integer $k$, so $k = \tfrac12$, which is not an integer. A proper witness: the fractions with a power of $2$ as denominator, $\lbrace m / 2^j : m \in \mathbb{Z},\ j \ge 0 \rbrace$. It is a subgroup, since $m/2^j - m'/2^{j'} = (m 2^{j'} - m' 2^{j}) / 2^{j + j'}$, and the same halving argument shows that it is not $r\mathbb{Z}$ for any $r$.

*Where the argument fails.* Proof A of [[grp.foundations.subgroups-of-z]] takes the least positive element of the subgroup. In both witnesses, with every positive element $x$ the element $x/2$ is a smaller positive one, so there is no least. A subgroup of $\mathbb{Q}$ generated by finitely many elements is of the form $r\mathbb{Z}$: written over a common denominator $q$, its elements lie in $\frac1q \mathbb{Z}$, which multiplication by $q$ matches with $\mathbb{Z}$. So a witness cannot be generated by finitely many of its elements; that $\mathbb{Q}$ is not is [[grp.foundations.q-not-finitely-generated]].

<!-- unit: kind=false-statement id=grp.foundations.false-squares-form-subgroup check=attacked,script -->
**False: "the squares of a group form a subgroup".**

*Why it is tempting.* In an abelian group they do: $g^2 h^2 = (gh)^2$, $e = e^2$ and $(g^2)^{-1} = (g^{-1})^2$ (Exercise 6). In every non-abelian group of order less than $12$ they do as well.

*Witness.* The alternating group $A_4$ ([[grp.zoo.a4]]), the even permutations of four points: $e$, the three products of two disjoint transpositions, and the eight $3$-cycles. A $3$-cycle $(p\,q\,r)$ squares to $(p\,r\,q)$, so every $3$-cycle is a square, namely of its own inverse; a product of two disjoint transpositions squares to $e$. So the squares are $e$ and the eight $3$-cycles, nine elements. They are not closed:

$$(1\,2\,3)(1\,2\,4) = (1\,3)(2\,4) ,$$

following each point through $(1\,2\,4)$ first: $1 \mapsto 2 \mapsto 3$, $3 \mapsto 3 \mapsto 1$, $2 \mapsto 4 \mapsto 4$, $4 \mapsto 1 \mapsto 2$. (Lagrange's theorem gives a second reason: $9$ does not divide $12$, [[grp.cosets.lagrange]].)

A second witness of order $12$, where that second reason is not available: the dicyclic group ([[grp.zoo.dic3]]), with elements $a^k$ and $a^k x$ for $0 \le k \le 5$, where $a$ has order $6$, $x^2 = a^3$ and $x a x^{-1} = a^{-1}$. Its squares are $a^{2k}$ and $(a^k x)^2 = a^k (x a^k x^{-1}) x^2 = a^k a^{-k} a^3 = a^3$, so the set of squares is $\lbrace e, a^2, a^3, a^4 \rbrace$, four elements, and $4$ divides $12$. But $a^2 a^3 = a^5$ is not a square.

*No smaller witness.* The non-abelian groups of order less than $12$ are $S_3$, $D_4$, $Q_8$ and $D_5$ ([[grp.classification.order-up-to-15]]). Their squares are $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ in $S_3$; $\lbrace e, r^2 \rbrace$ in $D_4$; $\lbrace \pm 1 \rbrace$ in $Q_8$; and the five rotations in $D_5$, because $r^{2k}$ runs through all powers of $r$ when $r$ has order $5$ and every reflection squares to $e$. Each is a subgroup.

*Where the argument fails.* The abelian proof uses $g^2 h^2 = (gh)^2$, which holds for a pair exactly when $g$ and $h$ commute ([[grp.foundations.square-law-abelian]]). In $A_4$, $(1\,3\,2)^2 (1\,4\,2)^2 = (1\,2\,3)(1\,2\,4) = (1\,3)(2\,4)$ is not the square of $(1\,3\,2)(1\,4\,2) = (1\,4)(2\,3)$, whose square is $e$, nor of anything else.

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.01 form=compute marking=rule level=1 check=attacked -->
**Exercise 1.** Which of the following are subgroups of the group named? Answer yes or no for each, with a reason.

(a) The multiples of $4$, in $(\mathbb{Z}, +)$.
(b) The odd integers, in $(\mathbb{Z}, +)$.
(c) The positive rationals, in $\mathbb{Q}^{\ast}$ under multiplication.
(d) The powers $2^k$, $k \in \mathbb{Z}$, in $\mathbb{Q}^{\ast}$.
(e) The powers $2^k$, $k \ge 0$, in $\mathbb{Q}^{\ast}$.
(f) The complex numbers of modulus $2$, in $\mathbb{C}^{\ast}$.
(g) $\lbrace e, (1\,2), (1\,3) \rbrace$, in $S_3$.
(h) $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, in $S_3$.
(i) The matrices of determinant $1$ or $-1$, in $GL_2(\mathbb{R})$.
(j) The matrices whose determinant is an integer, in $GL_2(\mathbb{R})$.
(k) The continuous functions $f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$, in the group of all functions $\mathbb{R} \to \mathbb{R}$ under pointwise addition, $(f + g)(x) = f(x) + g(x)$.
(l) The functions $f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 1$, in the same group.

<details>
<summary>Solution</summary>

**Answer.** Yes: (a), (c), (d), (h), (i), (k). No: (b), (e), (f), (g), (j), (l).

(a) Yes: $4\mathbb{Z}$, by statement 1 of [[grp.foundations.subgroups-of-z]].

(b) No: $1 + 1 = 2$ is not odd. (Also $0$ is not odd.)

(c) Yes: it contains $1$, and for positive $x, y$ the quotient $x y^{-1}$ is positive.

(d) Yes: it is $\langle 2 \rangle$, a subgroup by [[grp.foundations.powers-form-a-subgroup]].

(e) No: $2$ is in it and $2^{-1} = \tfrac12$ is not, since $2^k \ge 1$ for $k \ge 0$.

(f) No: $2 \cdot 2 = 4$ has modulus $4$. (Also $1$ has modulus $1$.)

(g) No: $(1\,2)(1\,3) = (1\,3\,2)$ is not in the set.

(h) Yes: it is $\langle (1\,2\,3) \rangle$, as $(1\,2\,3)^2 = (1\,3\,2)$ and $(1\,2\,3)^3 = e$.

(i) Yes: it contains $I$, and $\det(AB^{-1}) = \det A / \det B$ is $\pm 1$ when $\det A$ and $\det B$ are.

(j) No: $2I$ has determinant $4$, an integer, and its inverse $\tfrac12 I$ has determinant $\tfrac14$.

(k) Yes: the zero function lies in it, and $f - g$ is continuous with $(f - g)(0) = 0$ when $f$ and $g$ are.

(l) No: the identity of the group is the zero function, which does not take the value $1$ at $0$. (Also $(f + g)(0) = 2$.)

**Techniques.** None from the registry. Each part checks the one-step test or names one element that breaks it.

**Where else.** Parts (c), (d) and (i) are cases of the examples in [[grp.foundations.eg-subgroups-of-numbers-and-matrices]]; part (g) is half of [[grp.foundations.false-union-of-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** List every subgroup of each of the following groups, and give the number of subgroups of each.

(a) $\mathbb{Z}/8$, the residues modulo $8$ under addition.
(b) $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$.
(c) $D_4$, with elements $r^m$ and $r^m s$ for $0 \le m \le 3$, where $r^4 = e$, $s^2 = e$ and $s r = r^{-1} s$.

<details>
<summary>Solution</summary>

**Answer.** (a) Four: $\lbrace 0 \rbrace$, $\lbrace 0, 4 \rbrace$, $\lbrace 0, 2, 4, 6 \rbrace$, $\mathbb{Z}/8$. (b) Six: $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, $\lbrace \pm 1, \pm i \rbrace$, $\lbrace \pm 1, \pm j \rbrace$, $\lbrace \pm 1, \pm k \rbrace$, $Q_8$. (c) Ten: $\lbrace e \rbrace$; $\lbrace e, r^2 \rbrace$; $\lbrace e, s \rbrace$, $\lbrace e, rs \rbrace$, $\lbrace e, r^2 s \rbrace$, $\lbrace e, r^3 s \rbrace$; $\lbrace e, r, r^2, r^3 \rbrace$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$; $D_4$.

Each set listed is a subgroup: each is a finite set closed under the operation (for (c), use the rule $r^a s \cdot r^b s = r^{a - b}$, which follows from $s r^b = r^{-b} s$), so the finite subgroup test applies. It remains to show that there are no others. Throughout, a subgroup contains all powers (in (a), all multiples) of each of its elements.

(a) The residues $1, 3, 5, 7$ have order $8$, so a subgroup containing one of them is everything. The multiples of $2$ and of $6$ are $0, 2, 4, 6$. The multiples of $4$ are $0, 4$. So a subgroup with no odd residue is $\lbrace 0 \rbrace$, $\lbrace 0, 4 \rbrace$, or contains $2$ or $6$ and is $\lbrace 0, 2, 4, 6 \rbrace$.

(b) Each of $\pm i$ has $\lbrace \pm 1, \pm i \rbrace$ as its set of powers, and likewise for $j$ and $k$; and $(-1)^2 = 1$. A subgroup containing elements from two of the sets $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$ contains, up to sign, two of $i, j, k$ and hence their product, the third up to sign, and with $-1$ it contains all eight. So a subgroup other than $Q_8$ meets at most one of those sets, and is one of the five others listed.

(c) $r$ and $r^3$ have powers $e, r, r^2, r^3$. Let $H$ be a subgroup. If $H$ contains $r$ or $r^3$ and also a reflection $r^a s$, then it contains $r^m \cdot r^a s = r^{m+a} s$ for every $m$, so all four reflections, and $H = D_4$; with no reflection, $H = \lbrace e, r, r^2, r^3 \rbrace$. If $H$ contains neither $r$ nor $r^3$, its rotations are among $e, r^2$. Two different reflections $r^a s$ and $r^b s$ in $H$ give $r^{a-b} \in H$, so $a - b \equiv 2 \pmod 4$ and $r^2 \in H$. So $H$ has at most two reflections, and if it has two they are $s, r^2 s$ or $rs, r^3 s$, with $r^2$. If $r^2$ and one reflection $r^a s$ are in $H$, then so is $r^2 r^a s = r^{a+2} s$. That leaves exactly the ten listed.

**Techniques.** None from the registry. The solution closes up under powers and products: a subgroup containing an element contains its powers, and one containing two elements contains their product. These three groups, with $S_3$, $V_4$ and $\mathbb{Z}/6$ of [[grp.foundations.eg-subgroups-of-small-groups]], are the ones in which statements about subgroups are usually tested first.

**Where else.** The subgroups of $\mathbb{Z}/8$ are one for each divisor of $8$, a case of [[grp.foundations.subgroups-of-cyclic]]. $Q_8$ has a single subgroup of order $2$, which lies in every non-trivial subgroup; compare [[grp.foundations.unique-involution-central]]. The lattice of subgroups of $D_4$ is drawn in [[lesson.grp.foundations.subgroup-lattice]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.03 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness.

(a) A non-empty subset $H$ of a group with $a^{-1} \in H$ for every $a \in H$ is a subgroup.
(b) The complement $G \setminus H$ of a subgroup $H$ of $G$ is never a subgroup.
(c) If $H \le G$ and $g \in G \setminus H$, then $gH$ is not a subgroup.
(d) Every group with more than one element has at least two subgroups.
(e) Every group with more than two elements has a subgroup other than $\lbrace e \rbrace$ and itself.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) True. (e) False.

(a) False. In $(\mathbb{Z}, +)$ the set $\lbrace 1, -1 \rbrace$ contains the negative of each of its elements, but $1 + 1 = 2$ is not in it.

(b) True. Every subgroup contains $e$ ([[grp.foundations.subgroup-identity]]). Since $e \in H$, the complement $G \setminus H$ does not contain $e$, so it is not a subgroup.

(c) True. If $e \in gH$, then $e = gh$ for some $h \in H$, so $g = h^{-1} \in H$, which is false. So $e \notin gH$, and $gH$ is not a subgroup.

(d) True. $\lbrace e \rbrace$ and $G$ are subgroups, and they differ when $G$ has more than one element.

(e) False. $\mathbb{Z}/3$ has three elements and only the subgroups $\lbrace 0 \rbrace$ and $\mathbb{Z}/3$: a subgroup containing $1$ or $2$ contains all its multiples, and the multiples of $1$, and of $2$, are $0, 1, 2$. More generally, every group of odd prime order is a witness (see [[grp.foundations.false-union-of-subgroups]]); a group of order $2$ is not, having only two elements.

**Techniques.** None from the registry. Each part reads off the definition, or tests it on one small group.

**Where else.** Part (c) says that a left coset of $H$ other than $H$ itself is never a subgroup; cosets are [[grp.cosets.coset]]. The groups with exactly two subgroups are found in Exercise 18.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.04 form=prove marking=judged level=1 check=attacked -->
**Exercise 4.** For an integer $n$ let $n\mathbb{Z} = \lbrace nk : k \in \mathbb{Z} \rbrace$.

(a) Show that $n\mathbb{Z}$ is a subgroup of $(\mathbb{Z}, +)$ for every integer $n$, whether positive, negative or zero.
(b) Show that for integers $m$ and $n$, $m\mathbb{Z} \subseteq n\mathbb{Z}$ if and only if $n$ divides $m$.
(c) Deduce that $2\mathbb{Z} \cap 3\mathbb{Z}$ and $6\mathbb{Z}$ have the same elements.

<details>
<summary>Solution</summary>

(a) $0 = n \cdot 0 \in n\mathbb{Z}$, so it is not empty. If $nk$ and $nl$ are in $n\mathbb{Z}$, so is their difference $nk - nl = n(k - l)$. By the one-step test ([[grp.foundations.subgroup-tests]], in additive notation), $n\mathbb{Z} \le \mathbb{Z}$. The sign of $n$ played no part; $0\mathbb{Z} = \lbrace 0 \rbrace$.

(b) If $m\mathbb{Z} \subseteq n\mathbb{Z}$, then $m = m \cdot 1 \in n\mathbb{Z}$, so $m = nk$ for some integer $k$, and $n$ divides $m$. Conversely, if $m = nk$, then every $ml = n(kl)$ lies in $n\mathbb{Z}$.

(c) If $x \in 2\mathbb{Z} \cap 3\mathbb{Z}$, then $2$ and $3$ divide $x$, and since they are coprime, $6$ divides $x$. Conversely $6\mathbb{Z} \subseteq 2\mathbb{Z}$ and $6\mathbb{Z} \subseteq 3\mathbb{Z}$ by (b). $\blacksquare$

**Techniques.** None from the registry. Part (a) is the one-step test, and (b) evaluates the inclusion at the element $m$.

**Where else.** Part (b) says that containment of subgroups of $\mathbb{Z}$ is divisibility turned round, the subject of [[grp.foundations.lattice-of-z]]. Exercise 5 does (c) for any two integers.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.05 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 5.** For subsets $A, B$ of $\mathbb{Z}$ write $A + B = \lbrace a + b : a \in A,\ b \in B \rbrace$.

(a) Find integers $d, l \ge 0$ with $12\mathbb{Z} + 18\mathbb{Z} = d\mathbb{Z}$ and $12\mathbb{Z} \cap 18\mathbb{Z} = l\mathbb{Z}$.
(b) Show that for positive integers $m$ and $n$, $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$ and $m\mathbb{Z} \cap n\mathbb{Z} = \operatorname{lcm}(m, n)\mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $d = 6$, $l = 36$.

(b) *The sum.* $m\mathbb{Z} + n\mathbb{Z}$ contains $0 = 0 + 0$, and the difference of two of its elements is $(mk + nl) - (mk' + nl') = m(k - k') + n(l - l')$, again an element. So it is a subgroup, and by [[grp.foundations.subgroups-of-z]] it equals $d\mathbb{Z}$, where $d$ is its least positive element (it contains $m > 0$). Since $m = m \cdot 1 + n \cdot 0$ and $n$ are in $d\mathbb{Z}$, $d$ divides both $m$ and $n$. And every common divisor $c$ of $m$ and $n$ divides every $mk + nl$, in particular $d$, so $c \le d$. So $d$ is the greatest common divisor.

*The intersection.* $m\mathbb{Z} \cap n\mathbb{Z}$ is a subgroup by [[grp.foundations.intersection-of-subgroups]], so it equals $l\mathbb{Z}$ with $l \ge 0$. It contains $mn > 0$, so $l$ is its least positive element: the least positive integer divisible by both $m$ and $n$, which is $\operatorname{lcm}(m, n)$.

For (a): $\gcd(12, 18) = 6$ and $\operatorname{lcm}(12, 18) = 36$. $\blacksquare$

**Techniques.** None from the registry. The solution makes two sets into subgroups and reads off their generators from [[grp.foundations.subgroups-of-z]], whose proof is where the least-element move happens.

**Where else.** The equality $m\mathbb{Z} + n\mathbb{Z} = \gcd(m, n)\mathbb{Z}$ contains Bézout's identity: $\gcd(m, n) = mk + nl$ for some integers $k, l$; it is the step used in [[grp.foundations.units-mod-n-form-a-group.proof-bezout]] and in [[grp.foundations.powers-of-a-power.proof-bezout]]. The sum $m\mathbb{Z} + n\mathbb{Z}$ is the join of the two subgroups, [[grp.foundations.join-of-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.06 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 6.** (a) Let $G$ be abelian and $n$ an integer. Show that $\lbrace g \in G : g^n = e \rbrace$ and $\lbrace g^n : g \in G \rbrace$ are subgroups of $G$.

(b) Let $G$ be any group and $a \in G$. Show that $\lbrace g \in G : ga = ag \rbrace$ is a subgroup of $G$.

(c) Show that the invertible upper triangular matrices $\begin{pmatrix} p & q \\ 0 & s \end{pmatrix}$ form a subgroup of $GL_2(\mathbb{R})$.

(d) Show that in $S_3$ neither set of (a) is a subgroup, the first for $n = 2$ and the second for $n = 3$.

<details>
<summary>Solution</summary>

(a) Let $T = \lbrace g : g^n = e \rbrace$ and $P = \lbrace g^n : g \in G \rbrace$. Both contain $e = e^n$. In an abelian group $(xy)^n = x^n y^n$ for all $x, y$, and $(y^{-1})^n = (y^n)^{-1}$. If $g, h \in T$ then $(g h^{-1})^n = g^n (h^n)^{-1} = e$, so $g h^{-1} \in T$. If $g^n, h^n \in P$ then $g^n (h^n)^{-1} = (g h^{-1})^n \in P$. By the one-step test both are subgroups.

(b) Call the set $C$. It contains $e$. Let $g, h \in C$. From $ha = ah$, multiplying by $h^{-1}$ on both sides gives $a h^{-1} = h^{-1} a$. Then $(g h^{-1}) a = g a h^{-1} = a g h^{-1}$. So $g h^{-1} \in C$, and $C \le G$ by the one-step test.

(c) Such a matrix is invertible exactly when its determinant $ps$ is not $0$. The identity is one of them. Multiplying out,

$$\begin{pmatrix} p & q \\ 0 & s \end{pmatrix} \begin{pmatrix} p' & q' \\ 0 & s' \end{pmatrix} = \begin{pmatrix} pp' & pq' + qs' \\ 0 & ss' \end{pmatrix}, \qquad \begin{pmatrix} p & q \\ 0 & s \end{pmatrix}^{-1} = \begin{pmatrix} 1/p & -q/(ps) \\ 0 & 1/s \end{pmatrix},$$

both upper triangular and invertible. By the two-step test the set is a subgroup.

(d) In $S_3$, the elements with $g^2 = e$ are $e$, $(1\,2)$, $(1\,3)$, $(2\,3)$. The cubes are: $e^3 = e$; $t^3 = t$ for each transposition $t$, since $t^2 = e$; and $c^3 = e$ for each $3$-cycle $c$. So both sets are $\lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$, and this is not closed: $(1\,2)(1\,3) = (1\,3\,2)$. $\blacksquare$

**Techniques.** None from the registry. Each part runs one of the subgroup tests; (a) and (b) need one algebraic identity each.

**Where else.** The set in (b) is the centraliser of $a$, [[grp.cosets.centraliser]]. The failure of the second set of (a) for $n = 2$ needs a larger group, [[grp.foundations.false-squares-form-subgroup]]; for $n = 3$ the group $S_3$ already suffices. The matrices in (c) are the stabiliser of a line, [[tech.stabilise-a-flag]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $H \le G$ and let $a \in G$.

(a) Suppose $a$ has finite order $n$, and $a^k \in H$ for some integer $k$ with $\gcd(k, n) = 1$. Show that $a \in H$.
(b) Show by an example that the condition $\gcd(k, n) = 1$ in (a) cannot be dropped.
(c) Show, for $a$ of any order, finite or infinite: if $a^j \in H$ and $a^k \in H$ for integers $j, k$ with $\gcd(j, k) = 1$, then $a \in H$.

<details>
<summary>Solution</summary>

(c) first. Since $\gcd(j, k) = 1$, there are integers $u, v$ with $uj + vk = 1$ (Bézout). By the laws of exponents,

$$a = a^{uj + vk} = (a^j)^u (a^k)^v .$$

A subgroup contains every integer power of each of its elements (statement 2 of [[grp.foundations.powers-form-a-subgroup]]), so $(a^j)^u \in H$ and $(a^k)^v \in H$, and their product lies in $H$.

(a) $a^n = e \in H$, and $\gcd(k, n) = 1$, so (c) with $j = n$ gives $a \in H$.

(b) Let $G = \langle a \rangle$ with $a$ of order $2$, let $H = \lbrace e \rbrace$ and $k = 2$. Then $a^2 = e \in H$ and $a \notin H$; here $\gcd(2, 2) = 2$. Another: in $\mathbb{Z}/4$, with $a = 1$, $H = \lbrace 0, 2 \rbrace$ and $k = 2$. $\blacksquare$

**Techniques.** [[tech.bezout-on-exponents]]: from $uj + vk = 1$, $a$ is a product of powers of $a^j$ and $a^k$.

**Where else.** The same identity shows that $a$ is a power of $a^k$ when $k$ is coprime to the order, [[grp.foundations.powers-of-a-power.proof-bezout]], and that a residue coprime to $n$ has an inverse modulo $n$, [[grp.foundations.units-mod-n-form-a-group.proof-bezout]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.08 form=find-flaw marking=rule level=1 check=attacked -->
**Exercise 8.** Find the wrong step in the following argument, and say why it is wrong.

*Claim.* Let $G$ be a group and let $S \subseteq G$ satisfy: $a b^{-1} \in S$ for all $a, b \in S$. Then $S$ is a subgroup of $G$.

*Argument.*
1. Let $a$ be an element of $S$.
2. Taking $b = a$ gives $e = a a^{-1} \in S$.
3. For any $b \in S$, the pair $e, b$ gives $b^{-1} = e b^{-1} \in S$.
4. For any $a, b \in S$, step 3 gives $b^{-1} \in S$, and the pair $a, b^{-1}$ gives $a (b^{-1})^{-1} = ab \in S$.
5. $S$ contains $e$ and is closed under products and inverses, so $S$ is a subgroup.

<details>
<summary>Solution</summary>

**Answer.** Step 1. It assumes that $S$ has an element. The empty set satisfies the hypothesis, since there are no $a, b$ in it to test, and it is not a subgroup, since a group has an identity. Steps 2 to 5 are correct once some $a \in S$ is given: steps 2 to 4 are the proof of "4 implies 2" in [[grp.foundations.subgroup-tests]], and step 5 is "2 implies 1". The claim becomes true when "$S$ is not empty" is added.

**Techniques.** [[tech.drop-a-hypothesis]]: the claim is the one-step test with the hypothesis $S \ne \emptyset$ removed, and the empty set shows that it is needed.

**Where else.** The same omission would break [[grp.foundations.finite-subgroup-test]], whose hypothesis includes "non-empty", while [[grp.foundations.intersection-of-subgroups]] asks for a non-empty family for a different reason: the intersection of an empty family is not defined as a subset of $G$ (with the convention that it is $G$, the theorem holds for the empty family too).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** The lines below, in the wrong order, contain a proof of: *if $H$ is a finite non-empty subset of a group $G$ and $ab \in H$ for all $a, b \in H$, then $H \le G$*. Put the lines that belong in order. Two lines do not belong; say which, and why.

A. Since $e$ lies in $H$, it is a value of $\lambda$: $e = ay$ for some $y \in H$, and multiplying on the left by $a^{-1}$ gives $y = a^{-1}$, so $a^{-1} \in H$.
B. Since the order of $a$ divides the number of elements of $H$, $a^{|H|} = e$, so $e \in H$.
C. If $ax = ay$ then $x = y$, by cancellation; so $\lambda$ is injective.
D. As $a$ was an arbitrary element of $H$, the set $H$ is non-empty and closed under products and inverses, so it is a subgroup.
E. Fix $a \in H$ and let $\lambda : H \to H$ be $\lambda(x) = ax$; its values lie in $H$ because $H$ is closed under products.
F. Since $H$ is closed under inverses, $a^{-1} \in H$.
G. Since $a$ lies in $H$, it is a value of $\lambda$: $a = ax$ for some $x \in H$, and cancelling $a$ gives $x = e$; so $e \in H$.
H. An injective map from a finite set to itself is surjective, so $\lambda$ maps $H$ onto $H$.

<details>
<summary>Solution</summary>

**Answer.** E, C, H, G, A, D. Lines B and F do not belong.

E defines the map and checks that it lands in $H$; C makes it injective; H uses finiteness to make it onto; G uses that $a$ is a value to put $e$ in $H$; A then uses that $e$ is a value, which needs $e \in H$ from G, to put $a^{-1}$ in $H$; D concludes by the two-step test.

Line B is not justified at this point. That the order of an element divides the size of a set is a fact about groups ([[grp.foundations.order-divides-group-order]]) or about subgroups and their cosets ([[grp.cosets.lagrange]]), and $H$ is not yet known to be a group. Line F assumes what is to be proved.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: line H gets surjectivity from injectivity on a finite set.

**Where else.** The same line ends Proof B of [[grp.foundations.translations-are-bijections]] and Proof A of [[grp.foundations.finite-cancellative-monoid]]; the other proof of this theorem is [[grp.foundations.finite-subgroup-test.proof-inverse-is-a-power]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.10 form=fill-step marking=rule level=2 check=attacked,script -->
**Exercise 10.** Supply the missing step marked (2).

*Claim.* Let $G$ be a finite group and $H \le G$ with $|H| > |G|/2$. Then $H = G$.

*Proof.* Let $g \in G$, and let $gH^{-1} = \lbrace g h^{-1} : h \in H \rbrace$.
1. $gH^{-1}$ is a subset of $G$.
2. ...
3. So $|gH^{-1}| = |H| > |G|/2$.
4. $H$ and $gH^{-1}$ are two subsets of $G$, each with more than $|G|/2$ elements, so they have an element in common: $h_1 = g h_2^{-1}$ with $h_1, h_2 \in H$.
5. Then $g = h_1 h_2 \in H$.

As $g$ was arbitrary, $H = G$. $\blacksquare$

<details>
<summary>Solution</summary>

**Answer.** (2) The map $H \to gH^{-1}$, $h \mapsto g h^{-1}$, is onto by the definition of $gH^{-1}$, and it is injective: if $g h^{-1} = g k^{-1}$, cancelling $g$ gives $h^{-1} = k^{-1}$, and taking inverses gives $h = k$. So it is a bijection.

Step 4 is the count: if the two sets were disjoint, $G$ would have at least $|H| + |gH^{-1}| > |G|$ elements.

A second route uses Lagrange's theorem ([[grp.cosets.lagrange]]): $|H|$ divides $|G|$, and the only divisor of $|G|$ greater than $|G|/2$ is $|G|$. The bound is sharp: $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ has exactly half the elements of $S_3$ and is a proper subgroup.

**Techniques.** None from the registry. Step 4 is the pigeonhole principle for two subsets of one finite set, and step 2 is the injectivity of a map made of a translation and inversion.

**Where else.** The same argument, with any subset $S$ of more than half the elements in place of $H$, shows that every element of a finite group is a product $s_1 s_2$ of two elements of $S$. The divisibility route is [[grp.cosets.lagrange]], and its sharpness at index $2$ is the subject of [[grp.cosets.index-two-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.11 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 11.** For subgroups $H, K$ of a group $G$ write $HK = \lbrace hk : h \in H,\ k \in K \rbrace$.

(a) Find a group $G$ and subgroups $H, K$ for which $HK$ is not a subgroup.
(b) Show that if $G$ is abelian, $HK$ is always a subgroup.
(c) Show that in every group with fewer than six elements, $HK$ is a subgroup for all subgroups $H, K$; deduce that an example in (a) has at least six elements.

<details>
<summary>Solution</summary>

**Answer.** (a) $G = S_3$, $H = \lbrace e, (1\,2) \rbrace$, $K = \lbrace e, (1\,3) \rbrace$.

(a) $HK = \lbrace e,\ (1\,3),\ (1\,2),\ (1\,2)(1\,3) \rbrace = \lbrace e, (1\,3), (1\,2), (1\,3\,2) \rbrace$. It does not contain $(1\,3)(1\,2) = (1\,2\,3)$, a product of two of its elements, so it is not a subgroup.

(b) $HK$ contains $e = ee$. For $hk, h'k' \in HK$, since $G$ is abelian, $(hk)(h'k')^{-1} = h k k'^{-1} h'^{-1} = (h h'^{-1})(k k'^{-1}) \in HK$. By the one-step test $HK \le G$.

(c) Every group with at most five elements is abelian. A group of order $1$ is. A group of prime order $p \in \lbrace 2, 3, 5 \rbrace$ consists of the powers of any element $g \ne e$, because $|g|$ divides $p$ and is not $1$, so $|g| = p$ and $g$ has $p$ different powers; powers of one element commute. In a group of order $4$, each element has order $1$, $2$ or $4$, since its order divides $4$. If some element has order $4$, the group is the set of its powers and is abelian; if not, every square is $e$, and a group in which every square is $e$ is abelian. So by (b), in every group with fewer than six elements $HK$ is a subgroup for all subgroups $H, K$, and an example in (a) has at least $6$ elements; $S_3$ is a smallest one.

**Techniques.** [[tech.search-the-small-groups-first]]: the first non-abelian group is the first place to look, by (b).

**Where else.** When $HK$ is a subgroup is settled in [[grp.cosets.product-is-subgroup]], and this witness is [[grp.cosets.false-product-is-subgroup]]. Here $|HK| = 4$ does not divide $6$, which is another proof that it is not a subgroup ([[grp.cosets.lagrange]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.12 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 12.** Find a subset $S$ of a group, with $e \in S$ and $s^{-1} \in S$ for every $s \in S$, that is not a subgroup and has as few elements as possible. Prove that no smaller one exists.

<details>
<summary>Solution</summary>

**Answer.** Three elements: for instance $\lbrace e, (1\,2), (1\,3) \rbrace$ in $S_3$, or $\lbrace 0, 1, -1 \rbrace$ in $(\mathbb{Z}, +)$.

*These work.* Each contains the identity and the inverse of each of its elements ($(1\,2)$ and $(1\,3)$ are their own inverses). Neither is closed: $(1\,2)(1\,3) = (1\,3\,2)$, and $1 + 1 = 2$.

*Nothing smaller works.* A set with one element containing $e$ is $\lbrace e \rbrace$, a subgroup. A set $\lbrace e, a \rbrace$ with $a \ne e$ that contains $a^{-1}$ has $a^{-1} = a$, since $a^{-1} \ne e$; then $a^2 = e$, and the products $ee, ea, ae, aa$ are $e, a, a, e$, so the set is closed under products and inverses and is a subgroup.

Among three-element sets, every one of the form $\lbrace e, s, t \rbrace$ with $s$ and $t$ different involutions fails: $st$ is not $e$ (else $t = s^{-1} = s$), not $s$ (else $t = e$) and not $t$ (else $s = e$). The other form, $\lbrace e, a, a^{-1} \rbrace$ with $a \ne a^{-1}$, is a subgroup exactly when $a^3 = e$. $\blacksquare$

**Techniques.** [[tech.look-at-the-smallest-case]]: the sizes $1$, $2$, $3$ are taken in turn.

**Where else.** The two near misses of the pair, [[grp.foundations.pair-evens-and-rotations]], fail in the same two ways: closure under inverses without products, and the reverse. Sets closed under inverses and containing $e$ generate subgroups made of their products, [[grp.foundations.generated-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $H \le G$ and $g \in G$, and let $gHg^{-1} = \lbrace g h g^{-1} : h \in H \rbrace$.

(a) Show that $gHg^{-1} \le G$.
(b) Show that $h \mapsto g h g^{-1}$ is a bijection from $H$ to $gHg^{-1}$.
(c) Show that for $a \in G$, $g \langle a \rangle g^{-1} = \langle g a g^{-1} \rangle$.

<details>
<summary>Solution</summary>

(a) $e = g e g^{-1} \in gHg^{-1}$. For $h, k \in H$,

$$(g h g^{-1})(g k g^{-1})^{-1} = g h g^{-1} \, g k^{-1} g^{-1} = g (h k^{-1}) g^{-1} ,$$

using $(g k g^{-1})^{-1} = g k^{-1} g^{-1}$ (the inverse of a product is the product of the inverses in reverse order). Since $h k^{-1} \in H$, this lies in $gHg^{-1}$. By the one-step test, $gHg^{-1} \le G$.

(b) The map is onto by the definition of $gHg^{-1}$. If $g h g^{-1} = g k g^{-1}$, cancelling $g$ on the left and $g^{-1}$ on the right gives $h = k$.

(c) For every integer $k$, $(g a g^{-1})^k = g a^k g^{-1}$. So the powers of $g a g^{-1}$ are exactly the elements $g a^k g^{-1}$, $k \in \mathbb{Z}$, which make up $g \langle a \rangle g^{-1}$. $\blacksquare$

In particular $|g a g^{-1}| = |a|$, by (b), (c) and statement 3 of [[grp.foundations.powers-form-a-subgroup]].

**Techniques.** [[tech.transport-structure-along-an-isomorphism]]: conjugation by $g$ respects products and inverses, so it carries the subgroup $H$ to a subgroup and $\langle a \rangle$ to $\langle gag^{-1} \rangle$.

**Where else.** Conjugate subgroups are [[grp.cosets.conjugate-subgroup]], and the subgroups equal to all their conjugates are the normal subgroups, [[grp.cosets.normal-subgroup]]. Stabilisers of points in one orbit are conjugate, [[grp.actions.stabilisers-conjugate]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.14 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 14.** Let $H$ be a proper subgroup of $G$.

(a) Show that every element of $H$ is a product of two elements of $G \setminus H$.
(b) Show that a subgroup $K$ of $G$ that contains $G \setminus H$ is all of $G$.
(c) Deduce once more that no group is the union of two proper subgroups.
(d) Show that if $H$ has exactly two right cosets in $G$, then no element of $G \setminus H$ is a product of two elements of $G \setminus H$; and that if $H$ has at least three right cosets, then every element of $G \setminus H$ is such a product.

<details>
<summary>Solution</summary>

Since $H \ne G$, fix $x \in G \setminus H$. Then $x^{-1} \notin H$, since otherwise $x = (x^{-1})^{-1} \in H$.

(a) Let $g \in H$. Then $gx \notin H$, since otherwise $x = g^{-1}(gx) \in H$. So $g = (gx) \cdot x^{-1}$ with both factors in $G \setminus H$.

(b) Let $K \le G$ with $G \setminus H \subseteq K$. Elements outside $H$ lie in $K$ by hypothesis. An element of $H$ is a product of two elements of $G \setminus H$, by (a), so it lies in $K$ because $K$ is closed under products. So $K = G$.

(c) Suppose $G = H \cup K$ with $H$ and $K$ proper subgroups. Then $G \setminus H \subseteq K$, so $K = G$ by (b), a contradiction.

(d) Right cosets $Hg$ of $H$ partition $G$, and two right cosets with a common element are equal ([[grp.cosets.coset]]); $H = He$ is one of them, and for $g \notin H$ the coset $Hg$ contains $g = eg$ and so differs from $H$.

*Exactly two right cosets.* Then they are $H$ and $G \setminus H$. Let $u, v \in G \setminus H$. Then $v^{-1} \notin H$, so $Hv^{-1} \ne H$, and therefore $Hv^{-1} = G \setminus H$. So $u \in Hv^{-1}$, say $u = h v^{-1}$ with $h \in H$, and $uv = h \in H$. A product of two elements outside $H$ lies in $H$.

*At least three right cosets.* Let $g \in G \setminus H$. The cosets $H$ and $Hg$ are two of them; choose $z$ in a third. Then $z \notin H$ and $z \notin Hg$. Also $g z^{-1} \notin H$: otherwise $g \in Hz$, so $Hg$ and $Hz$ share $g$ and are equal, and $z \in Hz = Hg$, which is false. So $g = (g z^{-1}) \cdot z$ with both factors in $G \setminus H$. $\blacksquare$

For instance, $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ in $S_3$ has two right cosets, and each product of two transpositions is a $3$-cycle or $e$; while $\lbrace e, (1\,2) \rbrace$ has three, and each transposition is a product of two elements outside it, for instance $(1\,2) = (1\,3)(1\,2\,3)$.

**Techniques.** None from the registry. The solution multiplies an element of $H$ by an element outside $H$, which lands outside $H$, the move of [[grp.foundations.union-of-two-subgroups.proof-pick-one-from-each-difference]]; part (d) adds the bookkeeping of right cosets.

**Where else.** Part (b) says that the complement of a proper subgroup generates the group ([[grp.foundations.generated-subgroup]]). Part (c) is the consequence in [[grp.foundations.union-of-two-subgroups]], reached here without choosing elements from both differences. The first half of (d) is the multiplication of the quotient by a subgroup of index $2$, [[grp.cosets.index-two-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.15 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 15.** Suppose that $G = A \cup B \cup C$, where $A$, $B$ and $C$ are proper subgroups of $G$.

(a) Show that none of $A$, $B$, $C$ is contained in the union of the other two.
(b) Show that $A \cap B \subseteq C$, and deduce that $A \cap B = B \cap C = C \cap A$.
(c) Show that $A$ has exactly two left cosets in $G$, and so do $B$ and $C$.
(d) Check (b) and (c) on $Q_8 = \langle i \rangle \cup \langle j \rangle \cup \langle k \rangle$.

<details>
<summary>Solution</summary>

Write $A' = A \setminus (B \cup C)$, $B' = B \setminus (A \cup C)$ and $C' = C \setminus (A \cup B)$.

(a) If $A \subseteq B \cup C$, then $G = A \cup B \cup C = B \cup C$ would be a union of two proper subgroups, which is impossible by [[grp.foundations.union-of-two-subgroups]]. So $A' \ne \emptyset$, and in the same way $B' \ne \emptyset$ and $C' \ne \emptyset$. Each of these sets is closed under inverses, because $x \in A$ exactly when $x^{-1} \in A$, and likewise for $B$ and $C$.

*A product from two of the sets lands in the third subgroup.* Let $b \in B'$ and $c \in C'$. If $bc \in B$ then $c = b^{-1}(bc) \in B$, which is false; if $bc \in C$ then $b = (bc)c^{-1} \in C$, which is false. So $bc \in A$. In the same way $cb \in A$.

(b) Let $g \in A \cap B$ and choose $c \in C'$. If $gc \in A$ then $c = g^{-1}(gc) \in A$, which is false; if $gc \in B$ then $c \in B$ in the same way, which is false. So $gc \in C$, and $g = (gc)c^{-1} \in C$. So $A \cap B \subseteq C$. The argument used only that $C' \ne \emptyset$; with the letters permuted it gives $B \cap C \subseteq A$ and $C \cap A \subseteq B$. Hence each pairwise intersection lies in all three subgroups, and all three pairwise intersections equal $D = A \cap B \cap C$.

(c) *The complement of $A$ is $B' \cup C'$.* If $g \notin A$, then $g \in B$ or $g \in C$. If $g \in B$, then $g \notin C$, since $B \cap C \subseteq A$ by (b); so $g \in B'$. If $g \in C$, then $g \in C'$ in the same way.

*Any two elements outside $A$ differ by an element of $A$: $u^{-1} v \in A$ for all $u, v \notin A$.* Recall that $B'$ and $C'$ are closed under inverses.

- $u \in B'$, $v \in C'$: $u^{-1} \in B'$, so $u^{-1} v \in A$ by the product rule above.
- $u \in C'$, $v \in B'$: likewise $u^{-1} v \in A$.
- $u, v \in B'$: choose $c \in C'$. Then $u^{-1} c \in A$ and $v^{-1} c \in A$, so $(u^{-1} c)(v^{-1} c)^{-1} = u^{-1} c\, c^{-1} v = u^{-1} v \in A$.
- $u, v \in C'$: choose $b \in B'$; then $u^{-1} b, v^{-1} b \in A$, and $(u^{-1} b)(v^{-1} b)^{-1} = u^{-1} v \in A$.

*Two cosets.* Fix $u \notin A$ (there is one, as $A \ne G$). For every $v \notin A$, $v = u (u^{-1} v) \in uA$. And $uA$ is disjoint from $A$, since $ua \in A$ with $a \in A$ would give $u \in A$. So $G$ is the disjoint union of $A$ and $uA$. A left coset $gA$ is $A$ if $g \in A$, and is $uA$ if $g \notin A$, because then $g \in uA$ and two left cosets with a common element are equal ([[grp.cosets.coset]]). So $A$ has exactly two left cosets: its index is $2$ ([[grp.cosets.index]]). The same argument with the letters permuted gives the same for $B$ and $C$.

(d) In $Q_8$, $\langle i \rangle = \lbrace \pm 1, \pm i \rbrace$, and similarly for $j$ and $k$. Any two of them meet in $\lbrace \pm 1 \rbrace$, the same set each time, as (b) requires. Each has the two cosets itself and its complement, for instance $j \langle i \rangle = \lbrace \pm j, \pm k \rbrace$. $\blacksquare$

**Techniques.** None from the registry. The solution repeats the move of [[grp.foundations.union-of-two-subgroups.proof-pick-one-from-each-difference]]: take elements from two of the differences and see which subgroup their product can lie in.

**Where else.** The same conclusions hold for $V_4$ and $D_4$ in [[grp.foundations.false-never-union-of-three]]. Going further, $D$ is a normal subgroup of index $4$ and the quotient by it is a copy of $V_4$; that needs quotient groups ([[grp.cosets.quotient-group]]) and is not proved here. Exercise 18 uses (b) and (c) to find the groups with exactly five subgroups.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.16 form=prove marking=judged level=3 check=attacked -->
**Exercise 16.** Let $G_1, G_2, G_3, \dots$ be groups such that, for each $i$, the set $G_i$ is a subset of $G_{i+1}$ and is a subgroup of $G_{i+1}$. Let $U = \bigcup_{i \ge 1} G_i$. Show that there is exactly one operation on $U$ under which $U$ is a group and every $G_i$ is a subgroup of $U$.

<details>
<summary>Solution</summary>

*Each $G_i$ is a subgroup of each later $G_j$.* By induction on $j \ge i$: $G_i \le G_i$, and if $G_i \le G_j$ then $G_i \le G_{j+1}$ because $G_j \le G_{j+1}$ and $\le$ is transitive (the remark on subgroups of subgroups under [[grp.foundations.subgroup]]). In particular, for $a, b \in G_i$ and $j \ge i$, the product of $a$ and $b$ in $G_j$ equals their product in $G_i$.

*Definition of the product.* For $a, b \in U$ choose $i$ with $a, b \in G_i$; one exists, since $a \in G_k$ and $b \in G_l$ for some $k, l$, and both lie in $G_{\max(k, l)}$. Let $a \cdot b$ be their product in $G_i$.

*It does not depend on the choice.* If $a, b \in G_i$ and $a, b \in G_j$ with $i \le j$, then by the first paragraph the product in $G_i$ equals the product in $G_j$. So any two choices give the same element.

*Associativity.* For $a, b, c \in U$, choose one $i$ with $a, b, c \in G_i$. All the products in $(a \cdot b) \cdot c$ and $a \cdot (b \cdot c)$ may be computed in $G_i$, where they agree because $G_i$ is a group.

*Identity.* Let $e_i$ be the identity of $G_i$. Since $G_i \le G_{i+1}$, [[grp.foundations.subgroup-identity]] gives $e_i = e_{i+1}$. So all the $G_i$ have the same identity $e$. For $a \in U$, choose $i$ with $a \in G_i$; then $e \cdot a = a = a \cdot e$, computed in $G_i$.

*Inverses.* For $a \in G_i$, its inverse $a'$ in $G_i$ satisfies $a \cdot a' = e = a' \cdot a$, computed in $G_i$.

So $U$ is a group. Each $G_i$ is closed under the product of $U$, and the restriction of that product to $G_i$ is the product of $G_i$, under which $G_i$ is a group; so $G_i \le U$.

*Uniqueness.* Let $\ast$ be any operation on $U$ making $U$ a group with every $G_i$ a subgroup. For $a, b \in U$, choose $i$ with $a, b \in G_i$. Since $G_i$ is a subgroup of $(U, \ast)$, the operation $\ast$ restricted to $G_i$ is the operation of $G_i$, so $a \ast b$ is the product of $a$ and $b$ in $G_i$, which is $a \cdot b$. So $\ast = \cdot$. $\blacksquare$

When all the $G_i$ are subgroups of one group $G$, the operation found here is that of $G$, and the exercise reduces to [[grp.foundations.union-of-chain]].

**Techniques.** [[tech.check-well-definedness]]: the product is defined by choosing a member $G_i$ containing both factors, and two choices are shown to agree.

**Where else.** The same construction makes the Prüfer group, the union of the cyclic groups of order $p^k$ ([[grp.zoo.q-and-q-mod-z]]), and the groups $S_\infty$ of permutations of $\lbrace 1, 2, 3, \dots \rbrace$ moving finitely many points, the union of the $S_n$. It is the simplest case of a direct limit.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** For $n \ge 1$ let $Q_n = \lbrace k / n! : k \in \mathbb{Z} \rbrace$, a subset of $\mathbb{Q}$.

(a) Show that each $Q_n$ is a subgroup of $(\mathbb{Q}, +)$, that $Q_1 \subseteq Q_2 \subseteq Q_3 \subseteq \cdots$, and that the union of all the $Q_n$ is $\mathbb{Q}$.
(b) Find the least $n$ with $\tfrac{7}{30} \in Q_n$, and the least $n$ with $\tfrac17 \in Q_n$.
(c) Show that $Q_n \ne \mathbb{Q}$ for every $n$.

<details>
<summary>Solution</summary>

**Answer.** (b) $n = 5$ and $n = 7$.

(a) $Q_n$ contains $0$, and $k/n! - l/n! = (k - l)/n!$, so it is a subgroup by the one-step test. Since $k/n! = k(n+1)/(n+1)!$, $Q_n \subseteq Q_{n+1}$. A rational $p/q$ with $q \ge 1$ lies in $Q_q$, because $q$ divides $q!$ and $p/q = p\,(q!/q) / q!$. So every rational is in the union, and the union, a subset of $\mathbb{Q}$, is $\mathbb{Q}$. (By [[grp.foundations.union-of-chain]] the union is a subgroup, which here is no news.)

(b) $\tfrac{7}{30} = k / n!$ for an integer $k$ exactly when $7 \cdot n!/30$ is an integer, that is, when $30$ divides $7 \cdot n!$; since $\gcd(7, 30) = 1$, when $30$ divides $n!$. Now $4! = 24$ is not divisible by $30$ and $5! = 120 = 4 \cdot 30$ is; and $n! \mid 4!$ for $n \le 4$. So the least $n$ is $5$. Likewise $\tfrac17 \in Q_n$ exactly when $7$ divides $n!$, which, $7$ being prime, happens exactly when $n \ge 7$.

(c) $\tfrac{1}{(n+1)!} \in Q_n$ would need $n!/(n+1)! = \tfrac{1}{n+1}$ to be an integer, and it is not, as $n + 1 \ge 2$. $\blacksquare$

So $\mathbb{Q}$ is the union of a strictly increasing chain of proper subgroups, each a copy of $\mathbb{Z}$ under the map $x \mapsto n!\,x$.

**Techniques.** None from the registry. Each part is a computation with common denominators.

**Where else.** The same picture of an infinite group as a union of a chain of smaller ones is [[grp.foundations.eg-chain-of-roots-of-unity]], and a union of a strictly increasing chain is never generated by finitely many elements, which is how [[grp.foundations.q-not-finitely-generated]] can be proved. That $\mathbb{Q}$ has no maximal subgroup is [[grp.foundations.q-no-maximal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.18 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 18.** This exercise asks which groups have very few subgroups.

(a) Count the subgroups of $\mathbb{Z}/n$ for $n = 1, 2, \dots, 12$. Compare the counts with the number of positive divisors of $n$, state a conjecture and prove it.
(b) Show that an infinite group has infinitely many subgroups.
(c) Show that a non-trivial group that is not the set of powers of one of its elements is the union of its subgroups other than $\lbrace e \rbrace$ and itself.
(d) Find every group with exactly two subgroups, every group with exactly three, and every group with exactly four.
(e) Find every group with exactly five subgroups.

<details>
<summary>Solution</summary>

(a) The counts for $n = 1, \dots, 12$ are $1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6$: the number of positive divisors of $n$ in each case. *Conjecture:* for each positive divisor $d$ of $n$, $\mathbb{Z}/n$ has exactly one subgroup with $n/d$ elements, the residues of the multiples of $d$, and no other subgroups.

*Proof.* Let $H \le \mathbb{Z}/n$ and let $\tilde H$ be the set of integers whose residues lie in $H$. It contains $0$, and the difference of two of its members has as residue the difference of their residues, which is in $H$; so $\tilde H \le \mathbb{Z}$, and by [[grp.foundations.subgroups-of-z]], $\tilde H = d\mathbb{Z}$ with $d \ge 0$. It contains $n$, whose residue is $0 \in H$, so $d \ne 0$ and $d$ divides $n$ (Exercise 4). So $H$ is the set of residues of multiples of $d$, which has $n/d$ elements. Conversely, for $d$ dividing $n$, those residues form a subgroup, and different divisors give different sets, of different sizes.

(b) Let $G$ be infinite. If some $g \in G$ has infinite order, the subgroups $\langle g^m \rangle$, $m \ge 1$, are pairwise different: for $1 \le m < m'$, $g^m \in \langle g^{m'} \rangle$ would give $g^m = g^{m' k}$ for some $k$, hence $m = m'k$ because the powers of $g$ are pairwise different, which is impossible for $0 < m < m'$. If every element has finite order, each $\langle g \rangle$ is finite and $G$ is the union of them all; finitely many finite sets cannot cover an infinite set, so there are infinitely many different subgroups $\langle g \rangle$.

(c) Let $G \ne \lbrace e \rbrace$ with $G \ne \langle g \rangle$ for every $g$. For $g \ne e$, $\langle g \rangle$ is a subgroup other than $\lbrace e \rbrace$ and $G$, and contains $g$. There is at least one such $g$, and $e$ lies in all of them. So $G$ is the union of its subgroups other than $\lbrace e \rbrace$ and $G$.

(d) and (e). A group with finitely many subgroups is finite, by (b). The trivial group has one subgroup. Let $G \ne \lbrace e \rbrace$ have exactly $s$ subgroups, so $s - 2$ besides $\lbrace e \rbrace$ and $G$.

*If $G = \langle g \rangle$,* with $|g| = n$, then $G$ behaves like $\mathbb{Z}/n$: the subgroups of $\langle g \rangle$ are one for each divisor of $n$ ([[grp.foundations.subgroups-of-cyclic]]; it is (a) in multiplicative notation). If $n = p_1^{a_1} \cdots p_r^{a_r}$ with distinct primes $p_i$, the number of divisors is $(a_1 + 1) \cdots (a_r + 1)$. This is $2$ exactly for $n = p$; $3$ exactly for $n = p^2$; $4$ exactly for $n = p^3$ and for $n = pq$ with $p \ne q$; $5$ exactly for $n = p^4$.

*If $G$ is not the set of powers of any element,* then by (c) it is the union of its $s - 2$ subgroups other than $\lbrace e \rbrace$ and $G$, all proper. A union of no subgroups is empty, a single proper subgroup is not $G$, and two proper subgroups never cover a group ([[grp.foundations.union-of-two-subgroups]]). So $s - 2 \ge 3$, that is $s \ge 5$.

So for $s = 2, 3, 4$ the answer is: $s = 2$, the groups $\langle g \rangle$ with $|g|$ prime; $s = 3$, those with $|g| = p^2$; $s = 4$, those with $|g| = p^3$ or $|g| = pq$ for distinct primes $p, q$.

For $s = 5$: the groups $\langle g \rangle$ with $|g| = p^4$, and $V_4$, which has exactly five subgroups ([[grp.foundations.eg-subgroups-of-small-groups]]) and is not the set of powers of one element, since each element squares to $e$. There are no others. Let $G$ have five subgroups and not be the set of powers of one element. By (c), $G = H \cup K \cup L$, where $H, K, L$ are its three subgroups other than $\lbrace e \rbrace$ and $G$. By Exercise 15, $H \cap K = K \cap L = L \cap H = D$, and each of $H$, $K$, $L$ has exactly two left cosets. Now $D$ is a subgroup different from $G$ and from $H$, since $D = H$ would give $H \subseteq K$ and then $G = K \cup L$; likewise $D \ne K, L$. So $D = \lbrace e \rbrace$. The map $h \mapsto hK$ from $H$ to the left cosets of $K$ is injective: $h_1 K = h_2 K$ gives $h_2^{-1} h_1 \in K \cap H = \lbrace e \rbrace$. So $|H| \le 2$, and $H \ne \lbrace e \rbrace$, so $|H| = 2$. The two left cosets of $H$ partition $G$ and each has $|H|$ elements ([[grp.cosets.coset]]), so $|G| = 4$. Every element other than $e$ then has order $2$, as its order divides $4$ and is not $4$. So $G = \lbrace e, a, b, c \rbrace$ with $a^2 = b^2 = c^2 = e$, and $ab$, which is not $e$, $a$ or $b$ (by cancellation), is $c$; in the same way every product of two of $a, b, c$ is the third. So $G$ is $V_4$. $\blacksquare$

A reader might go on to six subgroups. The cyclic answers are $\langle g \rangle$ with $|g| = p^5$ or $|g| = p^2 q$; among the others are $S_3$ ([[grp.foundations.eg-subgroups-of-small-groups]]), $Q_8$ (Exercise 2) and the pairs of residues modulo $3$ under componentwise addition, whose subgroups other than the two extremes are four of order $3$. A complete list is a longer task.

**Techniques.** [[tech.tabulate-and-guess]] in (a); the rest combines (c) with the theorem on unions of two subgroups and with Exercise 15.

**Where else.** The count of divisors returns in [[grp.foundations.subgroup-lattice-of-cyclic]], and the groups with no subgroups but the two obvious ones are [[grp.foundations.no-proper-subgroups]]. That a group in which every element lies in a proper subgroup is a union of proper subgroups is also the start of [[grp.foundations.unique-maximal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.subgroups.19 form=true-false marking=rule level=2 check=attacked -->
**Exercise 19.** True or false? Give a proof or a witness.

(a) Let $R$ be the set of rationals $x$ with $0 \le x < 1$, under addition modulo $1$: $x \oplus y = x + y$ if $x + y < 1$ and $x + y - 1$ otherwise. Every non-empty subset of $R$ closed under $\oplus$ is a subgroup of $R$.
(b) Every non-empty subset of $(\mathbb{Q}, +)$ closed under addition is a subgroup.
(c) Every non-empty set of roots of unity in $\mathbb{C}^{\ast}$ that is closed under multiplication is a subgroup of $\mathbb{C}^{\ast}$.
(d) Every non-empty set of bijections $\mathbb{Z} \to \mathbb{Z}$ that is closed under composition is a subgroup of the group of all bijections $\mathbb{Z} \to \mathbb{Z}$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

(a) True. $R$ is a group with identity $0$ ([[grp.zoo.q-and-q-mod-z]]). Write $x \in R$ as $p/q$ with $q \ge 1$. Adding $x$ to itself $q$ times modulo $1$ gives the fractional part of $p$, which is $0$, so $x$ has finite order. By the general form of [[grp.foundations.finite-subgroup-test]], a non-empty subset closed under $\oplus$ is a subgroup, even though it may be infinite: for instance the set of all $m / 2^j$ in $R$.

(b) False. The positive rationals are closed under addition and do not contain $0$.

(c) True. A root of unity $z$ satisfies $z^n = 1$ for some $n \ge 1$, so it has finite order in $\mathbb{C}^{\ast}$; the general form of the finite subgroup test applies again.

(d) False. The shifts $t_k(x) = x + k$ for $k \ge 1$ are bijections of $\mathbb{Z}$, closed under composition since $t_k t_l = t_{k+l}$, but the identity $t_0$ is not among them, nor is the inverse $t_{-1}$ of $t_1$.

**Techniques.** [[tech.test-against-infinite-groups]]: the finite subgroup test is a statement proved by counting, and (a) to (d) test which form of it survives in four infinite groups. Its general form survives exactly where every element of the subset has finite order.

**Where else.** The same distinction between finite groups and groups in which every element has finite order is [[grp.foundations.false-torsion-group-is-finite]]; the infinite groups used here are in [[grp.zoo.q-and-q-mod-z]] and [[grp.zoo.circle]].

</details>

## Techniques in this lesson

**[[tech.pigeonhole-on-powers]]: list the powers in a finite set.** Used in Proof A of [[grp.foundations.finite-subgroup-test]], where two powers of $a$ in the finite set $H$ coincide and give $a^{j-i} = e$. Where else: [[grp.foundations.finite-group-is-torsion.proof-two-powers-coincide]], [[grp.foundations.finite-cancellative-monoid.proof-powers-repeat]].

**[[tech.compare-sizes-to-force-equality]]: on a finite set, injective gives surjective.** Used in Proof B of [[grp.foundations.finite-subgroup-test]] and in Exercise 9, which puts that proof in order. Where else: [[grp.foundations.translations-are-bijections.proof-injective-and-count]], [[grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto]], [[grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication]].

**[[tech.take-least-exponent-and-divide]]: take the least positive element and divide by it.** Used in Proof A of [[grp.foundations.subgroups-of-z]]; Exercises 5 and 18(a) rely on it through that theorem. Where else: [[grp.foundations.order-of-element.proof-divide-by-the-least-exponent]], [[grp.foundations.subgroups-of-cyclic]].

**[[tech.bezout-on-exponents]]: write $1$ as a combination of two exponents.** Used in Exercise 7, where $a = (a^j)^u (a^k)^v$ puts $a$ into $H$. Where else: [[grp.foundations.powers-of-a-power.proof-bezout]], [[grp.foundations.units-mod-n-form-a-group.proof-bezout]].

**[[tech.define-the-smallest-such-object]]: the smallest subgroup containing given data.** Used in the consequence of [[grp.foundations.intersection-of-subgroups]], which exists because intersections of subgroups are subgroups, and in statement 2 of [[grp.foundations.powers-form-a-subgroup]], which describes the smallest subgroup containing $a$ from the inside. Where else: [[grp.foundations.generated-subgroup]], [[grp.cosets.normal-closure]].

**[[tech.realise-inside-a-concrete-group]]: sit inside a known group.** Used in [[grp.foundations.eg-rotation-scaling-matrices]] and [[grp.foundations.eg-finite-groups-of-matrices]], where a set of matrices is shown to be a group by the subgroup tests alone, with associativity and the rest borrowed from $GL_2$. Where else: [[grp.zoo.q8]], [[grp.zoo.dn]].

**[[tech.check-well-definedness]]: two choices give the same answer.** Used in Exercise 16, where the product on a union of groups is defined through a chosen member. Where else: [[grp.cosets.coset-multiplication-well-defined]], [[grp.actions.orbit-stabiliser.proof-coset-bijection]].

**[[tech.test-against-infinite-groups]]: does a counting argument survive without finiteness?** Used in [[grp.foundations.false-closed-subset-is-subgroup]], in [[grp.foundations.false-subgroups-of-q-are-multiples]] and in Exercise 19. Where else: [[grp.foundations.false-torsion-group-is-finite]], [[grp.foundations.eg-chain-of-roots-of-unity]].

**[[tech.search-the-small-groups-first]]: try $V_4$, $S_3$, $D_4$, $Q_8$, $A_4$ in turn.** Used for the witnesses of [[grp.foundations.false-union-of-subgroups]], [[grp.foundations.false-never-union-of-three]] and [[grp.foundations.false-squares-form-subgroup]], and in Exercise 11. Where else: [[grp.cosets.false-converse-of-lagrange]], [[grp.foundations.false-order-of-product-divides-lcm]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used in the paragraph before the false statements, which drops each hypothesis of the main theorems in turn, and in Exercises 7(b) and 8. Where else: [[grp.foundations.false-power-of-size-is-neutral-in-a-monoid]], [[grp.foundations.false-cube-law-abelian]].

**[[tech.look-at-the-smallest-case]]: work out the smallest sizes in full.** Used in Exercise 12, where sets of sizes $1$, $2$ and $3$ are taken in turn. Where else: [[grp.foundations.eg-tables-of-order-at-most-four]].

**[[tech.transport-structure-along-an-isomorphism]]: conjugation carries structure.** Used in Exercise 13, where conjugation by $g$ carries $H$ to a subgroup and $\langle a \rangle$ to $\langle g a g^{-1} \rangle$. Where else: [[grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism]], [[grp.cosets.conjugate-subgroup]].

**[[tech.tabulate-and-guess]]: tabulate, then conjecture.** Used in Exercise 18(a), on the number of subgroups of $\mathbb{Z}/n$. Where else: [[grp.foundations.subgroup-lattice-of-cyclic]].

Two moves of this lesson are not in the registry. *Pick one element outside each of two subgroups and multiply* is the proof of [[grp.foundations.union-of-two-subgroups]] and the solutions of Exercises 14 and 15. *Sit inside a known group and check only the tests* is close to [[tech.realise-inside-a-concrete-group]] and is tagged as that.

## Connections

- **What this lesson uses.** The definition of a group in its formulation with three operations ([[grp.foundations.group]]); that equations holding for all elements pass to closed subsets ([[grp.foundations.closed-subset]]); cancellation and the uniqueness of inverses ([[grp.foundations.cancellation]], [[grp.foundations.identity-and-inverse-unique]]); the laws of exponents and the count of the powers of an element ([[grp.foundations.laws-of-exponents]], [[grp.foundations.distinct-powers]]).
- **Same idea, earlier.** Proof B of the finite subgroup test is the argument by which a finite cancellative monoid is a group, and Proof A repeats that argument's other proof ([[grp.foundations.finite-cancellative-monoid]]). Proof A of the theorem on the subgroups of $\mathbb{Z}$ is the division by the least exponent that proves that $g^k = e$ exactly when $|g|$ divides $k$ ([[grp.foundations.order-of-element.proof-divide-by-the-least-exponent]]).
- **What uses it.** Nearly everything later. Within this cluster: the subgroup generated by a set is the intersection of the subgroups containing it ([[grp.foundations.generated-subgroup]], using [[grp.foundations.intersection-of-subgroups]]); the set of powers of $a$ is the case of a single element ([[grp.foundations.powers-form-a-subgroup]]); the existence of maximal subgroups in non-trivial finitely generated groups (every proper subgroup lies in one) goes through unions of non-empty chains ([[grp.foundations.finitely-generated-has-maximal]], using [[grp.foundations.union-of-chain]]); and the subgroups of every cyclic group generalise those of $\mathbb{Z}$ ([[grp.foundations.subgroups-of-cyclic]]). Outside it: stabilisers ([[grp.actions.stabiliser]]), centralisers ([[grp.cosets.centraliser]]) and kernels are shown to be subgroups by the tests.
- **Easily confused with.** A non-empty subset closed under the operation, which is a subgroup in a finite group and not in general ([[grp.foundations.false-closed-subset-is-subgroup]]); a group inside a group under another operation ([[grp.foundations.false-group-inside-is-subgroup]]); a group inside a monoid with a different identity ([[grp.foundations.false-group-needs-ambient-identity]], which contrasts with [[grp.foundations.subgroup-identity]]). Unions and intersections behave differently: every intersection of a non-empty family of subgroups is a subgroup, a union of two only when they are nested ([[grp.foundations.union-of-two-subgroups]]), and a union of a non-empty chain always.
- **Searched for and not found.** No connection was found between the finite subgroup test and the theorem on unions of three subgroups beyond their shared use of small examples.

## Check record

**State.** Written on 5 December 2026 and attacked twice, both times on 5 December 2026, each time by a second agent given only the lesson file. *Round 1* read the whole lesson, front matter included. It re-derived the proofs of the lemma on the identity and inverses, the subgroup tests, both proofs of the finite subgroup test (with its general form for subsets whose elements all have finite order), the theorem on powers, the theorems on intersections, on unions of two subgroups with its consequence and on unions of chains, and both proofs of the theorem on the subgroups of $\mathbb{Z}$; and it re-derived the solutions of all nineteen exercises, including the minimality arguments in Exercises 11(c) and 12, the coset bookkeeping in Exercises 14(d) and 15, well-definedness and uniqueness in Exercise 16, and the groups with two to five subgroups in Exercise 18. It recomputed in Python the permutations of the square, the subgroup lists of $\mathbb{Z}/6$, $V_4$ and $S_3$ by brute force, the products in $S_3$ and $A_4$ quoted in the lesson, the table of $2, 4, 6, 8$ modulo $10$, the subgroup counts of $\mathbb{Z}/n$ for $n \le 12$, the six subgroups of the pairs of residues modulo $3$, the products in $Q_8$, the relation $SR = R^{-1}S$ and the squares of the dicyclic group, and checked by hand the formulas for $M(a, b)$, $A_s A_t$, the dyadic fractions, the inverse upper triangular matrix and Exercise 17(b); all agreed. It found every witness to have the stated properties, and confirmed that Proof B of the theorem on $\mathbb{Z}$ is not circular and that the order of lines in Exercise 9 is the only valid one. It raised nine objections: three errors (a wrong permutation product in the false statement on squares, a false closing sentence in the example on small groups, and a remark in the finite subgroup test false for the empty set), two unclear passages and four nits. All nine were resolved by a fix to the text. *Round 2* examined only what the round-1 fixes had changed: the eight units [[grp.foundations.pair-evens-and-rotations]], [[grp.foundations.finite-subgroup-test]] (statement and remark, with its Proofs A and B for context, including the case $n = 1$ and the general form), [[grp.foundations.subgroups-of-z.proof-gcd-of-the-members]] (the whole proof and the comparison of the two proofs), [[grp.foundations.eg-subgroups-of-small-groups]], [[grp.foundations.false-squares-form-subgroup]], and Exercises 3, 8 and 11; the opening paragraph of "Examples and false neighbours" and the Connections section; and the Check record and `check` attributes as far as they concern these items. It re-derived each of these proofs and solutions by hand and recomputed in Python the eight symmetries of the square and the products $s \cdot r^2 s = r^2$ and $s \cdot rs = r^3$, the products in $S_3$ and $A_4$ quoted, the dicyclic group of order $12$ from its rules with its squares, and by testing every subset the subgroup counts of $S_3$, $\mathbb{Z}/6$, $\mathbb{Z}/3$, $\mathbb{Z}/5$ and $\mathbb{Z}/7$; all agreed. It found the round-1 fixes in the text and resolving their objections, except one left partial (its objection 4), and it did not read the script. It raised six objections: one gap (the pair did not say whether closure follows from the other two properties), one unclear passage and four nits. All six were resolved by a fix to the text. In all, fifteen objections over two rounds; none is open, and no unit is disputed. Every unit is marked `attacked`; units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. There will be no third attack, so the changes made after round 2 have not been re-attacked: [[grp.foundations.pair-evens-and-rotations]] (the answer, a new sentence on closure with the witness $\lbrace e, s, rs, r^2 s, r^3 s \rbrace$, which the script asserts) and Exercise 8 (the answer, on which steps prove which implication, and the Where else); and, outside the units, the opening sentence of "Examples and false neighbours", the bullets "What uses it" and "Easily confused with" under Connections, and this Check record.

**What the script asserts.** `checks/subgroups.py` asserts the concrete claims of the units marked `script`: the pair (the eight symmetries of the square as permutations of the corners, the products of rotations and of reflections, that the reflections with $e$ contain the inverses of their elements and not $s \cdot rs = r^3$, and an instance of the integer claims on a window); the lists of all subgroups of $\mathbb{Z}/6$, $V_4$ and $S_3$, found by testing every subset, and their counts against the numbers of elements; the powers of a sixth root of unity, recorded by exponents modulo $6$ and checked symbolically for $\omega^3 = -1$ and $\omega^6 = 1$; the eight matrices of $D_4$ (closed, orthogonal, permuting the four corners) and the eight matrices of $Q_8$ with their products and orders; the product, inverse and determinant formulas for the matrices $M(a, b)$, symbolically with sympy; the table of $2, 4, 6, 8$ modulo $10$ with the group axioms checked in full, and the formulas for the matrices $A_t$; the witnesses of the false statements on unions of two and of three subgroups (in $V_4$, $S_3$, $Q_8$ and $D_4$, and that the subgroups of the cyclic groups of orders $1$ to $4$ form chains); for the false statement on squares, the squares of $A_4$ and the products quoted, the dicyclic group of order $12$ built from the rules $a^6 = e$, $x^2 = a^3$, $x a x^{-1} = a^{-1}$ with the group axioms checked in full, its squares, and the squares of $S_3$, $D_4$, $Q_8$ and $D_5$; and the answers to Exercises 2, 3 (with $\mathbb{Z}/5$ and $\mathbb{Z}/7$ as further instances of (e)), 5, 6(c) and 6(d), 7(b), 10, 11, 12, 14, 15, 17 and 18 (for Exercise 18, the subgroup counts of $\mathbb{Z}/n$ for $n \le 12$, their description by divisors, and the counts for $V_4$, $S_3$, $Q_8$ and the pairs of residues modulo $3$).

**What it does not assert.** No general statement or proof is checked by the script: not the subgroup tests, the finite subgroup test, the theorems on intersections, unions and chains, the subgroups of $\mathbb{Z}$, or the powers of an element. Several marked units contain general arguments besides their concrete claims (the minimality arguments in the false statement on unions of two subgroups and in Exercises 11 and 12, the proofs in Exercises 6, 14, 15 and 18); these are not checked by machine. For some claims the script checks instances only: the integer claims of the pair and of Exercise 5 on a window of integers; Exercise 7(a) for the subgroups of $\mathbb{Z}/n$ with $n \le 12$; Exercise 10 for the subgroups of five small groups; the general part of Exercise 14 for six small groups; Exercise 11(c) only in the sense that the cyclic groups of order at most $5$ and $V_4$ are abelian. The claim in the false statement on squares that no group of order less than $12$ is a witness rests on the list of groups of order less than $12$, which the script does not derive. Units not marked `script` (the definition, all theorems and proofs, the examples on numbers and matrices and on the chain of roots of unity, the false statements on closed subsets, on a group inside a group and on subgroups of $\mathbb{Q}$, and Exercises 1, 4, 8, 9, 13, 16 and 19) have no script check at all.

**Objections from the first attack.**

1. `grp.foundations.false-squares-form-subgroup`, error. "Where the argument fails" wrote $(1\,2\,3)^2 (1\,4\,2)^2 = (1\,2\,3)(1\,2\,4)$, but $(1\,2\,3)^2 = (1\,3\,2)$, so the left side is $(1\,3\,2)(1\,2\,4)$, which is not $(1\,3)(2\,4)$. Fixed: the sentence now reads $(1\,3\,2)^2 (1\,4\,2)^2 = (1\,2\,3)(1\,2\,4) = (1\,3)(2\,4)$, and adds that $(1\,3\,2)(1\,4\,2) = (1\,4)(2\,3)$, whose square is $e$; the script already asserted both products.
2. `grp.foundations.eg-subgroups-of-small-groups`, error. The closing sentence said that in all three groups the number of subgroups differs from the number of elements, but $S_3$ has six of each. Fixed: the sentence now gives the two counts for $\mathbb{Z}/6$ and $V_4$ and says that in $S_3$ both are $6$; the script now asserts the three comparisons.
3. `grp.foundations.finite-subgroup-test`, error. The remark that a closed subset that is not a subgroup must be infinite and contain an element of infinite order is false for the empty set. Fixed: the remark now speaks of a non-empty closed subset, says which hypothesis of each form cannot be dropped, and adds that non-emptiness cannot be dropped either, the empty set being closed and not a subgroup. The same omission in the bullet "Easily confused with" under Connections was fixed too ("a non-empty subset closed under the operation").
4. `x.grp.foundations.subgroups.08`, unclear. The Where else said that the convention that an empty intersection is $G$ keeps [[grp.foundations.intersection-of-subgroups]] from the problem, but that theorem assumes a non-empty family and its proof says so. Fixed: the Where else now says that the theorem avoids the problem by asking for a non-empty family, and that with the convention it would hold for the empty family too.
5. `lesson.grp.foundations.subgroups` (the opening paragraph of "Examples and false neighbours", not a unit), nit. It said that the theorem on intersections has no hypothesis to drop except that the members are subgroups, forgetting that the family is assumed non-empty. Fixed: the paragraph now names both hypotheses, says that without non-emptiness the intersection is undefined as a subset of $G$ (or, by the convention, $G$, and the theorem holds), and that dropping the other gives nothing, since a family with one member is its own intersection.
6. `x.grp.foundations.subgroups.03`, nit. The solution of (e) said that every group of prime order is a witness, but a group of order $2$ does not have more than two elements. Fixed: "every group of odd prime order", with the reason order $2$ is excluded; the script now also checks $\mathbb{Z}/5$ and $\mathbb{Z}/7$.
7. `x.grp.foundations.subgroups.11`, unclear. Part (c) was conditional on the solver's example in (a) having six elements, so asked nothing of a solver with a larger example, and gave away the minimum. Fixed: (c) now asks to show that in every group with fewer than six elements $HK$ is a subgroup for all subgroups $H, K$, and to deduce that an example in (a) has at least six elements; the solution is reordered to match.
8. `grp.foundations.subgroups-of-z.proof-gcd-of-the-members`, nit. The comparison of the two proofs spoke of members of a subgroup of $\mathbb{Q}$ "whose greatest common divisor divides all the others", which has no clear meaning for rationals. Fixed: "nor a member of which all the others are integer multiples".
9. `grp.foundations.pair-evens-and-rotations`, nit. The answer said that in a finite group closure under the operation alone is enough, but the empty set is closed. Fixed: "enough for a non-empty subset".

**Objections from the second attack.**

1. `grp.foundations.pair-evens-and-rotations`, gap. The prompt asks whether any one of the three properties follows from the other two, but the answer never said whether closure under the operation follows from containing the identity and closure under inverses; none of the four subsets settles it. Fixed: the answer now gives $\lbrace e, s, rs, r^2 s, r^3 s \rbrace$, which contains $e$ and the inverses of its elements but not $s \cdot rs = r^3$, and concludes that only the identity follows from the other two, for a non-empty subset; the script asserts the witness.
2. `x.grp.foundations.subgroups.08`, nit. The solution said that steps 2 to 5 are the proof of "4 implies 2", but step 5, from $e$, products and inverses to a subgroup, is "2 implies 1". Fixed: steps 2 to 4 are the proof of "4 implies 2", and step 5 is "2 implies 1".
3. `x.grp.foundations.subgroups.08`, unclear. The Where else said that the theorem on intersections avoids "the same problem" by asking for a non-empty family, but the problems differ: here the empty set satisfies the hypothesis and falsifies the conclusion, while there the empty family makes the intersection undefined, and with the convention the theorem holds. Fixed: the theorem on intersections now asks for a non-empty family "for a different reason", namely that the intersection of an empty family is not defined as a subset of $G$, with the convention noted in brackets.
4. `lesson.grp.foundations.subgroups` (the Connections section, bullet "Easily confused with", not a unit), nit. "A union of a chain always" is a subgroup is false for the empty chain, whose union is empty; round 1 fixed the same omission earlier in the bullet but not this one. Fixed: "a union of a non-empty chain always", and "every intersection of a non-empty family of subgroups", to match the theorems.
5. `lesson.grp.foundations.subgroups` (the Connections section, bullet "What uses it", not a unit), nit. "The existence of maximal subgroups in finitely generated groups" fails for the trivial group, which has no proper subgroup. Fixed: "in non-trivial finitely generated groups (every proper subgroup lies in one) goes through unions of non-empty chains".
6. `lesson.grp.foundations.subgroups` (the opening paragraph of "Examples and false neighbours", not a unit), nit. The first sentence said that the false statements are all the main theorems with a hypothesis dropped or the structure changed, and the last sentence said that the one on squares is not. Fixed: the paragraph now begins "All but the last of the false statements".
