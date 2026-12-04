---
id: lesson.grp.order.equivalence-and-partition
title: Equivalence relations and partitions
cluster: grp.order
state: draft
assumes:
  - id: grp.order.binary-relation
    reason: A relation on X is a subset of X × X, and the properties reflexive, symmetric, antisymmetric and transitive are defined there. The solutions of Exercises 11 and 12 also use the converse and the composite of relations.
  - id: grp.foundations.group
    reason: The theorem on relations defined by a subset of a group, the pair, and every example on a group use the group axioms.
  - id: grp.foundations.subgroup
    reason: The last step of the proof of the theorem on relations defined by a subset applies the subgroup test (non-empty, closed under products and under inverses).
  - id: grp.foundations.inverse-of-product
    reason: The proof of the theorem on relations defined by a subset uses (x^{-1} y)^{-1} = y^{-1} x.
  - id: grp.cosets.coset
    reason: Only the definitions of the left coset xH (the products xh with h in H) and of the right coset Hx are used; the lesson shows that the left cosets of a subgroup are the classes of an equivalence relation.
  - id: grp.cosets.conjugate
    reason: The pair and Exercise 2 use the relation 'y = g x g^{-1} for some g'; that it is an equivalence relation is checked in the pair for S_3 by listing the classes.
  - id: grp.cosets.conjugate-subgroup
    reason: Exercises 1 and 18 use that a conjugate of a subgroup is a subgroup of the same order.
  - id: grp.cosets.normal-subgroup
    reason: Exercise 8 shows that the left and right coset partitions of H agree exactly when g H g^{-1} = H for every g, which is the definition of a normal subgroup.
  - id: grp.cosets.index-two-normal
    reason: The solution of Exercise 18 uses that the three subgroups of order 4 in D_4 are normal.
  - id: grp.cosets.index
    reason: Exercise 16 is stated with indices of subgroups.
  - id: grp.homs.homomorphism
    reason: Exercise 9 uses the definition of a homomorphism and its kernel, and that a homomorphism carries inverses to inverses.
  - id: grp.foundations.order-invariants
    reason: The solution of Exercise 2 uses that conjugate elements have the same order.
  - id: grp.foundations.generators-of-cyclic
    reason: The example on C_12 and the solution of Exercise 15 use that a cyclic group of order d has exactly phi(d) generators.
  - id: grp.foundations.chain-of-subgroups-cyclic
    reason: The false statement about sharing a power uses that the subgroups of a cyclic group of prime power order form a chain, to show that no group of order less than 6 is a witness.
  - id: grp.classification.order-up-to-7
    reason: The solution of Exercise 17 uses that a group of order 4 is C_4 or V_4.
  - id: grp.actions.orbits-partition
    reason: The examples of the rotations of a square and of the cycles of a permutation read orbits as classes of an equivalence relation.
techniques: [tech.pair-off-with-an-involution, tech.count-elements-by-order, tech.partition-and-compare-sizes, tech.turn-coset-equality-into-membership, tech.fibres-are-cosets, tech.check-well-definedness, tech.count-by-successive-choices]
connections:
  - from: grp.actions.orbits-partition
    rel: uses
    to: grp.order.classes-equal-or-disjoint
    reason: The proof that the orbits of an action partition the set checks the three axioms for 'y = g·x for some g' and then uses that the classes of an equivalence relation are equal or disjoint.
  - from: grp.cosets.coset
    rel: uses
    to: grp.order.equivalence-from-subset
    reason: The left cosets of a subgroup H are the classes of the relation x^{-1} y ∈ H, so the statement that they partition the group is a case of the two theorems of this lesson.
  - from: grp.order.generated-equivalence
    rel: same-idea-as
    to: grp.foundations.generated-subgroup
    reason: Both describe the smallest closed object containing a given set twice, from above as the intersection of all closed objects containing it and from below as everything reached in finitely many steps (zigzags, words in the generators).
  - from: grp.order.well-defined-map
    rel: uses
    to: grp.order.kernel-of-a-map
    reason: A map f induces a map on the classes of ~ exactly when ~ is contained in the kernel of f, and the induced map is injective exactly when ~ equals that kernel.
  - from: grp.order.counting-by-classes
    rel: illuminates
    to: grp.foundations.totient-sum
    reason: On a cyclic group of order n the classes of 'generate the same cyclic subgroup' are the sets of generators of the subgroups, one class of phi(d) elements for each divisor d, so counting by classes gives the sum of phi(d) over d dividing n equal to n.
  - from: grp.order.false-class-of-identity-is-subgroup
    rel: contrasts-with
    to: grp.order.congruence-on-group
    reason: For an equivalence relation compatible with multiplication the class of e is a normal subgroup; the false statement shows that without compatibility it need not be a subgroup.
checks:
  scripts: [checks/equivalence_and_partition.py]
  attack: {date: 2026-12-04, objections: 0, open: 0, note: "not yet attacked"}
---

# Equivalence relations and partitions

Throughout, $X$ is a set and a relation on $X$ is a subset $R$ of $X \times X$; we write $x \mathrel{R} y$, or $x \sim y$, for $(x, y) \in R$ ([[grp.order.binary-relation]]). When a group appears it is written multiplicatively with identity $e$, and permutations compose right to left.

## Two cases first

<!-- unit: kind=pair id=grp.order.pair-residues-and-conjugacy check=script -->
**Two ways of sorting, one shape.**

*Case 1: integers modulo $3$.* Call two integers $x, y$ related, $x \equiv y$, when $3$ divides $x - y$. Sort the integers by this relation:

$$\begin{aligned} &\lbrace \dots, -6, -3, 0, 3, 6, \dots \rbrace, \\ &\lbrace \dots, -5, -2, 1, 4, 7, \dots \rbrace, \\ &\lbrace \dots, -4, -1, 2, 5, 8, \dots \rbrace . \end{aligned}$$

Two integers are related exactly when they leave the same remainder on division by $3$, because $x - y$ is a multiple of $3$ exactly when the remainders agree. So the three sets are the sets of integers with remainder $0$, $1$ and $2$: the fibres of the map $n \mapsto (\text{remainder of } n \text{ on division by } 3)$.

*Case 2: conjugacy in $S_3$.* Call two permutations $x, y \in S_3$ related when $y = g x g^{-1}$ for some $g \in S_3$. Conjugating a cycle by $g$ applies $g$ to each of its entries: for example $(1\,3)(1\,2)(1\,3)^{-1} = (3\,2)$. Sorting the six elements gives

$$\lbrace e \rbrace, \qquad \lbrace (1\,2),\ (1\,3),\ (2\,3) \rbrace, \qquad \lbrace (1\,2\,3),\ (1\,3\,2) \rbrace .$$

The identity is conjugate only to itself, since $g e g^{-1} = e$. A conjugate of a transposition is a transposition, and each transposition is reached from $(1\,2)$ by relabelling. A conjugate of a $3$-cycle is a $3$-cycle, and $(1\,2)(1\,2\,3)(1\,2)^{-1} = (2\,1\,3) = (1\,3\,2)$. The three sets are the fibres of the map sending a permutation to its cycle type.

**Prompt.** In each case, does every element lie in some set of the list? Can two different sets of the list share an element? How are "related" and "lie in the same set" connected? Then compare the sizes of the sets in the two cases: what is true in Case 1 that fails in Case 2?

<details>
<summary>What the two cases share</summary>

In both cases every element lies in exactly one of the sets, two elements are related exactly when they lie in the same set, and the sets are the fibres of a map: the remainder in Case 1, the cycle type in Case 2. The relation is in each case "has the same value under a map", and that is enough to make it reflexive, symmetric and transitive. The sets of the list are its classes, and they partition the whole set. In Case 2 the sizes add up to the order of the group: $1 + 3 + 2 = 6$.

The difference: in Case 1 every class is a translate of one class, the subgroup $3\mathbb{Z}$, since $x \equiv y$ exactly when $y - x \in 3\mathbb{Z}$. In Case 2 the classes have sizes $1$, $3$ and $2$, so conjugacy is not of the form "$x^{-1} y \in H$" for any subset $H$ of $S_3$: such a relation has the classes $xH$, which all have $|H|$ elements once the relation is an equivalence relation. This is the theorem [[grp.order.equivalence-from-subset]].

</details>

## Statements

<!-- unit: kind=definition id=grp.order.equivalence-relation check=none -->
**Definition (equivalence relation, class).** A relation $\sim$ on $X$ is an *equivalence relation* if it is

- *reflexive*: $x \sim x$ for every $x \in X$;
- *symmetric*: $x \sim y$ implies $y \sim x$;
- *transitive*: $x \sim y$ and $y \sim z$ imply $x \sim z$.

The *class* of $x \in X$ is $[x] = \lbrace y \in X : x \sim y \rbrace$; by symmetry it is also $\lbrace y \in X : y \sim x \rbrace$. The set of classes is written $X/{\sim}$ ([[grp.order.quotient-set]]).

A *partial order* keeps reflexivity and transitivity and replaces symmetry by *antisymmetry*: $x \sim y$ and $y \sim x$ imply $x = y$ ([[grp.order.poset]]). A relation that is both an equivalence relation and a partial order is equality (Exercise 5).

<!-- unit: kind=definition id=grp.order.partition check=none -->
**Definition (partition, refinement).** A *partition* of $X$ is a set $P$ of subsets of $X$, called *blocks*, such that

- every block is non-empty;
- two different blocks are disjoint;
- the union of the blocks is $X$.

Equivalently: every element of $X$ lies in exactly one block, and no block is empty. A partition $P$ *refines* a partition $Q$ (or is *finer* than $Q$) if every block of $P$ is contained in some block of $Q$. The empty set has exactly one partition, the empty set of blocks.

<!-- unit: kind=theorem id=grp.order.classes-equal-or-disjoint check=none -->
**Proposition (classes are equal or disjoint).** Let $\sim$ be an equivalence relation on $X$ and let $x, y \in X$. The following are equivalent:

1. $x \sim y$;
2. $[x] = [y]$;
3. $[x] \cap [y] \neq \varnothing$.

So two classes are either equal or disjoint. Reflexivity is used for 2 ⇒ 3, symmetry for 1 ⇒ 2 and 3 ⇒ 1, transitivity for 1 ⇒ 2 and 3 ⇒ 1.

<!-- unit: kind=theorem id=grp.order.equivalence-and-partition check=none -->
**Theorem (equivalence relations are partitions).** Let $X$ be a set.

1. For an equivalence relation $\sim$ on $X$, the set of classes $X/{\sim} = \lbrace [x] : x \in X \rbrace$ is a partition of $X$.
2. For a partition $P$ of $X$, the relation $\sim_P$ defined by "$x \sim_P y$ when some block of $P$ contains both $x$ and $y$" is an equivalence relation, and its classes are the blocks of $P$.
3. The two rules ${\sim} \mapsto X/{\sim}$ and $P \mapsto {\sim_P}$ are mutually inverse bijections between the set of equivalence relations on $X$ and the set of partitions of $X$.
4. For equivalence relations $\sim$ and $\approx$ on $X$: ${\sim} \subseteq {\approx}$ (that is, $x \sim y$ implies $x \approx y$) if and only if $X/{\sim}$ refines $X/{\approx}$.

<!-- unit: kind=theorem id=grp.order.kernel-of-a-map check=none -->
**Proposition (the kernel of a map).** Let $f : X \to Y$ be a map, and write $x \equiv_f y$ when $f(x) = f(y)$; this relation is the *kernel* of $f$.

1. $\equiv_f$ is an equivalence relation on $X$.
2. The class of $x$ is the fibre $f^{-1}(f(x)) = \lbrace y \in X : f(y) = f(x) \rbrace$, and the classes of $\equiv_f$ are exactly the non-empty fibres $f^{-1}(b)$ with $b \in Y$.
3. Every equivalence relation $\sim$ on $X$ is a kernel: it is the kernel of the *projection* $\pi : X \to X/{\sim}$, $\pi(x) = [x]$.

<!-- unit: kind=theorem id=grp.order.generated-equivalence check=none -->
**Proposition (the equivalence relation generated by a relation).** Let $R$ be a relation on $X$.

1. The intersection of any non-empty family of equivalence relations on $X$ is an equivalence relation on $X$.
2. There is a smallest equivalence relation $\langle R \rangle$ containing $R$: it contains $R$, and it is contained in every equivalence relation that contains $R$.
3. $\langle R \rangle$ is the intersection of all equivalence relations on $X$ that contain $R$.
4. $x \mathrel{\langle R \rangle} y$ if and only if $x$ and $y$ are joined by a *zigzag* of $R$-steps: there are $n \ge 0$ and elements $x = x_0, x_1, \dots, x_n = y$ of $X$ such that for each $i$ from $1$ to $n$, $x_{i-1} \mathrel{R} x_i$ or $x_i \mathrel{R} x_{i-1}$.

<!-- unit: kind=theorem id=grp.order.counting-by-classes check=none -->
**Proposition (counting by classes).** Let $X$ be a finite set and $\sim$ an equivalence relation on $X$ with distinct classes $C_1, \dots, C_m$. Then

$$|X| = |C_1| + |C_2| + \dots + |C_m| .$$

If every class has $k$ elements, then $m = |X| / k$; in particular $k$ divides $|X|$.

<!-- unit: kind=theorem id=grp.order.equivalence-from-subset check=none -->
**Theorem (relations defined by a subset of a group).** Let $G$ be a group and $H$ any subset of $G$. For $x, y \in G$ write $x \sim_H y$ when $x^{-1} y \in H$. Then

1. $\sim_H$ is reflexive if and only if $e \in H$;
2. $\sim_H$ is symmetric if and only if $h^{-1} \in H$ for every $h \in H$;
3. $\sim_H$ is transitive if and only if $hk \in H$ for all $h, k \in H$.

Hence $\sim_H$ is an equivalence relation if and only if $H$ is a subgroup of $G$, and then the class of $x$ is the left coset $xH$. So the left cosets of a subgroup partition $G$, and the subset $H$ can be read back from the relation as the class of $e$.

## Proofs

<!-- unit: kind=proof id=grp.order.classes-equal-or-disjoint.proof-common-element-links-the-classes of=grp.order.classes-equal-or-disjoint check=none -->
**Proof that classes are equal or disjoint.**

*Idea.* An element in both classes is related to $x$ and to $y$; symmetry and transitivity then link $x$ to $y$, and once $x \sim y$ every element of one class is carried into the other.

*1 ⇒ 2.* Suppose $x \sim y$. Let $z \in [y]$, so $y \sim z$. From $x \sim y$ and $y \sim z$, transitivity gives $x \sim z$, so $z \in [x]$. Hence $[y] \subseteq [x]$. By symmetry $y \sim x$, and the same argument with $x$ and $y$ exchanged gives $[x] \subseteq [y]$. So $[x] = [y]$.

*2 ⇒ 3.* By reflexivity $y \sim y$, so $y \in [y] = [x]$, and $y$ lies in $[x] \cap [y]$.

*3 ⇒ 1.* Let $z \in [x] \cap [y]$. Then $x \sim z$ and $y \sim z$ by the definition of a class. Symmetry turns the second into $z \sim y$, and transitivity applied to $x \sim z$ and $z \sim y$ gives $x \sim y$.

Two classes $[x]$ and $[y]$ either meet, and then they are equal by 3 ⇒ 1 ⇒ 2, or they are disjoint. $\blacksquare$

*Uses.* [[grp.order.equivalence-relation]].
*Packaging.* Direct; a cycle of three implications.

<!-- unit: kind=proof id=grp.order.equivalence-and-partition.proof-classes-are-blocks of=grp.order.equivalence-and-partition check=none -->
**Proof A of the theorem: build both maps and compose them.**

*Idea.* Check by hand that classes form a partition and that "same block" is an equivalence relation, then check that each composite of the two rules is the identity.

*Statement 1.* Each class $[x]$ contains $x$ by reflexivity, so it is non-empty, and every $x \in X$ lies in a class, so the union of the classes is $X$. Two different classes are disjoint by [[grp.order.classes-equal-or-disjoint]]. So $X/{\sim}$ is a partition.

*Statement 2.* Let $P$ be a partition. For $x \in X$ let $B_x$ be the block containing $x$; it exists because the blocks cover $X$, and it is unique because different blocks are disjoint. *Reflexive:* $B_x$ contains $x$ and $x$. *Symmetric:* the condition "some block contains both $x$ and $y$" does not change when $x$ and $y$ are exchanged. *Transitive:* if a block $B$ contains $x, y$ and a block $B'$ contains $y, z$, then $y \in B \cap B'$, so $B = B'$ because different blocks are disjoint, and $B$ contains $x$ and $z$. The class of $x$ under $\sim_P$ is the set of $y$ that share a block with $x$; the only block containing $x$ is $B_x$, so that class is $B_x$. Every block $B$ is non-empty, and for any $x \in B$ we have $B = B_x$. So the classes of $\sim_P$ are exactly the blocks.

*Statement 3.* Starting from a partition $P$, statement 2 says that the classes of $\sim_P$ are the blocks of $P$, so $X/{\sim_P} = P$. Starting from an equivalence relation $\sim$, we show that $\sim_{X/\sim}$ is $\sim$. If $x \sim y$ then the class $[x]$ contains $x$ and $y$, so $x \sim_{X/\sim} y$. Conversely, if some class $[z]$ contains $x$ and $y$, then $z \sim x$ and $z \sim y$, so $x \sim z$ by symmetry and $x \sim y$ by transitivity. Each composite of the two rules is the identity, so each rule is a bijection and the other is its inverse.

*Statement 4.* Suppose ${\sim} \subseteq {\approx}$. If $y \in [x]_\sim$ then $x \sim y$, so $x \approx y$ and $y \in [x]_\approx$. So $[x]_\sim \subseteq [x]_\approx$: each block of $X/{\sim}$ lies in a block of $X/{\approx}$. Conversely, suppose every class of $\sim$ lies in some class of $\approx$, and let $x \sim y$. Then $x$ and $y$ both lie in $[x]_\sim$, which lies in some class $C$ of $\approx$. Two elements of one class of $\approx$ are related by $\approx$, as shown in the proof of statement 3, so $x \approx y$. $\blacksquare$

*Uses.* [[grp.order.equivalence-relation]], [[grp.order.partition]], [[grp.order.classes-equal-or-disjoint]].
*Packaging.* Direct: two explicit maps, each composite checked to be the identity; statement 4 by double inclusion.

<!-- unit: kind=proof id=grp.order.equivalence-and-partition.proof-fibres-of-a-surjection of=grp.order.equivalence-and-partition check=none -->
**Proof B of statements 1 to 3: everything is a surjection out of $X$.**

*Idea.* An equivalence relation and a partition are each a surjection out of $X$, up to renaming the target: the relation is the kernel of the surjection and the partition is its set of fibres. One fact about surjections then does all the work.

*Step 1: a surjection gives both.* Let $f : X \to Y$ be surjective. By [[grp.order.kernel-of-a-map]], its kernel $\equiv_f$ is an equivalence relation whose classes are the non-empty fibres of $f$; since $f$ is surjective, every fibre $f^{-1}(b)$ is non-empty. The fibres form a partition of $X$: each is non-empty; two different fibres $f^{-1}(b)$ and $f^{-1}(b')$ with $b \ne b'$ are disjoint, because $f(x)$ is a single element; and each $x$ lies in the fibre $f^{-1}(f(x))$. So for a surjection, "the kernel" and "the set of fibres" are an equivalence relation and a partition, and the classes of the one are the blocks of the other.

*Step 2: from a partition to a surjection.* Let $P$ be a partition, and define $\beta : X \to P$ by letting $\beta(x)$ be the block containing $x$; there is exactly one, so $\beta$ is a map. It is surjective because blocks are non-empty, and its fibre over a block $B$ is $B$ itself. The kernel of $\beta$ is the relation "$x$ and $y$ lie in the same block", which is $\sim_P$. By Step 1, $\sim_P$ is an equivalence relation whose classes are the fibres of $\beta$, that is, the blocks of $P$. This proves statement 2 and gives $X/{\sim_P} = P$.

*Step 3: from an equivalence relation to a surjection.* Let $\sim$ be an equivalence relation and $\pi : X \to X/{\sim}$ the projection $x \mapsto [x]$, which is surjective by the definition of $X/{\sim}$. By statement 3 of [[grp.order.kernel-of-a-map]], its kernel is $\sim$. Its fibre over a class $C$ is $\lbrace x : [x] = C \rbrace$, and this is $C$: if $x \in C$, say $C = [z]$, then $z \sim x$, and [[grp.order.classes-equal-or-disjoint]] gives $[x] = [z] = C$; conversely $[x] = C$ gives $x \in [x] = C$. By Step 1 the fibres of $\pi$, which are the classes, form a partition: statement 1. The map $\beta$ of Step 2 for the partition $X/{\sim}$ sends $x$ to the class containing $x$, which is $[x]$, so $\beta = \pi$, and $\sim_{X/\sim}$, the kernel of $\beta$, is the kernel of $\pi$, which is $\sim$. With Step 2 this proves statement 3. $\blacksquare$

*Uses.* [[grp.order.kernel-of-a-map]], [[grp.order.classes-equal-or-disjoint]], [[grp.order.partition]].
*Packaging.* Direct: both directions are reduced to one statement about surjections.

**Comparing the two proofs.** Proof A checks the axioms by hand in each direction; it is self-contained and it is the proof that gives statement 4, inclusion against refinement, at no extra cost. Proof B uses one lemma, the kernel of a map, and explains why the theorem holds: an equivalence relation, a partition and a surjection out of $X$ (up to a bijection of the target, Exercise 10) are three descriptions of one thing. Proof B is the one that generalises: in group theory the surjection is a homomorphism $G \to G/N$, its kernel relation is "same coset of $N$", and its fibres are the cosets ([[grp.order.congruence-on-group]], [[grp.homs.first-isomorphism]]). The two proofs have different ideas: Proof A never mentions a map, and Proof B never checks an axiom of a partition directly.

<!-- unit: kind=proof id=grp.order.kernel-of-a-map.proof-equality-is-an-equivalence of=grp.order.kernel-of-a-map check=none -->
**Proof of the proposition on kernels.**

*Idea.* The three axioms for the kernel are the three properties of equality in $Y$, pulled back along $f$.

*Statement 1.* $f(x) = f(x)$, so $x \equiv_f x$. If $f(x) = f(y)$ then $f(y) = f(x)$. If $f(x) = f(y)$ and $f(y) = f(z)$ then $f(x) = f(z)$.

*Statement 2.* The class of $x$ is $\lbrace y : f(x) = f(y) \rbrace$, which is the fibre $f^{-1}(f(x))$ by the definition of a fibre. A fibre $f^{-1}(b)$ that is non-empty contains some $x$, so $b = f(x)$ and the fibre is the class of $x$. Every class is a fibre containing its own element, so it is non-empty.

*Statement 3.* For $x, y \in X$ we have $\pi(x) = \pi(y)$ exactly when $[x] = [y]$, and by [[grp.order.classes-equal-or-disjoint]] that holds exactly when $x \sim y$. So the kernel of $\pi$ is $\sim$. $\blacksquare$

*Uses.* [[grp.order.equivalence-relation]], and for statement 3 [[grp.order.classes-equal-or-disjoint]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.order.generated-equivalence.proof-intersect-from-above of=grp.order.generated-equivalence check=none -->
**Proof A of statements 1 to 3: intersect from above.**

*Idea.* The equivalence relations containing $R$ include the full relation $X \times X$, so there is at least one, and their intersection is the smallest.

*Statement 1.* Let $\mathcal{F}$ be a non-empty family of equivalence relations on $X$ and $E$ their intersection: $x \mathrel{E} y$ when $x \mathrel{T} y$ for every $T \in \mathcal{F}$. *Reflexive:* every $T$ contains $(x, x)$, so $E$ does. *Symmetric:* if $x \mathrel{E} y$ then $x \mathrel{T} y$, hence $y \mathrel{T} x$, for every $T$; so $y \mathrel{E} x$. *Transitive:* if $x \mathrel{E} y$ and $y \mathrel{E} z$ then for every $T$ both $x \mathrel{T} y$ and $y \mathrel{T} z$, hence $x \mathrel{T} z$; so $x \mathrel{E} z$.

*Statements 2 and 3.* Let $\mathcal{F}$ be the family of all equivalence relations on $X$ that contain $R$. It is not empty, because $X \times X$ is reflexive, symmetric and transitive and contains $R$. By statement 1 its intersection $E$ is an equivalence relation. Every member of $\mathcal{F}$ contains $R$, so $E$ contains $R$; and $E$ is contained in each member of $\mathcal{F}$ by the definition of an intersection. So $E$ is a smallest equivalence relation containing $R$. There is only one smallest: two of them would each contain the other. So $\langle R \rangle = E$. $\blacksquare$

*Uses.* [[grp.order.equivalence-relation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.order.generated-equivalence.proof-zigzags-from-below of=grp.order.generated-equivalence check=none -->
**Proof B of statements 2 and 4: build from below.**

*Idea.* "Joined by a finite zigzag" is already an equivalence relation containing $R$, and an equivalence relation containing $R$ contains every zigzag, by induction on its length.

Write $x \mathrel{Z} y$ when a zigzag of $R$-steps joins $x$ to $y$, as in statement 4.

*$Z$ is an equivalence relation containing $R$.* *Reflexive:* the zigzag with $n = 0$ joins $x$ to itself. *Symmetric:* reverse the zigzag; the condition on each step, "$x_{i-1} \mathrel{R} x_i$ or $x_i \mathrel{R} x_{i-1}$", does not change when the two ends are exchanged. *Transitive:* a zigzag from $x$ to $y$ followed by one from $y$ to $z$ is a zigzag from $x$ to $z$. *Contains $R$:* if $x \mathrel{R} y$ then $x_0 = x$, $x_1 = y$ is a zigzag with $n = 1$.

*$Z$ lies in every equivalence relation $T$ containing $R$.* We show by induction on $n$ that a zigzag $x_0, \dots, x_n$ gives $x_0 \mathrel{T} x_n$. For $n = 0$ this is $x_0 \mathrel{T} x_0$, which holds by reflexivity. Let $n \ge 1$, and assume $x_0 \mathrel{T} x_{n-1}$, by the induction hypothesis applied to the zigzag $x_0, \dots, x_{n-1}$. The last step gives $x_{n-1} \mathrel{R} x_n$ or $x_n \mathrel{R} x_{n-1}$. In the first case $x_{n-1} \mathrel{T} x_n$ because $R \subseteq T$; in the second $x_n \mathrel{T} x_{n-1}$ for the same reason, and then $x_{n-1} \mathrel{T} x_n$ by symmetry. Transitivity applied to $x_0 \mathrel{T} x_{n-1}$ and $x_{n-1} \mathrel{T} x_n$ gives $x_0 \mathrel{T} x_n$.

So $Z$ is an equivalence relation containing $R$ and lies in every such relation: it is the smallest, $Z = \langle R \rangle$. $\blacksquare$

*Uses.* [[grp.order.equivalence-relation]].
*Packaging.* Direct, with an induction on the length of the zigzag.

**Comparing the two proofs.** Proof A works for any property preserved by intersections (being a subgroup, a normal subgroup, a closed set) and needs nothing about the shape of the axioms, but it describes $\langle R \rangle$ only as an intersection of relations we cannot list. Proof B gives a description that can be computed, as in the examples and Exercise 13, and it works because each axiom asks for finitely many related pairs at a time. The same pair of proofs exists for the subgroup generated by a set: the intersection of all subgroups containing it, and the set of finite words in its elements and their inverses ([[grp.foundations.generated-subgroup]]). The general pattern is [[grp.order.generated-from-below]]. Together, the two proofs show that the intersection of statement 3 and the zigzag relation of statement 4 are the same relation.

<!-- unit: kind=proof id=grp.order.counting-by-classes.proof-disjoint-union of=grp.order.counting-by-classes check=none -->
**Proof of counting by classes.**

*Idea.* The classes are pairwise disjoint and cover $X$, so their sizes add up to $|X|$.

By [[grp.order.equivalence-and-partition]], statement 1, the classes $C_1, \dots, C_m$ form a partition of $X$: each element of $X$ lies in exactly one of them. So counting the elements of $X$ one class at a time counts each element exactly once, and $|X| = |C_1| + \dots + |C_m|$. If every $|C_i|$ equals $k$, the sum is $mk$, so $m = |X|/k$. $\blacksquare$

*Uses.* [[grp.order.equivalence-and-partition]].
*Packaging.* Direct.

No proof by a different idea is offered: every proof of this statement sorts the elements of $X$ by their class. What changes from one application to the next is the relation chosen, and all the work lies there (the examples on $C_{12}$ and on pairing $x$ with $x^{-1}$, and Exercises 15 and 16).

<!-- unit: kind=proof id=grp.order.equivalence-from-subset.proof-match-axiom-with-axiom of=grp.order.equivalence-from-subset check=none -->
**Proof of the theorem on relations defined by a subset.**

*Idea.* The relation does not change under left multiplication: $x \sim_H y$ exactly when $gx \sim_H gy$, because $(gx)^{-1}(gy) = x^{-1} y$. So each property can be tested at pairs that start at $e$, where "$e \sim_H h$" says "$h \in H$"; each property of the relation then reads as one property of $H$.

*1.* If $\sim_H$ is reflexive then $e \sim_H e$, that is $e^{-1} e = e \in H$. Conversely, if $e \in H$ then $x^{-1} x = e \in H$ for every $x$, so $x \sim_H x$.

*2.* Suppose $\sim_H$ is symmetric and let $h \in H$. Then $e \sim_H h$, since $e^{-1} h = h$; symmetry gives $h \sim_H e$, that is $h^{-1} e = h^{-1} \in H$. Conversely, suppose $H$ is closed under inverses and $x \sim_H y$. Then $y^{-1} x = (x^{-1} y)^{-1}$ by [[grp.foundations.inverse-of-product]], and this lies in $H$, so $y \sim_H x$.

*3.* Suppose $\sim_H$ is transitive and let $h, k \in H$. Then $e \sim_H h$ (as $e^{-1} h = h$) and $h \sim_H hk$ (as $h^{-1} hk = k$), so transitivity gives $e \sim_H hk$, that is $hk \in H$. Conversely, suppose $H$ is closed under products, $x \sim_H y$ and $y \sim_H z$. Then $x^{-1} z = (x^{-1} y)(y^{-1} z)$ is a product of two elements of $H$, so it lies in $H$ and $x \sim_H z$.

*The consequences.* By 1 to 3, $\sim_H$ is an equivalence relation exactly when $H$ contains $e$ and is closed under inverses and products. If so, $H$ is non-empty and the subgroup test ([[grp.foundations.subgroup]]) makes it a subgroup; conversely a subgroup contains $e$ ([[grp.foundations.subgroup-identity]]) and is closed under inverses and products. When $H$ is a subgroup, the class of $x$ is $\lbrace y : x^{-1} y \in H \rbrace$. Writing $h = x^{-1} y$, the condition says $y = xh$ with $h \in H$, so the class is $xH$. The class of $e$ is $eH = H$. $\blacksquare$

*Uses.* [[grp.foundations.group]], [[grp.foundations.inverse-of-product]], [[grp.foundations.subgroup]], [[grp.foundations.subgroup-identity]].
*Packaging.* Direct; three equivalences, each proved in both directions.

Note what is used where: reflexivity needs only $e \in H$, symmetry only inverses, transitivity only products. The left-multiplication idea needs only the group axioms of $G$, not anything of $H$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.order.eg-left-and-right-cosets-in-s3 check=script -->
**Example (one subgroup, two partitions).** Let $H = \lbrace e, (1\,2) \rbrace$ in $S_3$. By [[grp.order.equivalence-from-subset]], "$x^{-1} y \in H$" is an equivalence relation whose classes are the left cosets $xH$. Computing right to left, $(1\,3)(1\,2) = (1\,2\,3)$ and $(2\,3)(1\,2) = (1\,3\,2)$, so the left cosets are

$$H, \qquad \lbrace (1\,3),\ (1\,2\,3) \rbrace, \qquad \lbrace (2\,3),\ (1\,3\,2) \rbrace .$$

The relation "$x y^{-1} \in H$" is also an equivalence relation (Exercise 8), with the right cosets $Hx$ as classes. Since $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,2)(2\,3) = (1\,2\,3)$, the right cosets are

$$H, \qquad \lbrace (1\,3),\ (1\,3\,2) \rbrace, \qquad \lbrace (2\,3),\ (1\,2\,3) \rbrace .$$

Both partitions have three blocks of two elements, and they are different partitions, so by [[grp.order.equivalence-and-partition]] they come from different relations: $(1\,3)$ and $(1\,2\,3)$ are in the same left coset and not in the same right coset. For the subgroup $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ the two partitions coincide; Exercise 8 says exactly when this happens.

<!-- unit: kind=example id=grp.order.eg-rotations-of-the-square check=script -->
**Example (orbits as classes).** Label the corners of a square $1, 2, 3, 4$ in order round it, and let the rotation group $C_4 = \lbrace e, r, r^2, r^3 \rbrace$ act, with $r = (1\,2\,3\,4)$ the quarter turn. Call two objects related when some rotation carries one to the other; this is an equivalence relation whose classes are the orbits ([[grp.actions.orbits-partition]]).

- *On the corners:* $r$ carries $1$ to $2$, $3$ and $4$ in turn, so there is one class, all four corners.
- *On the two diagonals* $d_1$ (joining $1$ and $3$) and $d_2$ (joining $2$ and $4$): $r$ carries $d_1$ to $d_2$, and $r^2$ carries each diagonal to itself. One class of two.
- *On the six pairs of corners:* the four sides form one class, since $r$ carries each side to the next; the two diagonals form another, since a rotation carries a diagonal to a diagonal. The sizes add up: $4 + 2 = 6$, as [[grp.order.counting-by-classes]] requires.

<!-- unit: kind=example id=grp.order.eg-same-cyclic-subgroup-in-c12 check=script -->
**Example (generating the same cyclic subgroup).** On a group, call $x$ and $y$ related when $\langle x \rangle = \langle y \rangle$. This is the kernel of the map $x \mapsto \langle x \rangle$ from the group to its set of subgroups, so it is an equivalence relation by [[grp.order.kernel-of-a-map]]. In $C_{12} = \langle g \rangle$ the classes are

$$\lbrace e \rbrace,\quad \lbrace g^6 \rbrace,\quad \lbrace g^4, g^8 \rbrace,\quad \lbrace g^3, g^9 \rbrace,\quad \lbrace g^2, g^{10} \rbrace,\quad \lbrace g, g^5, g^7, g^{11} \rbrace .$$

The class of $x$ is the set of generators of $\langle x \rangle$, so there is one class for each subgroup, that is for each divisor $d$ of $12$, and it has $\varphi(d)$ elements ([[grp.foundations.generators-of-cyclic]]). Counting by classes ([[grp.order.counting-by-classes]]) gives

$$12 = \varphi(1) + \varphi(2) + \varphi(3) + \varphi(4) + \varphi(6) + \varphi(12) = 1 + 1 + 2 + 2 + 2 + 4 ,$$

the case $n = 12$ of [[grp.foundations.totient-sum]].

<!-- unit: kind=example id=grp.order.eg-element-and-inverse check=script -->
**Example (an element and its inverse).** On any group, let $x \sim y$ when $y = x$ or $y = x^{-1}$. *Reflexive:* $y = x$ is allowed. *Symmetric:* if $y = x^{-1}$ then $x = y^{-1}$. *Transitive:* if $y \in \lbrace x, x^{-1} \rbrace$ then $\lbrace y, y^{-1} \rbrace = \lbrace x, x^{-1} \rbrace$, so $z \in \lbrace y, y^{-1} \rbrace$ gives $z \in \lbrace x, x^{-1} \rbrace$. The class of $x$ is $\lbrace x, x^{-1} \rbrace$, which has one element when $x^2 = e$ and two otherwise. In $C_7 = \langle a \rangle$ the classes are $\lbrace e \rbrace$, $\lbrace a, a^6 \rbrace$, $\lbrace a^2, a^5 \rbrace$, $\lbrace a^3, a^4 \rbrace$. In $S_3$ they are $\lbrace e \rbrace$, $\lbrace (1\,2) \rbrace$, $\lbrace (1\,3) \rbrace$, $\lbrace (2\,3) \rbrace$ and $\lbrace (1\,2\,3), (1\,3\,2) \rbrace$. Counting by classes, the order of a finite group is the number of solutions of $x^2 = e$ plus twice the number of two-element classes; Exercise 15 draws the consequences.

<!-- unit: kind=example id=grp.order.eg-cycles-as-classes check=script -->
**Example (the cycles of a permutation).** Let $s = (1\,4\,2)(3\,6)$ in $S_7$, and let $R$ be the relation $i \mathrel{R} s(i)$ on the set with elements $1, \dots, 7$. The equivalence relation $\langle R \rangle$ it generates has the classes

$$\lbrace 1, 2, 4 \rbrace, \qquad \lbrace 3, 6 \rbrace, \qquad \lbrace 5 \rbrace, \qquad \lbrace 7 \rbrace,$$

the cycles of $s$, fixed points included. By [[grp.order.generated-equivalence]], statement 4, $i \mathrel{\langle R \rangle} j$ when a zigzag of steps $k \to s(k)$ or $s(k) \to k$ leads from $i$ to $j$, that is when $j = s^m(i)$ for some integer $m$: a forward step applies $s$ and a backward step applies $s^{-1}$. So $\langle R \rangle$ is the orbit relation of the cyclic group $\langle s \rangle$ acting on the points ([[grp.actions.orbits-partition]]). In the same way, the orbit relation of any group generated by a set $S$ of permutations is the equivalence relation generated by the pairs $(i, t(i))$ with $t \in S$.

<!-- unit: kind=example id=grp.order.eg-relations-that-fail check=script -->
**Non-examples.** (a) On the positive integers, "$x$ divides $y$" is reflexive and transitive but not symmetric: $1$ divides $2$ and $2$ does not divide $1$. It is a partial order. (b) On the elements of $C_6 = \langle g \rangle$ other than $e$, let $x \sim y$ when the orders $|x|$ and $|y|$ have a common factor greater than $1$. It is reflexive and symmetric, and not transitive: $|g^3| = 2$, $|g| = 6$ and $|g^2| = 3$, so $g^3 \sim g$ and $g \sim g^2$, but $2$ and $3$ have no common factor greater than $1$.

<!-- unit: kind=example id=grp.order.eg-partitions-of-a-three-set check=script -->
**Example (the five partitions of a three-element set).** The set with elements $1, 2, 3$ has five partitions. Ordered by refinement, from finest to coarsest:

| Level | Partitions |
|---|---|
| finest | $\lbrace 1 \rbrace, \lbrace 2 \rbrace, \lbrace 3 \rbrace$ |
| middle | $\lbrace 1, 2 \rbrace, \lbrace 3 \rbrace$; $\ \lbrace 1, 3 \rbrace, \lbrace 2 \rbrace$; $\ \lbrace 2, 3 \rbrace, \lbrace 1 \rbrace$ |
| coarsest | $\lbrace 1, 2, 3 \rbrace$ |

The finest refines every partition and every partition refines the coarsest; no two of the three middle partitions refine one another, since each has a two-element block that lies in no block of the others. By [[grp.order.equivalence-and-partition]], statement 4, this is also the set of the five equivalence relations ordered by inclusion: equality at the bottom and the full relation at the top.

Each partition is the set of orbits of a subgroup of $S_3$ acting on the three points: the trivial subgroup gives the finest; $\lbrace e, (1\,2) \rbrace$, $\lbrace e, (1\,3) \rbrace$ and $\lbrace e, (2\,3) \rbrace$ give the middle three; $A_3$ and $S_3$ both give the coarsest. So the rule "subgroup to its orbit partition" sends the six subgroups onto the five partitions, keeps inclusion (a larger subgroup has coarser orbits), and is not injective.

<!-- unit: kind=false-statement id=grp.order.false-symmetric-transitive-reflexive check=script -->
**False: "a symmetric and transitive relation is reflexive."**

*Why it is tempting.* There is a two-line argument: from $x \sim y$, symmetry gives $y \sim x$, and transitivity applied to $x \sim y$ and $y \sim x$ gives $x \sim x$.

*Witness.* The empty relation on a set with one element $a$. It is symmetric and transitive because there are no related pairs to test, and it is not reflexive because $a \not\sim a$. No smaller witness exists: on the empty set every relation is reflexive. A witness on a familiar set: $xy > 0$ on $\mathbb{Z}$ is symmetric and transitive (if $xy > 0$ and $yz > 0$ then $x$, $y$, $z$ are non-zero of one sign), and $0 \cdot 0 = 0$.

*Where the argument fails.* At its first word: it needs some $y$ with $x \sim y$, and there may be none. What the argument does prove is that a symmetric and transitive relation is reflexive at every $x$ that is related to something; it is an equivalence relation on that subset. For the relation $\sim_H$ of [[grp.order.equivalence-from-subset]] with $H$ empty, nothing is related to anything, and indeed that relation is symmetric and transitive and not reflexive.

<!-- unit: kind=false-statement id=grp.order.false-two-axioms-give-classes check=script -->
**False: "two of the three axioms are enough for the sets $[x]$ to partition $X$."** (Each hypothesis of [[grp.order.classes-equal-or-disjoint]], dropped in turn.)

*Why it is tempting.* The sets $[x] = \lbrace y : x \sim y \rbrace$ can be formed for any relation, and in most first examples they do form a partition.

*Witnesses.* *Without transitivity:* on the set with elements $1, 2, 3$, let each element be related to itself and let $1 \sim 2$, $2 \sim 1$, $2 \sim 3$, $3 \sim 2$. This is reflexive and symmetric. The sets are $[1] = \lbrace 1, 2 \rbrace$, $[2] = \lbrace 1, 2, 3 \rbrace$ and $[3] = \lbrace 2, 3 \rbrace$: they meet without being equal. No set with fewer than three elements will do, since a reflexive and symmetric relation on one or two points is equality or the full relation, both transitive. *Without symmetry:* $\le$ on the set with elements $1, 2$ is reflexive and transitive, and $[1] = \lbrace 1, 2 \rbrace$, $[2] = \lbrace 2 \rbrace$ meet without being equal. *Without reflexivity:* the empty relation on a one-element set gives $[a] = \varnothing$, which is not allowed as a block, and the sets $[x]$ do not cover $X$.

*Where the argument fails.* In the proof [[grp.order.classes-equal-or-disjoint.proof-common-element-links-the-classes]], step 3 ⇒ 1 turns $y \sim z$ into $z \sim y$ (symmetry) and then chains $x \sim z \sim y$ (transitivity); step 2 ⇒ 3 and the covering of $X$ use $x \in [x]$ (reflexivity). Each witness breaks exactly the step that uses the missing axiom.

<!-- unit: kind=false-statement id=grp.order.false-union-of-equivalences check=script -->
**False: "the union of two equivalence relations is an equivalence relation."**

*Why it is tempting.* The union of two reflexive relations is reflexive and the union of two symmetric relations is symmetric, and the intersection of two equivalence relations is one.

*Witness.* On the set with elements $1, 2, 3$, take the relation with blocks $\lbrace 1, 2 \rbrace, \lbrace 3 \rbrace$ and the relation with blocks $\lbrace 1 \rbrace, \lbrace 2, 3 \rbrace$. Their union relates $1$ to $2$ and $2$ to $3$, but not $1$ to $3$. On a set with at most two elements the statement is true: the only equivalence relations there are equality and the full relation, and the union of two of these is one of them.

*Where the argument fails.* Transitivity: a pair from the first relation followed by a pair from the second is a chain of two steps from different relations, and neither relation contains its result. The smallest equivalence relation containing the union is the one it generates, made of zigzags ([[grp.order.generated-equivalence]]). In a group, the union of $\sim_H$ and $\sim_K$ is $\sim_{H \cup K}$, which by [[grp.order.equivalence-from-subset]] is an equivalence relation exactly when $H \cup K$ is a subgroup, that is when one of $H$, $K$ contains the other ([[grp.foundations.union-of-two-subgroups]]).

<!-- unit: kind=false-statement id=grp.order.false-commuting-is-transitive check=script -->
**False: "'$x$ commutes with $y$' is an equivalence relation on a group."**

*Why it is tempting.* It is reflexive ($xx = xx$) and symmetric (the condition $xy = yx$ reads the same both ways), and in every abelian group it relates everything to everything.

*Witness.* In $S_3$: $(1\,2)$ commutes with $e$ and $e$ commutes with $(1\,3)$, but $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$. No smaller group will do, since every group of order less than $6$ is abelian ([[grp.classification.order-up-to-7]]).

*Where the argument fails.* Transitivity, at the identity: $e$ commutes with every element, so if the relation were transitive, any $x$ and $y$ would commute, through $x \sim e \sim y$. So the relation is transitive exactly when the group is abelian.

<!-- unit: kind=false-statement id=grp.order.false-class-of-identity-is-subgroup check=script -->
**False: "for an equivalence relation on a group, the class of the identity is a subgroup."**

*Why it is tempting.* It holds for every relation $\sim_H$ (the class of $e$ is $H$), for conjugacy (the class of $e$ is $\lbrace e \rbrace$), and for the kernel of a homomorphism (the class of $e$ is the kernel).

*Witness.* $C_3 = \lbrace e, a, a^2 \rbrace$ with the partition into blocks $\lbrace e, a \rbrace$ and $\lbrace a^2 \rbrace$. The class of $e$ is $\lbrace e, a \rbrace$, which is not closed under products: $a \cdot a = a^2$. No smaller group will do: a group of order $1$ has one partition, and on a group of order $2$ the class of $e$ is $\lbrace e \rbrace$ or the whole group, both subgroups.

*Where the argument fails.* An equivalence relation on a group is a relation on its underlying set, and nothing ties it to the multiplication. The class of $e$ is a subgroup when the relation is compatible with multiplication on one side, $x \sim y \Rightarrow gx \sim gy$; then it is $\sim_H$ for $H$ the class of $e$. With compatibility on both sides the class of $e$ is a normal subgroup ([[grp.order.congruence-on-group]]).

<!-- unit: kind=false-statement id=grp.order.false-sharing-a-power check=script -->
**False: "on the elements of a group other than $e$, the relation '$\langle x \rangle \cap \langle y \rangle \ne \lbrace e \rbrace$' is an equivalence relation."**

*Why it is tempting.* It is reflexive (for $x \ne e$, $\langle x \rangle$ contains $x$) and symmetric, and in a cyclic group of prime power order it is transitive, because there the non-trivial subgroups form a chain and all contain the subgroup of order $p$.

*Witness.* $C_6 = \langle g \rangle$ with $x = g^3$ of order $2$, $y = g$ of order $6$ and $z = g^2$ of order $3$. Then $\langle x \rangle \cap \langle y \rangle = \langle g^3 \rangle$ and $\langle y \rangle \cap \langle z \rangle = \langle g^2 \rangle$ are not trivial, but $\langle x \rangle \cap \langle z \rangle = \lbrace e \rbrace$, since the two have orders $2$ and $3$.

*No smaller group works.* Suppose $x \sim y$ and $y \sim z$. If $|y|$ is a power of a prime $p$, the subgroups of $\langle y \rangle$ form a chain ([[grp.foundations.chain-of-subgroups-cyclic]]), so the two non-trivial subgroups $\langle x \rangle \cap \langle y \rangle$ and $\langle y \rangle \cap \langle z \rangle$ both contain the smallest non-trivial subgroup of $\langle y \rangle$, and so $\langle x \rangle \cap \langle z \rangle$ is not trivial. So a witness needs an element $y$ whose order has two different prime factors, hence $|y| \ge 6$ and the group has order at least $6$.

*Where the argument fails.* Transitivity: $x$ and $z$ each share a non-trivial part with $y$, but different parts, the subgroups of orders $2$ and $3$ of $\langle y \rangle$.

## Exercises

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.01 form=compute marking=rule level=1 check=script -->
**Exercise 1.** For each relation, say which of reflexive, symmetric and transitive it is, with a witness for each property that fails.

(a) On $\mathbb{Z}$: $x - y$ is even.
(b) On $\mathbb{Z}$: $|x - y| \le 1$.
(c) On $\mathbb{Z}$: $x \le y$.
(d) On $\mathbb{Z}$: $xy > 0$.
(e) On a group $G$: $xy = yx$.
(f) On a group $G$: $|x| = |y|$.
(g) On a group $G \ne \lbrace e \rbrace$: $y$ is a power of $x$.
(h) On the subgroups of a group: $K = gHg^{-1}$ for some $g$.
(i) On the subgroups of a group: $H$ is isomorphic to $K$.
(j) On the subgroups of a group $G \ne \lbrace e \rbrace$: $H \subseteq K$.

<details>
<summary>Solution</summary>

**Answer.** Equivalence relations: (a), (f), (h), (i). Reflexive and symmetric only: (b), and (e) unless $G$ is abelian. Reflexive and transitive only: (c), (g), (j). Symmetric and transitive only: (d).

(a) $x - x = 0$ is even; $y - x = -(x - y)$; $x - z = (x - y) + (y - z)$. All three.
(b) Reflexive and symmetric; not transitive: $0 \sim 1$ and $1 \sim 2$ but $|0 - 2| = 2$.
(c) Reflexive and transitive; not symmetric: $0 \le 1$ and not $1 \le 0$.
(d) Symmetric, and transitive because $xy > 0$ and $yz > 0$ force $x$, $y$, $z$ to be non-zero of one sign; not reflexive, since $0 \cdot 0 = 0$.
(e) Reflexive and symmetric; transitive only when $G$ is abelian ([[grp.order.false-commuting-is-transitive]]); witness in $S_3$: $(1\,2) \sim e \sim (1\,3)$.
(f) The kernel of the map $x \mapsto |x|$, so an equivalence relation by [[grp.order.kernel-of-a-map]].
(g) Reflexive ($x = x^1$) and transitive (if $y = x^a$ and $z = y^b$ then $z = x^{ab}$). Not symmetric: for $x \ne e$, the identity $e = x^0$ is a power of $x$, but $x$ is not a power of $e$.
(h) $H = eHe^{-1}$; if $K = gHg^{-1}$ then $H = g^{-1} K g$; if also $L = kKk^{-1}$ then $L = (kg) H (kg)^{-1}$. All three ([[grp.cosets.conjugate-subgroup]]).
(i) The identity map, the inverse of an isomorphism and the composite of two isomorphisms are isomorphisms. All three.
(j) Reflexive and transitive; not symmetric: $\lbrace e \rbrace \subseteq G$ and $G \not\subseteq \lbrace e \rbrace$.

**Techniques.** None from the registry. Each property is tested against its definition, and each failure is shown by one instance.

**Where else.** Relation (g) is a preorder, and the equivalence relation it induces, "each is a power of the other", is "$\langle x \rangle = \langle y \rangle$" ([[grp.order.eg-same-cyclic-subgroup-in-c12]], [[grp.order.preorder-quotient]]). Relation (j) is the order of the subgroup lattice ([[lesson.grp.foundations.subgroup-lattice]]). Exercise 18 compares the classes of (h) and (i).

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.02 form=compute marking=rule level=2 check=script -->
**Exercise 2.** Let $D_4$ be the symmetries of a square with corners $1, 2, 3, 4$ in order, $r = (1\,2\,3\,4)$ and $s = (2\,4)$, and let $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = ijk = -1$.

(a) List the conjugacy classes of $D_4$ and of $Q_8$.
(b) List the classes of the relation "$|x| = |y|$" on $D_4$ and on $Q_8$.
(c) Show that in every group the partition into conjugacy classes refines the partition by order.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_4$: $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$, $\lbrace rs, r^3 s \rbrace$. $Q_8$: $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$.
(b) $D_4$: $\lbrace e \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace r^2, s, rs, r^2 s, r^3 s \rbrace$. $Q_8$: $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i, \pm j, \pm k \rbrace$.

(a) In $D_4$, $s r s^{-1} = r^{-1} = r^3$, so $r \sim r^3$. Also $r s r^{-1} = r^2 s$, because $s r^{-1} = r s$; and $r (rs) r^{-1} = r^2 s r^{-1} = r^3 s$. The element $r^2$ commutes with $r$ and with $s$, so with everything, and is conjugate only to itself; so is $e$. The relation is an equivalence relation, so its classes partition $D_4$ ([[grp.order.equivalence-and-partition]]); the five sets above cover the eight elements, each is contained in one class by the computations, and no two can be merged: conjugation preserves the order of an element ([[grp.foundations.order-invariants]]), which separates $\lbrace r, r^3 \rbrace$ from the rest, and the conjugates of $s$ are only $s$ and $r^2 s$: from $s r^{-1} = r s$ we get $s r^{-k} = r^k s$, so $r^k s r^{-k} = r^{2k} s$ and $(r^k s) s (r^k s)^{-1} = r^k s r^{-k} = r^{2k} s$, and $r^{2k} s$ is $s$ or $r^2 s$. The same computation with $rs$ in place of $s$ gives the conjugates $rs$ and $r^3 s$. In $Q_8$, $\pm 1$ commute with everything. Also $j i j^{-1} = j i (-j) = -(ji) j = k j = -i$, so $i \sim -i$, and in the same way $j \sim -j$ and $k \sim -k$. Elements of order $4$ in different pairs are not conjugate, because $x \mapsto gxg^{-1}$ maps $\lbrace i, -i \rbrace$ to $\lbrace gig^{-1}, -gig^{-1} \rbrace$, and $g i g^{-1}$ is $i$ for $g \in \lbrace \pm 1, \pm i \rbrace$ and $-i$ for $g \in \lbrace \pm j, \pm k \rbrace$; so the class of $i$ is $\lbrace \pm i \rbrace$, and the same computation with $j$ or $k$ in place of $i$ gives $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$.

(b) Read off the orders: in $D_4$, $r$ and $r^3$ have order $4$, and $r^2$ and the four reflections have order $2$. In $Q_8$, $-1$ has order $2$ and the other six non-identity elements have order $4$.

(c) Conjugate elements have the same order ([[grp.foundations.order-invariants]]), so "conjugate" is contained in "same order", and statement 4 of [[grp.order.equivalence-and-partition]] turns this inclusion into refinement. The refinement is strict in both groups here: conjugacy has five classes and order has three.

**Techniques.** None from the registry. The classes are computed from the definition, and part (c) applies statement 4 of the theorem.

**Where else.** The two groups have the same class sizes $1, 1, 2, 2, 2$ and different numbers of elements of order $2$, so the class sizes alone do not tell them apart ([[grp.zoo.d4]], [[grp.zoo.q8]]). Class sizes are the subject of [[grp.actions.class-equation]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.03 form=find-flaw marking=rule level=1 check=none -->
**Exercise 3.** The argument below claims that every symmetric and transitive relation $\sim$ on a set $X$ is reflexive. Exactly one step is wrong. Which one, and why? Then say for which $x$ the conclusion $x \sim x$ does hold, and find that set for the relation $xy > 0$ on $\mathbb{Z}$.

> Let $x \in X$.
> (1) Choose $y \in X$ with $x \sim y$.
> (2) By symmetry, $y \sim x$.
> (3) By transitivity, applied to $x \sim y$ and $y \sim x$, we get $x \sim x$.
> (4) Since $x$ was arbitrary, $\sim$ is reflexive.

<details>
<summary>Solution</summary>

**Answer.** Step (1): there may be no $y$ with $x \sim y$.

Steps (2) and (3) are correct uses of the axioms, and step (4) is correct if steps (1) to (3) hold for every $x$. Step (1) assumes that $x$ is related to something, which nothing in the hypotheses provides. The argument proves exactly this: $x \sim x$ holds for every $x$ that is related to at least one element. For $xy > 0$ on $\mathbb{Z}$ these are the non-zero integers, since $x \cdot x > 0$ for $x \ne 0$ and $0$ is related to nothing.

**Techniques.** None from the registry. Each step is tested against the hypotheses and the axioms used.

**Where else.** [[grp.order.false-symmetric-transitive-reflexive]] gives the smallest witness. The same gap, an unproved "choose an element with the property", is the flaw to look for in arguments about the empty set, the empty relation and the empty subset $H$ in [[grp.order.equivalence-from-subset]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.04 form=order-lines marking=rule level=1 check=none -->
**Exercise 4.** Let $\sim$ be an equivalence relation on $X$. The lines below, in the right order, prove that if $[x]$ and $[y]$ have a common element then $[x] = [y]$. Two lines do not belong. Give the order, and name the two lines that do not belong.

- **A.** Let $z$ be an element of both $[x]$ and $[y]$.
- **B.** By the definition of a class, $x \sim z$ and $y \sim z$.
- **C.** By symmetry $z \sim y$, and then transitivity, applied to $x \sim z$ and $z \sim y$, gives $x \sim y$.
- **D.** Let $w \in [y]$, so $y \sim w$. Transitivity, applied to $x \sim y$ and $y \sim w$, gives $x \sim w$, so $w \in [x]$. Hence $[y] \subseteq [x]$.
- **E.** Symmetry turns $x \sim y$ into $y \sim x$, and the argument of the line before, with $x$ and $y$ exchanged, gives $[x] \subseteq [y]$.
- **F.** So $[x] = [y]$.
- **G.** By reflexivity $x \sim x$, so $x \in [x]$ and $[x]$ is not empty.
- **H.** By transitivity, applied to $x \sim z$ and $y \sim z$, we get $x \sim y$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F. Lines G and H do not belong.

A introduces $z$; B unpacks what $z$ lying in both classes means; C derives $x \sim y$; D uses $x \sim y$ for one inclusion; E refers to "the line before" and gives the other; F concludes. Line G is true but not used: the hypothesis already provides an element of $[x]$. Line H is wrong: transitivity chains $x \sim z$ with a statement that starts at $z$, and $y \sim z$ starts at $y$; symmetry is needed first, which is what line C does.

**Techniques.** None from the registry. The order is forced by which line introduces or uses each fact.

**Where else.** This is [[grp.order.classes-equal-or-disjoint.proof-common-element-links-the-classes]]. Proving an equality of sets by two inclusions is the pattern of statement 4 in [[grp.order.equivalence-and-partition.proof-classes-are-blocks]] and of [[grp.order.generated-equivalence.proof-zigzags-from-below]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.05 form=true-false marking=rule level=1 check=script -->
**Exercise 5.** True or false? Give a proof or a witness.

(a) A relation that is reflexive, symmetric and antisymmetric is equality.
(b) A relation that is symmetric and antisymmetric is equality.
(c) For a partial order $\le$, the relation "$x \le y$ and $y \le x$" is equality.
(d) For a relation $\preceq$ that is reflexive and transitive, the relation "$x \preceq y$ and $y \preceq x$" is an equivalence relation.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) True.

(a) If $x \sim y$ then $y \sim x$ by symmetry, so $x = y$ by antisymmetry. So $\sim$ relates only equal elements, and by reflexivity it relates every element to itself: it is equality.

(b) The empty relation on a one-element set is symmetric and antisymmetric (nothing to test) and is not equality. The argument of (a) shows that a symmetric and antisymmetric relation is contained in equality; reflexivity is what makes it all of equality.

(c) "$x \le y$ and $y \le x$" gives $x = y$ by antisymmetry, and conversely $x \le x$ by reflexivity.

(d) Write $x \approx y$ for "$x \preceq y$ and $y \preceq x$". Reflexive: $x \preceq x$ twice. Symmetric: the definition is symmetric in $x$ and $y$. Transitive: from $x \preceq y \preceq z$ and $z \preceq y \preceq x$, transitivity of $\preceq$ gives $x \preceq z$ and $z \preceq x$.

**Techniques.** None from the registry. Each part combines the axioms directly.

**Where else.** Part (d) on the relation "$y$ is a power of $x$" of Exercise 1(g) gives "$\langle x \rangle = \langle y \rangle$", and in general it is the first step of [[grp.order.preorder-quotient]]: a preorder becomes a partial order on the classes of $\approx$. Partial orders are the subject of [[grp.order.poset]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.06 form=example-hunt marking=rule level=2 check=script -->
**Exercise 6.** The three properties reflexive, symmetric and transitive can hold or fail in $2^3 = 8$ combinations. For each combination, find a relation with exactly those properties on a set with as few elements as possible, and say why no smaller set will do.

<details>
<summary>Solution</summary>

**Answer.** Writing R, S, T for the properties that hold and the set as $\lbrace 1 \rbrace$, $\lbrace 1, 2 \rbrace$ or $\lbrace 1, 2, 3 \rbrace$:

| Properties | Smallest size | A witness |
|---|---|---|
| R, S, T | 1 | equality on $\lbrace 1 \rbrace$ |
| S, T only | 1 | the empty relation on $\lbrace 1 \rbrace$ |
| R, T only | 2 | $1 \sim 1$, $2 \sim 2$, $1 \sim 2$ |
| T only | 2 | $1 \sim 2$ alone |
| S only | 2 | $1 \sim 2$ and $2 \sim 1$ |
| R, S only | 3 | equality together with $1 \sim 2$, $2 \sim 1$, $2 \sim 3$, $3 \sim 2$ |
| R only | 3 | equality together with $1 \sim 2$, $2 \sim 3$ |
| none | 3 | $1 \sim 2$, $2 \sim 3$ |

So sets of size $1$ realise two combinations, size at most $2$ five, and size at most $3$ all eight.

*Why the witnesses work.* "S only": $1 \sim 2$ and $2 \sim 1$ would force $1 \sim 1$ by transitivity, which is missing. "R only": $1 \sim 2 \sim 3$ without $1 \sim 3$, and $2 \sim 1$ missing. "None": $1 \not\sim 1$, $2 \not\sim 1$, and $1 \sim 2 \sim 3$ without $1 \sim 3$. The others are checked the same way.

*Why no smaller set.* The empty set has one relation, the empty one, which has all three properties. A one-element set has two relations: empty (S, T) and full (R, S, T). On two points, a relation that fails transitivity must contain a chain $a \sim b \sim c$ without $a \sim c$; with two points the chain is $1 \sim 2 \sim 1$ or $2 \sim 1 \sim 2$ with $1 \not\sim 1$ or $2 \not\sim 2$, so it fails reflexivity and contains both $1 \sim 2$ and $2 \sim 1$, so it is symmetric. Hence on two points "not T" forces "S, not R": the combinations "R, S only", "R only" and "none" need three points.

**Techniques.** None from the registry. Witnesses are built one pair at a time, and the lower bounds come from listing the few relations on small sets.

**Where else.** Showing that axioms are independent by giving a model of all but one is the method behind [[grp.foundations.left-axioms-suffice]] and its failures for mixed one-sided axioms. The false statements [[grp.order.false-symmetric-transitive-reflexive]] and [[grp.order.false-two-axioms-give-classes]] use the rows "S, T only", "R, S only" and "R, T only".

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.07 form=compute marking=rule level=2 check=script -->
**Exercise 7.**

(a) How many equivalence relations are there on a set with $n$ elements, for $n = 1, 2, 3, 4, 5$?
(b) List the equivalence relations on the set with elements $1, 2, 3, 4$ that have two classes of two elements each.
(c) How many equivalence relations on a set with six elements have three classes of two elements each?
(d) Give a formula for the number of equivalence relations on a set with $n$ elements whose classes have prescribed sizes $k_1, \dots, k_m$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1, 2, 5, 15, 52$. (b) The partitions $\lbrace 1, 2 \rbrace \lbrace 3, 4 \rbrace$, $\lbrace 1, 3 \rbrace \lbrace 2, 4 \rbrace$, $\lbrace 1, 4 \rbrace \lbrace 2, 3 \rbrace$: three. (c) $15$. (d) $\dfrac{n!}{k_1! \cdots k_m! \cdot c_1! \, c_2! \cdots}$, where $c_j$ is the number of the $k_i$ equal to $j$.

By [[grp.order.equivalence-and-partition]] we may count partitions instead of relations.

(a) Let $B_n$ be the number of partitions of an $n$-element set, with $B_0 = 1$ (the empty partition). A partition of a set with $n + 1$ elements is given by choosing the other members of the block of the last element, $j$ of the remaining $n$ (in $\binom{n}{j}$ ways), and a partition of the $n - j$ elements left. So $B_{n+1} = \sum_{j=0}^{n} \binom{n}{j} B_{n-j}$. This gives $B_1 = 1$, $B_2 = 1 + 1 = 2$, $B_3 = 2 + 2 + 1 = 5$, $B_4 = 5 + 3 \cdot 2 + 3 \cdot 1 + 1 = 15$ and $B_5 = 15 + 4 \cdot 5 + 6 \cdot 2 + 4 \cdot 1 + 1 = 52$.

(b) The partner of $1$ can be $2$, $3$ or $4$, and the other two elements form the second block.

(c) The partner of the smallest element: $5$ choices. The partner of the smallest element left: $3$ choices. The last two form a block. $5 \cdot 3 \cdot 1 = 15$.

(d) Write the $n$ elements in a row ($n!$ ways) and cut the row into consecutive pieces of sizes $k_1, \dots, k_m$ in that order. Every partition with the prescribed sizes arises, and it arises once for each way of reordering the elements inside each block ($k_1! \cdots k_m!$) and of permuting among themselves the blocks of equal size ($c_1! c_2! \cdots$). Dividing gives the formula. For (b): $4!/(2!\,2!\,2!) = 3$; for (c): $6!/(2!\,2!\,2!\,3!) = 15$.

The three partitions in (b) match the three products of two disjoint transpositions in $S_4$: the pairing $\lbrace a, b \rbrace \lbrace c, d \rbrace$ goes with $(a\,b)(c\,d)$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** Counting the elements of $S_n$ with a given cycle type uses the same division by symmetries, since the cycles of a permutation partition the points ([[grp.order.eg-cycles-as-classes]], [[grp.permutations.conjugacy-is-cycle-type]]). The numbers $B_n$ also count the orbit partitions in [[grp.order.eg-partitions-of-a-three-set]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.08 form=prove marking=judged level=2 check=none -->
**Exercise 8.** Let $H$ be a subgroup of a group $G$.

(a) Show that "$x y^{-1} \in H$" is an equivalence relation on $G$ whose classes are the right cosets $Hx$.
(b) Show that the partition of $G$ into left cosets of $H$ equals the partition into right cosets if and only if $gHg^{-1} = H$ for every $g \in G$.
(c) Show that the two partitions always have the same number of blocks.

<details>
<summary>Solution</summary>

(a) Write $x \approx y$ for $x y^{-1} \in H$ and $\iota(x) = x^{-1}$. Since $x y^{-1} = (x^{-1})^{-1} (y^{-1})$, we have $x \approx y$ exactly when $\iota(x) \sim_H \iota(y)$. The three axioms for $\sim_H$, which hold by [[grp.order.equivalence-from-subset]], therefore hold for $\approx$: for instance, if $x \approx y$ and $y \approx z$ then $\iota(x) \sim_H \iota(y) \sim_H \iota(z)$, so $\iota(x) \sim_H \iota(z)$ and $x \approx z$. The class of $x$ is $\lbrace y : x y^{-1} \in H \rbrace$. As $H$ is closed under inverses, $x y^{-1} \in H$ exactly when $y x^{-1} \in H$, that is when $y = hx$ for some $h \in H$. So the class is $Hx$.

(b) By [[grp.order.equivalence-and-partition]], two partitions are equal exactly when the relations are equal, that is when every element has the same class under both: $xH = Hx$ for every $x$. If $xH = Hx$ for every $x$, multiplying on the right by $x^{-1}$ gives $xHx^{-1} = H$. Conversely, if $xHx^{-1} = H$ for every $x$, multiplying on the right by $x$ gives $xH = Hx$. So the partitions agree exactly when $H$ is normal ([[grp.cosets.normal-subgroup]]).

(c) Inversion $\iota$ is a bijection of $G$, and it carries the left coset $xH$ onto the right coset $Hx^{-1}$: $(xh)^{-1} = h^{-1} x^{-1}$, and $h^{-1}$ runs over $H$ as $h$ does. So $xH \mapsto Hx^{-1}$ sends the blocks of the first partition to blocks of the second; it is injective and surjective because $\iota$ is a bijection and carries the blocks of one partition onto the blocks of the other.

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** Part (c) is [[grp.cosets.left-right-bijection]], and the rule $xH \mapsto Hx$, which is not well defined, is [[grp.order.false-left-coset-to-right-coset]]. The example [[grp.order.eg-left-and-right-cosets-in-s3]] shows (b) failing for a subgroup of order $2$ in $S_3$.

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.09 form=prove marking=judged level=2 check=none -->
**Exercise 9.** Let $f : G \to K$ be a homomorphism of groups, with kernel $N = \lbrace g \in G : f(g) = e \rbrace$.

(a) Show that $f(x) = f(y)$ if and only if $x^{-1} y \in N$.
(b) Deduce, without checking the subgroup axioms for $N$ directly, that $N$ is a subgroup and that the non-empty fibres of $f$ are the left cosets of $N$.
(c) Show that the non-empty fibres are also the right cosets of $N$, and deduce that $gNg^{-1} = N$ for every $g \in G$.

<details>
<summary>Solution</summary>

(a) A homomorphism carries inverses to inverses ([[grp.homs.homomorphism]]), so $f(x^{-1} y) = f(x)^{-1} f(y)$. This equals $e$ exactly when $f(y) = f(x)$.

(b) The relation "$f(x) = f(y)$" is the kernel of the map $f$, so it is an equivalence relation whose classes are the non-empty fibres ([[grp.order.kernel-of-a-map]]). By (a) it is the relation $\sim_N$. By [[grp.order.equivalence-from-subset]], since $\sim_N$ is an equivalence relation, $N$ is a subgroup and the classes are the left cosets $xN$.

(c) In the same way $f(x) = f(y)$ exactly when $f(x y^{-1}) = f(x) f(y)^{-1} = e$, that is $x y^{-1} \in N$, and by Exercise 8(a) the classes of this relation are the right cosets $Nx$. The two relations are the same relation, so the partition into left cosets equals the partition into right cosets, and Exercise 8(b) gives $gNg^{-1} = N$ for every $g$.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** This is half of [[grp.homs.kernel-normal]], and the bijection from the cosets of $N$ to the image is [[grp.homs.first-isomorphism]]. The same argument with a stabiliser in place of a kernel is [[grp.actions.transporter-is-coset]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.10 form=prove marking=judged level=2 check=none -->
**Exercise 10.** Let $f : X \to Y$ and $g : X \to Z$ be surjective maps. Show that $f$ and $g$ have the same kernel if and only if there is a bijection $h : Y \to Z$ with $g = h \circ f$.

<details>
<summary>Solution</summary>

*If.* Suppose $g = h \circ f$ with $h$ a bijection. Then $g(x) = g(x')$ means $h(f(x)) = h(f(x'))$, which holds exactly when $f(x) = f(x')$, because $h$ is injective. So the kernels agree.

*Only if.* Suppose $f(x) = f(x')$ exactly when $g(x) = g(x')$. Define $h : Y \to Z$ as follows: for $b \in Y$ choose $x$ with $f(x) = b$, which exists because $f$ is surjective, and put $h(b) = g(x)$. *Well defined:* if also $f(x') = b$, then $f(x) = f(x')$, so $g(x) = g(x')$; the value does not depend on the choice of $x$. *$g = h \circ f$:* for any $x$, $x$ itself is a valid choice for $b = f(x)$, so $h(f(x)) = g(x)$. *Injective:* if $h(f(x)) = h(f(x'))$ then $g(x) = g(x')$, so $f(x) = f(x')$. *Surjective:* every $c \in Z$ is $g(x) = h(f(x))$ for some $x$, because $g$ is surjective. $\blacksquare$

So an equivalence relation on $X$ determines a surjection out of $X$ up to a bijection of the target, which completes the picture of [[grp.order.equivalence-and-partition.proof-fibres-of-a-surjection]].

**Techniques.** [[tech.check-well-definedness]].

**Where else.** Two surjective homomorphisms out of $G$ with the same kernel have isomorphic targets, which is the form of [[grp.homs.first-isomorphism]] used to identify quotients ([[tech.identify-a-quotient-by-a-surjection]]). The criterion for a map to pass to classes is [[grp.order.well-defined-map]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.11 form=true-false marking=rule level=2 check=script -->
**Exercise 11.** Let $\sim$ and $\approx$ be equivalence relations on $X$. True or false? Give a proof or a witness.

(a) The intersection ${\sim} \cap {\approx}$ is an equivalence relation.
(b) The union ${\sim} \cup {\approx}$ is an equivalence relation.
(c) The composite ${\sim} ; {\approx}$, defined by $x \mathrel{({\sim};{\approx})} z$ when $x \sim y$ and $y \approx z$ for some $y$, is an equivalence relation.
(d) For a subset $Y \subseteq X$, the restriction of $\sim$ to $Y$ is an equivalence relation on $Y$, whose classes are the non-empty sets $[x] \cap Y$.
(e) If $\sim$ is an equivalence relation on $X$ and $\approx$ one on a set $W$, then "$(x, w) \equiv (x', w')$ when $x \sim x'$ and $w \approx w'$" is an equivalence relation on $X \times W$ whose classes are the products $C \times D$ of a class $C$ of $\sim$ and a class $D$ of $\approx$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) True.

(a) This is the case of two relations in statement 1 of [[grp.order.generated-equivalence]]. Its classes are the non-empty sets $[x]_\sim \cap [x]_\approx$.

(b) On the set with elements $1, 2, 3$, take the relations with blocks $\lbrace 1, 2 \rbrace, \lbrace 3 \rbrace$ and $\lbrace 1 \rbrace, \lbrace 2, 3 \rbrace$: the union relates $1$ to $2$ and $2$ to $3$ but not $1$ to $3$ ([[grp.order.false-union-of-equivalences]]).

(c) The same two relations, first $\sim$ with blocks $\lbrace 1, 2 \rbrace, \lbrace 3 \rbrace$ and then $\approx$ with blocks $\lbrace 1 \rbrace, \lbrace 2, 3 \rbrace$. Then $1 \sim 2 \approx 3$, so $1$ is related to $3$ by the composite. But $3$ is not related to $1$: the only $y$ with $3 \sim y$ is $3$, and $3 \not\approx 1$. So the composite is not symmetric.

(d) The three axioms hold for pairs in $Y$ because they hold for all pairs in $X$. The class of $x \in Y$ in $Y$ is $\lbrace y \in Y : x \sim y \rbrace = [x] \cap Y$, and the non-empty sets $[x] \cap Y$ are those with some element $x \in Y$.

(e) Each axiom for $\equiv$ is the same axiom for $\sim$ in the first coordinate together with the same axiom for $\approx$ in the second. The class of $(x, w)$ is the set of $(x', w')$ with $x' \in [x]_\sim$ and $w' \in [w]_\approx$, which is $[x]_\sim \times [w]_\approx$.

**Techniques.** None from the registry. Parts (a), (d) and (e) check the axioms one at a time, and (b) and (c) are settled by one witness.

**Where else.** In a group, $\sim_H \cap \sim_K = \sim_{H \cap K}$, so (a) says that $xH \cap xK = x(H \cap K)$ ([[grp.cosets.intersection-of-cosets]]). Part (e) is the partition of a direct product $G \times G'$ into cosets of $H \times H'$ ([[grp.products.direct-product]]). Exercise 12 says when the composite in (c) is an equivalence relation.

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.12 form=prove marking=judged level=3 check=none -->
**Exercise 12.** For relations $R$, $S$ on $X$ write $x \mathrel{(R;S)} z$ when $x \mathrel{R} y$ and $y \mathrel{S} z$ for some $y$, and $R^{-1}$ for the converse relation.

(a) Let $\sim$ and $\approx$ be equivalence relations on $X$. Show that ${\sim};{\approx}$ is an equivalence relation if and only if ${\sim};{\approx} = {\approx};{\sim}$, and that it is then the smallest equivalence relation containing both.
(b) Let $H$, $K$ be subgroups of a group $G$, and $HK = \lbrace hk : h \in H, k \in K \rbrace$. Show that ${\sim_H};{\sim_K} = {\sim_{HK}}$, where $\sim_S$ means "$x^{-1} y \in S$" for any subset $S$ of $G$.
(c) Deduce that $HK$ is a subgroup if and only if $HK = KH$.

<details>
<summary>Solution</summary>

Two facts about relations are used. First, composition is associative: $x \mathrel{((R;S);T)} w$ and $x \mathrel{(R;(S;T))} w$ both say that there are $y$, $z$ with $x \mathrel{R} y$, $y \mathrel{S} z$, $z \mathrel{T} w$. Second, $(R;S)^{-1} = S^{-1};R^{-1}$: $z \mathrel{(R;S)} x$ means $z \mathrel{R} y$ and $y \mathrel{S} x$ for some $y$, that is $x \mathrel{S^{-1}} y$ and $y \mathrel{R^{-1}} z$. Also, for an equivalence relation $E$ we have $E^{-1} = E$ by symmetry and $E;E = E$: transitivity gives $E;E \subseteq E$, and $x \mathrel{E} y$ together with $y \mathrel{E} y$ gives $E \subseteq E;E$.

(a) Write $C = {\sim};{\approx}$. *If $C$ is an equivalence relation,* it is symmetric, so $C = C^{-1} = {\approx}^{-1};{\sim}^{-1} = {\approx};{\sim}$. *Conversely, suppose $C = {\approx};{\sim}$.* Reflexive: $x \sim x$ and $x \approx x$ give $x \mathrel{C} x$. Symmetric: $C^{-1} = {\approx};{\sim} = C$. Transitive:

$$C;C = {\sim};({\approx};{\sim});{\approx} = {\sim};({\sim};{\approx});{\approx} = ({\sim};{\sim});({\approx};{\approx}) = {\sim};{\approx} = C .$$

*Smallest.* $C$ contains $\sim$ (take $y = z$, using $z \approx z$) and $\approx$ (take $y = x$). Any equivalence relation $T$ containing both contains $C$: from $x \sim y$ and $y \approx z$ we get $x \mathrel{T} y$ and $y \mathrel{T} z$, so $x \mathrel{T} z$.

(b) If $x \sim_H y$ and $y \sim_K z$, then $x^{-1} z = (x^{-1} y)(y^{-1} z) \in HK$. Conversely, if $x^{-1} z = hk$ with $h \in H$ and $k \in K$, put $y = xh$; then $x^{-1} y = h \in H$ and $y^{-1} z = h^{-1} x^{-1} z = k \in K$.

(c) By (b), ${\sim_H};{\sim_K} = {\sim_{HK}}$ and ${\sim_K};{\sim_H} = {\sim_{KH}}$. By [[grp.order.equivalence-from-subset]], applied to the subset $HK$, the relation $\sim_{HK}$ is an equivalence relation exactly when $HK$ is a subgroup. By (a) this happens exactly when $\sim_{HK} = \sim_{KH}$. The class of $e$ under $\sim_S$ is $S$, so $\sim_{HK} = \sim_{KH}$ exactly when $HK = KH$. $\blacksquare$

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** Part (c) is [[grp.cosets.product-is-subgroup]], and (a) shows that $HK$ is then the join of $H$ and $K$ in the subgroup lattice. Commuting equivalence relations (also called permuting) reappear in [[grp.cosets.permutable-subgroups]] and in the modular law [[grp.cosets.modular-identity-for-permuting-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.13 form=compute marking=rule level=2 check=script -->
**Exercise 13.** Find the classes of the equivalence relation generated by each relation.

(a) On $\mathbb{Z}/12$, written additively: $x \mathrel{R} x + 4$ and $x \mathrel{R} x + 6$ for every $x$.
(b) On the set with elements $1, \dots, 6$: $i \mathrel{R} s(i)$, where $s$ sends $1, 2, 3, 4, 5, 6$ to $3, 6, 5, 4, 1, 2$.
(c) On $\mathbb{Z}$: $x \mathrel{R} x + 4$ and $x \mathrel{R} x + 6$ for every $x$.

<details>
<summary>Solution</summary>

**Answer.** (a) Two classes: the even residues and the odd residues. (b) $\lbrace 1, 3, 5 \rbrace$, $\lbrace 2, 6 \rbrace$, $\lbrace 4 \rbrace$. (c) Two classes: the even and the odd integers.

By statement 4 of [[grp.order.generated-equivalence]], $x$ and $y$ are related by the generated relation exactly when a zigzag of $R$-steps joins them.

(a) Each step adds or subtracts $4$ or $6$. So the elements joined to $x$ by a zigzag are the $x + a$ with $a$ in the subgroup generated by $4$ and $6$, which is the set of even residues: it contains $6 - 4 = 2$, and every multiple of $4$ or $6$ is even. Each step changes $x$ by an even number, so it never leaves the parity class of $x$, and every even residue is reached from $x$ by adding $2$ repeatedly. Two classes, the cosets of $\lbrace 0, 2, 4, 6, 8, 10 \rbrace$.

(b) $s = (1\,3\,5)(2\,6)$, with $4$ fixed. As in [[grp.order.eg-cycles-as-classes]], the classes are the cycles.

(c) The same argument as (a) in $\mathbb{Z}$: steps change $x$ by $\pm 4$ or $\pm 6$, so parity is kept, and $2 = 6 - 4$ is reached from $0$ in two steps ($0 \to 6$ forward by the step $0 \mathrel{R} 6$, then $6 \to 2$ backward by the step $2 \mathrel{R} 6$). So the classes are $2\mathbb{Z}$ and $1 + 2\mathbb{Z}$.

**Techniques.** None from the registry. Statement 4 of [[grp.order.generated-equivalence]] is applied, and the set reachable by zigzags is computed.

**Where else.** In (a) and (c) the generated relation is $\sim_A$ for the subgroup $A$ generated by $4$ and $6$, so its classes are cosets of $\langle 4, 6 \rangle = \langle \gcd(4, 6) \rangle$ ([[grp.foundations.lattice-of-z]]). Generating an equivalence relation by the moves of a group is how the orbits of [[grp.actions.orbit]] arise.

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.14 form=fill-step marking=rule level=1 check=none -->
**Exercise 14.** In the proof that every equivalence relation $T$ containing a relation $R$ contains every zigzag of $R$-steps, the induction step reads as follows. Supply the missing sentence.

> Let $x_0, x_1, \dots, x_n$ be a zigzag with $n \ge 1$. By the induction hypothesis, $x_0 \mathrel{T} x_{n-1}$. $\underline{\qquad\qquad}$ Transitivity of $T$ applied to $x_0 \mathrel{T} x_{n-1}$ and $x_{n-1} \mathrel{T} x_n$ gives $x_0 \mathrel{T} x_n$.

<details>
<summary>Solution</summary>

**Answer.** "The last step is $x_{n-1} \mathrel{R} x_n$ or $x_n \mathrel{R} x_{n-1}$; since $R \subseteq T$ this gives $x_{n-1} \mathrel{T} x_n$ in the first case and $x_n \mathrel{T} x_{n-1}$ in the second, and then $x_{n-1} \mathrel{T} x_n$ by symmetry of $T$."

The missing sentence must produce $x_{n-1} \mathrel{T} x_n$, which the next sentence uses. A zigzag step may go in either direction, so symmetry of $T$ is needed for the backward steps; this is the only place in the proof where symmetry is used.

**Techniques.** None from the registry. The step is the definition of a zigzag together with $R \subseteq T$ and the symmetry of $T$.

**Where else.** The full proof is [[grp.order.generated-equivalence.proof-zigzags-from-below]]. The same induction on the length of a word shows that a subgroup containing a set $S$ contains every product of elements of $S$ and their inverses ([[grp.foundations.generated-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.15 form=prove marking=judged level=3 check=none -->
**Exercise 15.** Let $G$ be a finite group.

(a) Show that the number of solutions of $x^2 = e$ in $G$ has the same parity as $|G|$.
(b) Deduce that if $|G|$ is even then $G$ has an element of order $2$.
(c) Show that for every $d \ge 1$ the number of elements of $G$ of order $d$ is a multiple of $\varphi(d)$.

<details>
<summary>Solution</summary>

(a) Use the equivalence relation "$y = x$ or $y = x^{-1}$" of [[grp.order.eg-element-and-inverse]]. Its class $\lbrace x, x^{-1} \rbrace$ has one element when $x = x^{-1}$, that is when $x^2 = e$, and two otherwise. Let $a$ be the number of solutions of $x^2 = e$ and $b$ the number of two-element classes. Counting by classes ([[grp.order.counting-by-classes]]) gives $|G| = a + 2b$, so $a$ and $|G|$ have the same parity.

(b) If $|G|$ is even then $a$ is even by (a). The identity is a solution, so $a \ge 1$, hence $a \ge 2$, and some $x \ne e$ has $x^2 = e$. Such an $x$ has order $2$.

(c) Let $X_d$ be the set of elements of order $d$, and on $X_d$ let $x \approx y$ when $\langle x \rangle = \langle y \rangle$. This is the kernel of the map $x \mapsto \langle x \rangle$ on $X_d$, so an equivalence relation ([[grp.order.kernel-of-a-map]]). The class of $x \in X_d$ is the set of generators of the cyclic group $\langle x \rangle$ of order $d$; each generator has order $d$, so lies in $X_d$, and there are $\varphi(d)$ of them ([[grp.foundations.generators-of-cyclic]]). Every class has $\varphi(d)$ elements, so by [[grp.order.counting-by-classes]] $|X_d| = \varphi(d) \cdot m$, where $m$ is the number of classes, which is the number of cyclic subgroups of order $d$. $\blacksquare$

**Techniques.** [[tech.pair-off-with-an-involution]] in (a) and (b); [[tech.count-elements-by-order]] in (c).

**Where else.** Parts (a) and (b) are [[grp.foundations.even-order-involution]], and (c) is [[grp.foundations.elements-of-order-d-multiple-of-phi]]. Pairing elements and counting the unpaired ones modulo $2$ generalises to counting fixed points modulo $p$ in the proof of [[grp.actions.cauchy]].

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.16 form=prove marking=judged level=2 check=none -->
**Exercise 16.** Let $K \le H \le G$ with $G$ finite.

(a) Show that every left coset of $H$ in $G$ is a union of left cosets of $K$.
(b) Show that every left coset $xH$ is the union of exactly $[H : K]$ left cosets of $K$.
(c) Deduce that $[G : K] = [G : H]\,[H : K]$.

<details>
<summary>Solution</summary>

(a) If $x^{-1} y \in K$ then $x^{-1} y \in H$, so ${\sim_K} \subseteq {\sim_H}$. By statement 4 of [[grp.order.equivalence-and-partition]], the partition into left cosets of $K$ refines the partition into left cosets of $H$ ([[grp.order.equivalence-from-subset]]). So each left coset $yK$ lies in a left coset of $H$, namely $yH$. A coset $xH$ is then the union of the cosets $yK$ with $y \in xH$, since each such $yK$ contains $y$ and lies in $yH = xH$.

(b) Left multiplication by $x$, the map $y \mapsto xy$, is a bijection of $G$. It carries each left coset $yK$ onto the left coset $xyK$, and $H$ onto $xH$. So it carries the left cosets of $K$ contained in $H$ one to one onto the left cosets of $K$ contained in $xH$. The left cosets of $K$ contained in $H$ are the cosets $hK$ with $h \in H$, that is the left cosets of $K$ in the group $H$; there are $[H : K]$ of them ([[grp.cosets.index]]).

(c) On the set of left cosets of $K$ in $G$, call two cosets related when they lie in the same left coset of $H$. By (a) each $yK$ lies in exactly one left coset of $H$, so this is the kernel of the map $yK \mapsto yH$, an equivalence relation with one class for each left coset of $H$. By (b) every class has $[H : K]$ members. Counting by classes ([[grp.order.counting-by-classes]]) gives $[G : K] = [G : H] \cdot [H : K]$. $\blacksquare$

**Techniques.** [[tech.partition-and-compare-sizes]].

**Where else.** This is [[grp.cosets.index-multiplicative]], and with $K = \lbrace e \rbrace$ it is [[grp.cosets.lagrange]]. Choosing one coset of $K$ inside each coset of $H$ gives transversals that multiply ([[grp.cosets.transversal-product]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.17 form=example-hunt marking=rule level=3 check=script -->
**Exercise 17.** Find a group $G$ of the smallest possible order, and an equivalence relation on $G$ whose classes all have the same number of elements, such that the classes are neither the left cosets nor the right cosets of any subgroup of $G$. Say why no smaller group will do.

<details>
<summary>Solution</summary>

**Answer.** Order $4$: $G = C_4 = \langle a \rangle$ with the classes $\lbrace e, a \rbrace$ and $\lbrace a^2, a^3 \rbrace$.

*Reduction.* If the classes are the left cosets of a subgroup $H$, then $H = eH$ is the class of $e$; the same holds for right cosets. So a partition of $G$ is a left or right coset partition only if the block containing $e$ is a subgroup. Conversely, if the block containing $e$ is a subgroup $H$ and every block has $|H|$ elements, the partition still need not be the coset partition, but in the cases below it is.

*The example.* In $C_4$, the block containing $e$ is $\lbrace e, a \rbrace$, and $a \cdot a = a^2$ is not in it, so it is not a subgroup. The two classes have two elements each. The pairing $\lbrace e, a^3 \rbrace$, $\lbrace a, a^2 \rbrace$ works in the same way; the third pairing, $\lbrace e, a^2 \rbrace$, $\lbrace a, a^3 \rbrace$, is the coset partition of $\langle a^2 \rangle$.

*No smaller group.* Every class has the same size $k$, so $k$ divides $|G|$ ([[grp.order.counting-by-classes]]). If $|G|$ is $1$, $2$ or $3$, then $k = 1$ or $k = |G|$: all classes are single elements, the cosets of $\lbrace e \rbrace$, or there is one class, the coset $G$ of $G$.

*The other group of order 4.* A group of order $4$ is $C_4$ or $V_4$ ([[grp.classification.order-up-to-7]]). In $V_4 = \lbrace e, a, b, c \rbrace$, the partitions into equal blocks have $k = 1$, $2$ or $4$; for $k = 1$ and $k = 4$ argue as before. For $k = 2$, the block of $e$ is $\lbrace e, x \rbrace$ with $x \ne e$, which is a subgroup because $x^2 = e$ in $V_4$. Its left cosets are $\lbrace e, x \rbrace$ and its complement, and these are exactly the two blocks. So $V_4$ has no such relation, and $C_4$ is the only group of order $4$ that does.

**Techniques.** None from the registry. The search is cut down by noting that a coset partition determines its subgroup as the block of $e$, and then the few partitions of groups of order at most $4$ are examined.

**Where else.** The relations on a group whose classes are the left cosets of a subgroup are exactly those compatible with left multiplication ([[grp.order.congruence-on-group]]); this exercise shows that equal class sizes do not force that. Lagrange's theorem ([[grp.cosets.lagrange]]) is the statement that coset partitions have equal blocks.

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.18 form=compute marking=rule level=2 check=script -->
**Exercise 18.** On the set of subgroups of a group, compare the relations "conjugate" and "isomorphic".

(a) For $S_3$, list the classes of each.
(b) For $D_4$, with $r$ and $s$ as in Exercise 2, list the classes of each.
(c) Show that in every group the partition into conjugacy classes of subgroups refines the partition into isomorphism classes.

<details>
<summary>Solution</summary>

**Answer.** (a) $S_3$ has six subgroups, and both relations have the same four classes: $\lbrace \lbrace e \rbrace \rbrace$, the three subgroups of order $2$, $\lbrace A_3 \rbrace$, $\lbrace S_3 \rbrace$.
(b) $D_4$ has ten subgroups. Conjugacy has eight classes: $\lbrace e \rbrace$; $\langle r^2 \rangle$; $\lbrace \langle s \rangle, \langle r^2 s \rangle \rbrace$; $\lbrace \langle rs \rangle, \langle r^3 s \rangle \rbrace$; $\langle r \rangle$; $\lbrace e, r^2, s, r^2 s \rbrace$; $\lbrace e, r^2, rs, r^3 s \rbrace$; $D_4$. So two classes have two members and the other six subgroups are each alone in their class. Isomorphism has five classes: the trivial subgroup; the five subgroups of order $2$; $\langle r \rangle$; the two subgroups of order $4$ that are not cyclic; $D_4$.

(a) The subgroups of $S_3$ are $\lbrace e \rbrace$, $\langle (1\,2) \rangle$, $\langle (1\,3) \rangle$, $\langle (2\,3) \rangle$, $A_3$ and $S_3$. Conjugating $\langle (1\,2) \rangle$ by $(2\,3)$ gives $\langle (1\,3) \rangle$ and by $(1\,3)$ gives $\langle (3\,2) \rangle$, so the three subgroups of order $2$ form one class. A conjugate of a subgroup has the same order ([[grp.cosets.conjugate-subgroup]]), and the other orders $1$, $3$, $6$ occur once each. Isomorphic subgroups have the same order, and subgroups of equal order here are isomorphic, so the isomorphism classes are the same four.

(b) The subgroups of $D_4$ are: the trivial subgroup; the five subgroups of order $2$ generated by $r^2$, $s$, $r^2 s$, $rs$, $r^3 s$; the three subgroups of order $4$, namely $\langle r \rangle$ and the two listed in the answer; and $D_4$ ([[grp.zoo.d4]]). By the conjugacy classes of elements in Exercise 2, $\langle s \rangle$ and $\langle r^2 s \rangle$ are conjugate, $\langle rs \rangle$ and $\langle r^3 s \rangle$ are conjugate, and $\langle r^2 \rangle$ is conjugate only to itself, since $r^2$ is central; a subgroup $\langle x \rangle$ of order $2$ is conjugate to $\langle y \rangle$ exactly when $x$ is conjugate to $y$. The subgroups of order $4$ have index $2$, so each is normal ([[grp.cosets.index-two-normal]]) and alone in its class. All groups of order $2$ are isomorphic; $\langle r \rangle$ is cyclic and the other two subgroups of order $4$ are not, since all their non-identity elements have order $2$; those two are isomorphic to each other, as both are $V_4$.

(c) The map $x \mapsto g x g^{-1}$ is an isomorphism from $H$ onto $gHg^{-1}$, so conjugate subgroups are isomorphic. So "conjugate" is contained in "isomorphic", and statement 4 of [[grp.order.equivalence-and-partition]] gives the refinement. In $D_4$ it is strict: $\langle r^2 \rangle$, $\langle s \rangle$ and $\langle rs \rangle$ are isomorphic and pairwise not conjugate.

**Techniques.** None from the registry. The subgroups are listed and the two relations computed; part (c) applies statement 4 of the theorem.

**Where else.** The conjugacy classes of subgroups are the orbits of the action of $G$ on its subgroups by conjugation ([[grp.actions.orbit-stabiliser]]). Conjugate subgroups that are not equal are incomparable for inclusion when the group is finite ([[grp.order.conjugates-form-antichain]]).

</details>

<!-- unit: kind=exercise id=x.grp.order.equivalence-and-partition.19 form=explore marking=judged level=4 check=script -->
**Exercise 19.** On the set of elements of a finite group $G$ other than $e$, let $x \sim y$ when $x$ and $y$ lie in a common cyclic subgroup, that is $x, y \in \langle z \rangle$ for some $z \in G$.

(a) Show that $\sim$ is reflexive and symmetric.
(b) Decide whether $\sim$ is transitive in $C_2 \times C_4$, $C_6$, $Q_8$ and $S_3$.
(c) Find a condition on the cyclic subgroups of $G$ under which $\sim$ is transitive, and prove that it is necessary and sufficient.

<details>
<summary>Solution</summary>

(a) $x \in \langle x \rangle$, so $x \sim x$; and the condition is symmetric in $x$ and $y$.

(b) *$C_6$:* the whole group is cyclic, so every two elements are related, and the full relation is transitive. *$S_3$:* the cyclic subgroups other than $\lbrace e \rbrace$ are the three of order $2$ and $A_3$. Each transposition lies only in its own subgroup of order $2$, and the two $3$-cycles lie in $A_3$. So $\sim$ is the relation with classes $\lbrace (1\,2) \rbrace$, $\lbrace (1\,3) \rbrace$, $\lbrace (2\,3) \rbrace$, $\lbrace (1\,2\,3), (1\,3\,2) \rbrace$: transitive. *$C_2 \times C_4$*, written additively: $(0, 2)$ lies in $\langle (0, 1) \rangle$ and in $\langle (1, 1) \rangle$, so $(0, 1) \sim (0, 2) \sim (1, 1)$. But $(0, 1)$ and $(1, 1)$ lie in no common cyclic subgroup: a cyclic subgroup containing both contains $(1, 0)$, so it would be the whole group, which has no element of order $8$. Not transitive. *$Q_8$:* $-1 = i^2 = j^2$, so $i \sim -1 \sim j$; but a cyclic subgroup containing $i$ and $j$ contains $k = ij$, hence all of $Q_8$, which is not cyclic. Not transitive.

(c) *Conjecture.* Call a cyclic subgroup *maximal cyclic* if no cyclic subgroup contains it strictly. Then $\sim$ is transitive if and only if any two different maximal cyclic subgroups meet only in $e$.

*Every cyclic subgroup lies in a maximal cyclic one.* Start from $\langle x \rangle$; while it is not maximal cyclic, replace it by a strictly larger cyclic subgroup. The orders increase strictly and are at most $|G|$, so this stops.

*Necessary.* Suppose $A \ne B$ are maximal cyclic, $A = \langle a \rangle$, $B = \langle b \rangle$, and $z \ne e$ lies in $A \cap B$. Then $a \sim z$ and $z \sim b$. If $a \sim b$, some cyclic $\langle c \rangle$ contains $a$ and $b$, so it contains $A$ and $B$; by maximality $A = \langle c \rangle = B$, a contradiction. So $\sim$ is not transitive.

*Sufficient.* Suppose different maximal cyclic subgroups meet only in $e$. Then each $x \ne e$ lies in exactly one maximal cyclic subgroup; call it $M(x)$. If $x \sim y$, a cyclic subgroup $\langle z \rangle$ contains both, and a maximal cyclic subgroup $M$ contains $\langle z \rangle$; then $M = M(x)$ and $M = M(y)$, so $M(x) = M(y)$. Conversely, if $M(x) = M(y)$ then $x$ and $y$ lie in the cyclic subgroup $M(x)$, so $x \sim y$. So $\sim$ is the kernel of the map $x \mapsto M(x)$, hence an equivalence relation ([[grp.order.kernel-of-a-map]]). Its classes are the sets $M \setminus \lbrace e \rbrace$, so counting by classes gives $|G| - 1 = \sum_M (|M| - 1)$ over the maximal cyclic subgroups $M$. $\blacksquare$

*Checks against (b).* In $Q_8$ the maximal cyclic subgroups $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ all contain $-1$; in $C_2 \times C_4$, $\langle (0, 1) \rangle$ and $\langle (1, 1) \rangle$ share $(0, 2)$. In $S_3$ the maximal cyclic subgroups are the three of order $2$ and $A_3$, and $5 = 1 + 1 + 1 + 2$.

*What else a reader might find.* The condition also holds in $D_4$ (maximal cyclic subgroups $\langle r \rangle$ and the four reflection subgroups of order $2$), in $S_4$, and in every group in which every element other than $e$ has prime order, since then every cyclic subgroup other than $\lbrace e \rbrace$ has prime order and two different ones meet in $e$. It fails whenever two elements of order $4$ have the same square and generate a group that is not cyclic, as in $Q_8$ and $C_2 \times C_4$.

**Techniques.** None from the registry. The relation is shown to be the kernel of a map, which is the move of [[grp.order.kernel-of-a-map]], and the converse is a contrapositive through maximality.

**Where else.** A finite group whose non-identity elements are split among subgroups meeting pairwise in $e$ is said to have a partition; the maximal cyclic subgroups give one exactly in the groups found here. Climbing to a maximal element of a finite ordered set is the finite case of [[grp.order.zorn]], and the non-transitive relation of [[grp.order.false-sharing-a-power]] is a near neighbour.

</details>

## Techniques in this lesson

**[[tech.pair-off-with-an-involution]]: pair each element with its image under a map that is its own inverse.** Used in the example [[grp.order.eg-element-and-inverse]] and in Exercise 15(a) and (b), with the map $x \mapsto x^{-1}$: the unpaired elements are the solutions of $x^2 = e$, and their number has the parity of $|G|$. The pairing is an equivalence relation with classes of size $1$ or $2$, and counting by classes does the rest. Where else: [[grp.foundations.even-order-involution]]; the proof of [[grp.actions.cauchy]] by counting tuples, where a cyclic shift of order $p$ replaces the involution; [[grp.actions.fixed-point-congruence]].

**[[tech.count-elements-by-order]]: sort elements by their order, using that a cyclic subgroup of order $d$ holds $\varphi(d)$ elements of order $d$.** Used in the example [[grp.order.eg-same-cyclic-subgroup-in-c12]] and in Exercise 15(c), where "generate the same cyclic subgroup" is the equivalence relation that does the sorting. Where else: [[grp.foundations.totient-sum]]; [[grp.foundations.cyclic-by-counting]]; [[grp.foundations.elements-of-order-d-multiple-of-phi]].

**[[tech.partition-and-compare-sizes]]: split a finite set into pieces of equal size.** Used in Exercise 16, where the left cosets of $K$ are sorted by the coset of $H$ containing them and each pile has $[H : K]$ members. Where else: [[grp.cosets.lagrange]]; [[grp.actions.orbit-stabiliser]] (the elements of $G$ sorted by where they send a point).

**[[tech.turn-coset-equality-into-membership]]: rewrite $xH = yH$ as $x^{-1} y \in H$.** This is the content of [[grp.order.equivalence-from-subset]], which reads a relation on $G$ as a subset of $G$. Used in Exercise 8 (right cosets and normality) and Exercise 12 (the composite of $\sim_H$ and $\sim_K$ is $\sim_{HK}$). Where else: [[grp.cosets.coset-equality]]; [[grp.cosets.coset-multiplication-well-defined]].

**[[tech.fibres-are-cosets]]: the elements with a given image form a coset of the kernel.** Used in Exercise 9, where the kernel relation of a homomorphism is identified with $\sim_N$. Where else: [[grp.homs.first-isomorphism]]; [[grp.actions.transporter-is-coset]].

**[[tech.check-well-definedness]]: when a definition picks a representative, show that two representatives give the same output.** Used in Exercise 10, to define $h(b) = g(x)$ for any $x$ in the fibre of $f$ over $b$. Where else: [[grp.order.well-defined-map]]; [[grp.cosets.coset-multiplication-well-defined]].

**[[tech.count-by-successive-choices]]: build the object piece by piece and multiply the numbers of choices.** Used in Exercise 7, for partitions with prescribed block sizes. Where else: counting the elements of a conjugacy class of $S_n$ ([[grp.permutations.conjugacy-is-cycle-type]]); counting ordered bases for the order of $GL_n(\mathbb{F}_q)$ ([[grp.linear.order-of-gl]]).

**Moves planned for this lesson that are not yet in the registry.** The blueprint lists five techniques for this lesson. Two are close to registered ones: "pair off elements" is [[tech.pair-off-with-an-involution]], and "partition and count", which adds unequal class sizes, is used in [[grp.order.counting-by-classes.proof-disjoint-union]], in the example on $C_{12}$ and in Exercise 15. The other three are used here and are proposed for the registry; until they are registered they are named in words only: *generate from above and from below* (the two proofs of [[grp.order.generated-equivalence]], and Exercise 13); *double inclusion* (statement 4 in Proof A of [[grp.order.equivalence-and-partition]], Exercise 4, Exercise 12(a)); *translate the axioms one by one* ([[grp.order.equivalence-from-subset.proof-match-axiom-with-axiom]], Exercise 8(a), Exercise 9(b), Exercise 12(c)).

Exercises 1 to 6, 11, 13, 14, 17, 18 and 19 use none of the registered techniques above. Each says so in its solution, with what it uses in their place.

## Connections

- **What the lesson's results use.** Only the definition of a relation and its properties ([[grp.order.binary-relation]]); the theorem on relations defined by a subset also uses the group axioms and the subgroup test ([[grp.foundations.subgroup]]).
- **What uses them.** Every partition in group theory is the set of classes of an equivalence relation: the left cosets of a subgroup are the classes of $x^{-1} y \in H$ ([[grp.cosets.coset]]), the orbits of an action are the classes of "some group element carries one to the other" ([[grp.actions.orbits-partition]]), and the conjugacy classes are the orbits of conjugation. The next lesson, [[grp.order.well-defined-map]], builds maps and operations on the set of classes; there the kernel of a map ([[grp.order.kernel-of-a-map]]) is the test for whether a map passes to classes, and the relations on a group compatible with multiplication are found to be $\sim_N$ for $N$ normal ([[grp.order.congruence-on-group]]).
- **What they are the same idea as.** The equivalence relation generated by a relation is built in the same two ways as the subgroup generated by a set, from above and from below ([[grp.foundations.generated-subgroup]], [[grp.order.generated-from-below]]). The kernel of a map and its fibres are the set-level form of the kernel of a homomorphism and its cosets ([[grp.homs.first-isomorphism]]).
- **What they specialise to.** Counting by classes with equal class sizes is Lagrange's theorem for the classes of $\sim_H$ ([[grp.cosets.lagrange]]), and with the classes of "generate the same cyclic subgroup" it gives the sum of $\varphi(d)$ over the divisors of $n$ ([[grp.foundations.totient-sum]]).
- **What they are easily confused with.** A partial order shares reflexivity and transitivity and replaces symmetry by antisymmetry ([[grp.order.poset]]); the only relation that is both is equality (Exercise 5). An arbitrary equivalence relation on a group is not tied to the multiplication ([[grp.order.false-class-of-identity-is-subgroup]]). Commuting, sharing a non-trivial power, and the union of two equivalence relations all fail transitivity; each is a false statement above with a witness.
- No connection outside group theory and the theory of ordered sets was looked for.

## Check record

**Attack.** No attacker has run on this lesson yet. No unit is marked `attacked`, and none is disputed.

**Script.** `checks/equivalence_and_partition.py` asserts, naming the unit beside each block: the pair (the three classes of congruence modulo $3$ on a window of integers and of conjugacy in $S_3$, their cycle types and sizes, and that no subset $H$ of $S_3$ gives conjugacy as $\sim_H$); every example (the left and right cosets of $\lbrace e, (1\,2) \rbrace$ and of $A_3$ in $S_3$; the orbits of the rotations of a square on corners, diagonals and pairs; the six classes in $C_{12}$ and their sizes $\varphi(d)$; the classes of $\lbrace x, x^{-1} \rbrace$ in $C_7$, $S_3$, $Q_8$ and $D_4$; the cycles of $(1\,4\,2)(3\,6)$, computed three ways: as the closure of the relation, by zigzags and as the intersection of all equivalence relations containing it; the two non-examples; the five partitions of a three-element set, their refinement order, its agreement with inclusion of relations, and the orbit partitions of the six subgroups of $S_3$); the witnesses and minimality claims of all six false statements (including that every group of order at most $5$ makes "sharing a power" transitive, and that union is safe on sets of at most two elements); and the answers to Exercises 1, 2, 5(b), 6 (all eight smallest sizes, by listing every relation on sets of size $1$, $2$ and $3$, and each witness in the table), 7 (Bell numbers to $5$, the block-size formula for every partition of up to six points, and the pairings against the double transpositions of $S_4$), 11, 13, 17 (every equal-size partition of every group of order at most $4$) and 18, and the verdicts in Exercise 19 for $C_2 \times C_4$, $C_6$, $Q_8$, $S_3$ together with $D_4$, $V_4$, $C_8$, $C_2^3$ and $S_4$, each checked against the criterion of part (c), with the classes in $S_3$ and the count of non-identity elements by maximal cyclic subgroups in five groups. It also asserts instances only, which do not earn the mark `script`: Exercise 12 for every pair of subgroups of $S_3$, $D_4$ and $Q_8$; Exercise 15 in seven groups; Exercise 16 for one chain $K \le H \le S_4$. The proofs and the general statements are not checked by the script.
