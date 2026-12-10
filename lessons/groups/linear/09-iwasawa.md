---
id: lesson.grp.linear.iwasawa
title: Iwasawa's criterion for simplicity
cluster: grp.linear
state: draft
assumes:
  - id: grp.actions.action
    reason: Every statement is about a left action of a group on a set; the two axioms are used in each proof.
  - id: grp.actions.kernel-of-action
    reason: The kernel K of the action appears in the statement of the criterion; that K is the intersection of the stabilisers is used in Proof B of the theorem on normal subgroups.
  - id: grp.actions.stabilisers-conjugate
    reason: Proof B of the theorem on normal subgroups and the proof for A_5 use that the stabiliser of g.x is the conjugate by g of the stabiliser of x.
  - id: grp.actions.orbits-partition
    reason: Proof A of the theorem on normal subgroups uses that two orbits of a subgroup are equal or disjoint.
  - id: grp.actions.transitive-subgroup-factorisation
    reason: The factorisation G = N G_x is that theorem; it is restated here under the plan's id with one short proof, and its second proof is left to that unit.
  - id: grp.permutations.primitive-group
    reason: The criterion is about primitive actions; blocks and primitivity are restated at the top, and the two facts about them that the proofs need are proved here.
  - id: grp.permutations.k-transitive
    reason: The theorem that 2-transitive actions are primitive, the two cases and the proof for A_5 use the definition of a 2-transitive action, restated at the top.
  - id: grp.foundations.maximal-subgroup
    reason: Primitivity is used in the form 'a point stabiliser is a maximal subgroup'; the definition is restated at the top.
  - id: grp.cosets.product-is-subgroup
    reason: N G_x and NA are subgroups because N is normal; used in Proof B of the theorem on normal subgroups and in both proofs of the criterion.
  - id: grp.cosets.normal-closure
    reason: The hypothesis that the conjugates of A generate G says that the normal closure of A is G; the examples compute normal closures.
  - id: grp.homs.second-isomorphism
    reason: Proof A of the criterion identifies NA/N with A/(A ∩ N).
  - id: grp.homs.correspondence
    reason: The last step of the criterion passes from normal subgroups of G/K to normal subgroups of G containing K.
  - id: grp.homs.simple-group
    reason: The conclusion of the criterion is that G/K is simple; the definition is restated at the top.
  - id: grp.solvable.commutator
    reason: The convention [x, y] = x y x^(-1) y^(-1) is restated at the top; the proof for A_5 computes one commutator.
  - id: grp.solvable.derived-subgroup
    reason: The criterion is stated with the derived subgroup G'; restated at the top.
  - id: grp.solvable.abelian-quotient-criterion
    reason: Both proofs of the criterion end with 'G/N is abelian, so G' lies in N'.
  - id: grp.solvable.perfect-group
    reason: The hypothesis G = G' of the criterion; restated at the top.
  - id: grp.solvable.solvable-group
    reason: The version of the criterion with a solvable subgroup A uses the definition by the derived series, restated in its proof.
  - id: grp.solvable.closure-properties
    reason: The proof of the solvable version uses that a quotient of a solvable group is solvable.
  - id: grp.solvable.an-perfect
    reason: Exercise 15 uses the identity (a b c) = [(a b d), (a c e)] to see that A_n is perfect for n at least 5.
  - id: grp.permutations.an-generated-by-3-cycles
    reason: The proof for A_5 shows that the double transpositions generate A_5 by writing each 3-cycle as a product of two of them; Exercises 15 and 16 use the same fact for A_n.
  - id: grp.permutations.conjugation-relabels
    reason: The conjugates of V_4 in A_5, of a 3-cycle and of a transposition are found by relabelling the points.
  - id: grp.zoo.a5
    reason: The first of the two cases and the theorem on A_5 work in A_5 with its elements sorted by cycle type.
  - id: grp.zoo.a4
    reason: The stabiliser of a point in A_5 is A_4, whose normal four-group is the subgroup A of the criterion.
  - id: grp.zoo.s4
    reason: Two examples and two false statements run the criterion on S_4 acting on four points and on three points.
  - id: grp.zoo.f20
    reason: The example on the Frobenius group of order 20 uses its description as the maps x -> cx + k of F_5.
  - id: grp.zoo.sl2-f3-quaternion-subgroup
    reason: The example on SL_2(F_3) quotes that its derived subgroup is the quaternion subgroup of order 8.
  - id: grp.linear.stabilisers-on-the-line
    reason: The second of the two cases and the example on SL_2(F_3) use that the stabiliser of the point infinity of the projective line is the image of the upper triangular matrices.
  - id: grp.linear.psl2-two-transitive
    reason: The second of the two cases and the example on SL_2(F_3) use that SL_2(F) is 2-transitive on the projective line with kernel the scalar matrices of determinant 1.
  - id: grp.linear.point-stabiliser-structure
    reason: The second of the two cases uses statement 5, that the conjugates of the group of matrices E_12(b) are the groups of transvections with a given direction, one for each point.
  - id: grp.linear.flag-action
    reason: The example on flags uses that GL_n(F) is transitive on complete flags with stabiliser B.
  - id: grp.linear.parabolic-subgroups
    reason: The example on flags uses that exactly 2^(n-1) subgroups contain B and that the maximal ones are the stabilisers of single subspaces.
  - id: grp.linear.transvections-generate
    reason: The second of the two cases, the example on SL_2(F_3) and the false statement on non-zero vectors use that the transvections generate SL_2(F).
  - id: grp.linear.sl-perfect
    reason: The false statements on SL_2(F_5) and on the two affine groups use that SL_2(F_5), SL_2(F_4) and SL_3(F_2) are perfect.
  - id: grp.solvable.p-groups-solvable
    reason: Exercise 19 uses that a finite group of prime-power order is solvable.
  - id: grp.solvable.orders-pq-p2q-pqr-solvable
    reason: Exercise 19(b) uses that a group whose order is a product of two different primes is solvable.
  - id: grp.products.internal-semidirect-product
    reason: Exercise 8 recognises G as the semidirect product of a regular normal subgroup by a point stabiliser.
  - id: grp.actions.coset-action
    reason: Exercises 3 and 9 use the action of a group on the cosets of a subgroup and its kernel, the core.
  - id: grp.actions.abelian-faithful-transitive-is-regular
    reason: Exercises 10 and 11 use that a faithful transitive action of an abelian group is regular.
  - id: grp.actions.cauchy
    reason: Exercises 11 and 12 use that a finite group whose order is divisible by a prime p has an element of order p.
  - id: grp.homs.characteristic-subgroup
    reason: Exercises 11 and 12 use that a characteristic subgroup of a normal subgroup is normal in the whole group.
  - id: grp.pgroups.centre-nontrivial
    reason: Exercise 12 uses that a non-trivial finite p-group has a non-trivial centre.
  - id: grp.solvable.minimal-normal-elementary-abelian
    reason: Exercise 11(d) uses that a minimal normal subgroup of a finite solvable group is elementary abelian.
techniques: [tech.iwasawa-criterion, tech.use-orbits-of-a-normal-subgroup-as-blocks, tech.supplement-a-maximal-subgroup, tech.frattini-argument, tech.multiply-by-a-normal-subgroup, tech.slide-across-the-diamond, tech.work-in-a-quotient, tech.catch-one-generator-and-conjugate, tech.reach-a-known-generating-set, tech.write-generators-as-commutators, tech.combine-all-conjugates, tech.drop-a-hypothesis, tech.ask-what-the-proof-used, tech.blocks-are-unions-of-suborbits, tech.pass-through-a-characteristic-subgroup, tech.act-on-cosets, tech.search-the-small-groups-first, tech.act-on-normal-subgroup-by-automorphisms, tech.take-a-minimal-normal-subgroup, tech.abelianise, tech.recognise-a-product-from-inside, tech.list-the-possible-kernels]
connections:
  - from: grp.linear.psl-simple
    rel: uses
    to: grp.linear.iwasawa
    reason: The simplicity of PSL_n(F) is the criterion applied to SL_n(F) acting on the points of projective space, with A the group of transvections with a fixed direction.
  - from: grp.linear.normal-subgroups-of-primitive-groups
    rel: equivalent-to
    to: grp.permutations.normal-subgroup-of-primitive-group
    reason: Statement 2 here and that unit both say that a normal subgroup of a primitive group fixes every point or is transitive; Proof A here has the idea that unit's blueprint plans.
  - from: grp.linear.primitive-iff-maximal-stabiliser
    rel: equivalent-to
    to: grp.permutations.primitive-iff-stabiliser-maximal
    reason: Both state the correspondence between blocks containing x and subgroups containing G_x; it is proved here because the owning lesson is not yet written.
  - from: grp.linear.transitive-subgroup-factorisation
    rel: specialises
    to: grp.actions.transitive-subgroup-factorisation
    reason: The statement here is statement 1 of that theorem, in the direction and for the single point that the criterion uses.
  - from: grp.linear.transitive-subgroup-factorisation
    rel: same-idea-as
    to: grp.sylow.frattini-argument
    reason: Both correct an arbitrary element of G by an element of a transitive subgroup so that it fixes a chosen point; there the points are the Sylow subgroups of a normal subgroup.
  - from: grp.linear.a5-by-iwasawa
    rel: equivalent-to
    to: grp.permutations.a5-simple
    reason: Both state that A_5 is simple. The proof here checks the four hypotheses of the criterion; the proofs there count conjugacy classes or catch a 3-cycle.
  - from: grp.linear.iwasawa
    rel: uses
    to: grp.homs.second-isomorphism
    reason: Proof A turns G = NA into G/N isomorphic to A/(A ∩ N), which is abelian because A is.
  - from: grp.linear.iwasawa-with-solvable-subgroup
    rel: generalises
    to: grp.linear.iwasawa
    reason: With G perfect, an abelian A is a solvable A, and the solvable version gives the same conclusion that G/K is simple.
  - from: grp.linear.false-perfect-two-transitive-is-simple
    rel: contrasts-with
    to: grp.linear.iwasawa
    reason: The two affine groups are perfect, faithful and 2-transitive, and are not simple; so the subgroup A of the criterion cannot be left out.
  - from: x.grp.linear.iwasawa.16
    rel: illuminates
    to: grp.permutations.normal-subgroups-of-sn
    reason: Part (d) finds the normal subgroups of S_n for n at least 5 from the action on 2-element subsets, without using that A_n is simple.
checks:
  scripts: [checks/iwasawa.py]
  attack: {date: "2026-12-10", objections: 4, open: 0, note: "Mathematical review and independent SageMath checks of the finite actions."}
---

# Iwasawa's criterion for simplicity

Throughout, $G$ is a group with identity $e$, acting on the left on a set $X$ ([[grp.actions.action]]). The notation and the words used below are these.

- $G_x = \lbrace g \in G : g \cdot x = x \rbrace$ is the *stabiliser* of $x \in X$, and $K = \bigcap_{x \in X} G_x$, the set of elements fixing every point, is the *kernel* of the action ([[grp.actions.kernel-of-action]]). $K$ is a normal subgroup of $G$. The action is *faithful* if $K = \lbrace e \rbrace$. For $g \in G$, $G_{g \cdot x} = g\,G_x\,g^{-1}$ ([[grp.actions.stabilisers-conjugate]]).
- For a subgroup $H \le G$ and $x \in X$, $H \cdot x = \lbrace h \cdot x : h \in H \rbrace$ is the orbit of $x$ under $H$. $H$ is *transitive* on $X$ if $H \cdot x = X$ for one (equivalently every) $x$.
- The action of $G$ is *$2$-transitive* if $X$ has at least two points and for all $x \ne y$ and $x' \ne y'$ in $X$ some $g \in G$ has $g \cdot x = x'$ and $g \cdot y = y'$ ([[grp.permutations.k-transitive]]).
- For a transitive action, a *block* is a non-empty subset $B \subseteq X$ such that for every $g \in G$ either $gB = B$ or $gB \cap B = \emptyset$, where $gB = \lbrace g \cdot b : b \in B \rbrace$ ([[grp.permutations.block]]). The one-point subsets and $X$ are blocks.
- The action is *primitive* if it is transitive, $X$ has at least two points, and the only blocks are the one-point subsets and $X$ ([[grp.permutations.primitive-group]]). The condition that $X$ has at least two points is part of the definition in this lesson; it keeps the trivial group acting on one point out of every statement.
- A subgroup $M$ of $G$ is *maximal* if $M \ne G$ and the only subgroups $H$ with $M \le H \le G$ are $M$ and $G$ ([[grp.foundations.maximal-subgroup]]).
- $[x, y] = x y x^{-1} y^{-1}$ is the *commutator* of $x, y \in G$ ([[grp.solvable.commutator]]). The *derived subgroup* $G'$ is the subgroup generated by all commutators; it is normal, and for $N \trianglelefteq G$ the quotient $G/N$ is abelian exactly when $G' \le N$ ([[grp.solvable.derived-subgroup]], [[grp.solvable.abelian-quotient-criterion]]). $G$ is *perfect* if $G = G'$ ([[grp.solvable.perfect-group]]).
- A group is *simple* if it is not the trivial group and its only normal subgroups are the trivial subgroup and itself ([[grp.homs.simple-group]]).
- For a subgroup $A \le G$, *the conjugates of $A$ generate $G$* means that $G$ is the subgroup generated by the union of the subgroups $gAg^{-1}$, $g \in G$. That subgroup is always normal in $G$; it is the normal closure of $A$ ([[grp.cosets.normal-closure]]).

Matrices follow the conventions of the cluster: vectors are columns, $E_{12}(b) = \begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}$, and on the projective line $P^1(F) = F \cup \lbrace \infty \rbrace$ the point $\infty$ is $\langle e_1 \rangle$ and $z \in F$ is $\langle (z, 1) \rangle$, so that the matrix with rows $(a, b)$ and $(c, d)$ acts by $z \mapsto (az + b)/(cz + d)$.

## Two cases first

<!-- unit: kind=pair id=grp.linear.pair-a5-on-five-points-and-sl2-f5-on-six check=attacked,script -->
**Two cases: $A_5$ on five points, and $SL_2(\mathbb{F}_5)$ on the six points of the projective line.**

*Case 1.* $A_5$ acts on $\lbrace 1, 2, 3, 4, 5 \rbrace$. Only the identity fixes every point. The stabiliser of the point $5$ is $A_4$, the even permutations of $\lbrace 1, 2, 3, 4 \rbrace$, of order $12$. Inside it sits

$$V = \lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace ,$$

which is an abelian subgroup, and is normal in $A_4$: conjugating by a permutation of $\lbrace 1, 2, 3, 4 \rbrace$ relabels the points, and these three are all the products of two disjoint transpositions on four points. For $g \in A_5$ the conjugate $gVg^{-1}$ consists of $e$ and the three products of two disjoint transpositions on the four points other than $g(5)$. As $g$ varies there are five such subgroups, one for each point left out, and between them they contain all $15$ products of two disjoint transpositions in $A_5$. Those $15$ elements generate $A_5$: for example

$$(1\,2)(4\,5)\cdot(2\,3)(4\,5) = (1\,2)(2\,3) = (1\,2\,3),$$

and in the same way every $3$-cycle is a product of two of them. Listing the normal subgroups of $A_5$ by machine gives two: $\lbrace e \rbrace$ and $A_5$.

*Case 2.* $G = SL_2(\mathbb{F}_5)$, of order $120$, acts on the six points $\infty, 0, 1, 2, 3, 4$ of $P^1(\mathbb{F}_5)$. The elements fixing every point are $I$ and $-I$. The stabiliser of $\infty$ is the group of upper triangular matrices of determinant $1$,

$$G_\infty = \left\lbrace \begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix} : a \in \mathbb{F}_5^\ast,\ b \in \mathbb{F}_5 \right\rbrace ,$$

of order $4 \cdot 5 = 20$; such a matrix acts by $z \mapsto a^2 z + ab$. Inside it sits

$$A = \lbrace E_{12}(b) : b \in \mathbb{F}_5 \rbrace , \qquad E_{12}(b) : z \mapsto z + b,$$

of order $5$, which is abelian because $E_{12}(b)E_{12}(c) = E_{12}(b + c)$. It is normal in $G_\infty$: for $h \in G_\infty$ with diagonal entries $a, a^{-1}$, a multiplication of matrices gives $h\,E_{12}(b)\,h^{-1} = E_{12}(a^2 b)$. For $g \in G$ the conjugate $gAg^{-1}$ consists of $I$ and the four transvections whose direction is the point $g \cdot \infty$. There are six such subgroups, one for each point; their union has $1 + 6 \cdot 4 = 25$ elements, and these generate all of $G$. Listing the normal subgroups of $G$ by machine gives three: $\lbrace I \rbrace$, $\lbrace I, -I \rbrace$ and $G$.

| | $A_5$ | $SL_2(\mathbb{F}_5)$ |
|---|---|---|
| acts on | $5$ points | $6$ points |
| the action is | $2$-transitive | $2$-transitive |
| kernel $K$ | $\lbrace e \rbrace$ | $\lbrace I, -I \rbrace$ |
| stabiliser of a point | $A_4$, order $12$ | upper triangular, order $20$ |
| abelian normal subgroup $A$ of the stabiliser | $V$, order $4$ | the matrices $E_{12}(b)$, order $5$ |
| conjugates of $A$ in $G$ | $5$, one for each point | $6$, one for each point |
| the conjugates of $A$ generate | $A_5$ | $SL_2(\mathbb{F}_5)$ |
| derived subgroup | $A_5$ | $SL_2(\mathbb{F}_5)$ |
| normal subgroups | $\lbrace e \rbrace$, $A_5$ | $\lbrace I \rbrace$, $K$, $SL_2(\mathbb{F}_5)$ |

**What do the two cases share?** In each, compare the list of normal subgroups with the kernel $K$. Which rows of the table would you expect to be responsible?

<details><summary>Answer</summary>

In both cases every normal subgroup of $G$ is either contained in $K$ or is all of $G$; so $G/K$ has no normal subgroups other than the trivial one and itself. The groups are different, and so are the sets, but the same four things are true of both. The action is $2$-transitive (what is used is the weaker property of being primitive). A point stabiliser has an *abelian* normal subgroup $A$. The conjugates of $A$ generate the whole group. And the group is equal to its derived subgroup.

Iwasawa's criterion ([[grp.linear.iwasawa]]) says that these four properties force the conclusion: a normal subgroup $N$ that moves some point is transitive, hence $G = NG_x$, hence $NA$ is normal and so contains every conjugate of $A$, hence $G = NA$ and $G/N$ is abelian, hence $N = G$. For $A_5$ the four properties are proved in [[grp.linear.a5-by-iwasawa]] below, which makes the machine's list a theorem. For $SL_2(\mathbb{F}_5)$, and for $SL_n(F)$ in general, they are proved in [[grp.linear.psl-simple]].

</details>

## Statements

In this section $G$ acts on $X$ with kernel $K$, as at the top.

<!-- unit: kind=theorem id=grp.linear.primitive-iff-maximal-stabiliser check=attacked -->
**Theorem (blocks and the subgroups above a stabiliser).** Let $G$ act transitively on $X$, let $X$ have at least two points, and let $x \in X$.

1. If $H$ is a subgroup with $G_x \le H \le G$, then $H \cdot x$ is a block containing $x$.
2. If $B$ is a block containing $x$, then $G_B = \lbrace g \in G : gB = B \rbrace$ is a subgroup with $G_x \le G_B \le G$.
3. The maps $H \mapsto H \cdot x$ and $B \mapsto G_B$ are inverse to one another: $G_{H \cdot x} = H$ and $G_B \cdot x = B$. Under them $G_x$ corresponds to $\lbrace x \rbrace$ and $G$ to $X$.
4. The action is primitive if and only if $G_x$ is a maximal subgroup of $G$.

This is [[grp.permutations.primitive-iff-stabiliser-maximal]]; it is proved here because every later proof of this lesson uses statement 4. Transitivity is used in the second half of statement 3, to get $G_B \cdot x = B$, and in statement 4. The hypothesis that $X$ has at least two points is used only in statement 4, to know that $G_x \ne G$.

<!-- unit: kind=theorem id=grp.linear.normal-subgroups-of-primitive-groups check=attacked -->
**Theorem (normal subgroups of primitive groups).** Let $N \trianglelefteq G$.

1. For $g \in G$ and $x \in X$, $g(N \cdot x) = N \cdot (g \cdot x)$: every element of $G$ carries each orbit of $N$ onto an orbit of $N$. If $G$ is transitive on $X$, every orbit of $N$ is a block.
2. If the action of $G$ is primitive, then either $N \le K$, so that $N$ fixes every point of $X$, or $N$ is transitive on $X$.
3. A $2$-transitive action is primitive.

Statement 1 does not need primitivity, and its first sentence does not need transitivity ([[grp.actions.normal-subgroup-orbits-equal-size]] has it together with the fact that the orbits of $N$ have one size). Normality of $N$ is needed in statements 1 and 2: in $A_5$ on five points the subgroup $\langle (1\,2\,3) \rangle$ is neither inside $K = \lbrace e \rbrace$ nor transitive. Statement 2 is [[grp.permutations.normal-subgroup-of-primitive-group]] and statement 3 is [[grp.permutations.two-transitive-is-primitive]].

<!-- unit: kind=theorem id=grp.linear.transitive-subgroup-factorisation check=attacked -->
**Theorem (a transitive subgroup and a point stabiliser fill the group).** Let $H \le G$ be a subgroup that is transitive on $X$, and let $x \in X$. Then

$$G = H\,G_x = \lbrace hs : h \in H,\ s \in G_x \rbrace .$$

$H$ need not be normal. This is one direction of [[grp.actions.transitive-subgroup-factorisation]], which also has the converse: if $G$ is transitive and $G = HG_x$ then $H$ is transitive.

<!-- unit: kind=theorem id=grp.linear.iwasawa check=attacked -->
**Theorem (Iwasawa's criterion).** Let $G$ act primitively on $X$ with kernel $K$. Suppose that for some point $x \in X$ there is a subgroup $A$ of $G$ such that

- (i) $A \le G_x$ and $A$ is normal in $G_x$;
- (ii) $A$ is abelian;
- (iii) the conjugates $gAg^{-1}$, $g \in G$, generate $G$.

Then:

1. Let $N$ be a normal subgroup of $G$. Then either $N \le K$, or $G = NA$ and $N \ge G'$. In particular every normal subgroup of $G$ is contained in $K$ or contains $G'$.
2. If in addition $G$ is perfect, then $G/K$ is a simple group.

Each hypothesis is used once. Primitivity makes a normal subgroup outside $K$ transitive, so that $G = NG_x$. Normality of $A$ in $G_x$ makes $NA$ normal in $G = NG_x$. Hypothesis (iii) then gives $G = NA$. That $A$ is abelian makes $G/N$ abelian. Perfectness turns "$N$ contains $G'$" into "$N = G$". None can be dropped: see the false statements below. The subgroup $A$ is not assumed normal in $G$. If it were, (iii) would say $A = G$, so $G$ would be abelian.

<!-- unit: kind=theorem id=grp.linear.iwasawa-with-solvable-subgroup check=attacked -->
**Theorem (the criterion with a solvable subgroup).** Let $G$ act primitively on $X$ with kernel $K$, let $x \in X$, and let $A$ be a subgroup satisfying (i) and (iii) of [[grp.linear.iwasawa]] that is *solvable* ([[grp.solvable.solvable-group]]) but perhaps not abelian.

1. Every normal subgroup $N$ of $G$ either is contained in $K$ or satisfies $G = NA$; in the second case $G/N$ is solvable.
2. If $G$ is perfect, then $G/K$ is simple.
3. In particular: if $G$ is perfect, acts primitively on $X$, and the stabiliser $G_x$ of one point is solvable, then $G/K$ is simple.

In statement 1 the conclusion "$N$ contains $G'$" is lost: see [[grp.linear.false-solvable-version-without-perfect]]. Statement 3 takes $A = G_x$; part of its proof is that hypothesis (iii) then holds without being assumed.

<!-- unit: kind=theorem id=grp.linear.a5-by-iwasawa check=attacked,script -->
**Theorem ($A_5$ is simple, by the criterion).** Let $A_5$ act on $X = \lbrace 1, 2, 3, 4, 5 \rbrace$.

1. The action is $2$-transitive, hence primitive, and its kernel is $\lbrace e \rbrace$.
2. The stabiliser of $5$ is $A_4$, and $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ is an abelian normal subgroup of it.
3. The conjugates of $V$ in $A_5$ are the five four-groups $V_j$, $j \in X$, where $V_j$ consists of $e$ and the three products of two disjoint transpositions that fix $j$. Their union is $e$ together with the $15$ products of two disjoint transpositions, and these generate $A_5$.
4. $[(1\,2\,3), (1\,2\,4)] = (1\,2)(3\,4)$, and $A_5$ is perfect.
5. $A_5$ is simple.

## Proofs

<!-- unit: kind=proof id=grp.linear.primitive-iff-maximal-stabiliser.proof-blocks-are-orbits-of-overgroups of=grp.linear.primitive-iff-maximal-stabiliser check=attacked -->
**Proof of the theorem on blocks and the subgroups above a stabiliser.**

*Idea.* A subgroup containing $G_x$ sweeps $x$ out to a block, and a block is remembered by the subgroup of elements that keep it in place. Check that each construction lands where it should and that the two undo one another.

*Statement 1.* Let $G_x \le H \le G$ and $B = H \cdot x$. Then $x = e \cdot x \in B$. Let $g \in G$ with $gB \cap B \ne \emptyset$, say $g \cdot (h \cdot x) = h' \cdot x$ with $h, h' \in H$. Then $h'^{-1} g h$ fixes $x$, so it lies in $G_x \le H$, and therefore $g \in h' H h^{-1} = H$. For $g \in H$ we have $gB = (gH) \cdot x = H \cdot x = B$. So $gB \cap B \ne \emptyset$ forces $gB = B$, and $B$ is a block.

*Statement 2.* Let $B$ be a block with $x \in B$. $G_B$ contains $e$; if $gB = B$ and $hB = B$ then $(gh)B = g(hB) = B$ and $g^{-1}B = g^{-1}(gB) = B$. So $G_B$ is a subgroup. If $g \in G_x$ then $x = g \cdot x \in gB \cap B$, so $gB = B$ because $B$ is a block. So $G_x \le G_B$.

*Statement 3.* First, $G_{H \cdot x} = H$. If $g \in H$ then $g(H \cdot x) = H \cdot x$, as in statement 1. If $g(H \cdot x) = H \cdot x$ then $g \cdot x = h \cdot x$ for some $h \in H$, so $h^{-1}g \in G_x \le H$ and $g \in H$.

Second, $G_B \cdot x = B$. If $g \in G_B$ then $g \cdot x \in gB = B$. Conversely let $y \in B$. By transitivity $y = g \cdot x$ for some $g \in G$. Then $y \in gB \cap B$, so $gB = B$ and $g \in G_B$; hence $y \in G_B \cdot x$.

Finally $G_x \cdot x = \lbrace x \rbrace$ and $G \cdot x = X$ by transitivity.

*Statement 4.* Since $G$ is transitive and $X$ has at least two points, some element of $G$ moves $x$, so $G_x \ne G$.

Suppose the action is primitive and $G_x \le H \le G$. By statement 1, $H \cdot x$ is a block, so it is $\lbrace x \rbrace$ or $X$. If $H \cdot x = \lbrace x \rbrace$ then $H \le G_x$, so $H = G_x$. If $H \cdot x = X = G \cdot x$ then $H = G_{H \cdot x} = G_{G \cdot x} = G$ by statement 3. So $G_x$ is maximal.

Suppose $G_x$ is maximal, and let $B$ be any block. Choose $b \in B$ and, by transitivity, $g \in G$ with $g \cdot b = x$. The set $gB$ is a block: if $h(gB) \cap gB \ne \emptyset$ then $(g^{-1}hg)B \cap B \ne \emptyset$, so $(g^{-1}hg)B = B$ and $h(gB) = gB$. It contains $x$. By statement 2, $G_{gB}$ is a subgroup containing $G_x$, so it is $G_x$ or $G$, and by statement 3, $gB = G_{gB} \cdot x$ is $\lbrace x \rbrace$ or $X$. So $B = g^{-1}(gB)$ is a one-point set or $X$. The action is transitive on at least two points by hypothesis, so it is primitive. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.stabiliser]], [[grp.permutations.block]], [[grp.permutations.primitive-group]], [[grp.foundations.maximal-subgroup]].

*Packaging.* Direct; statement 4 is two implications, each direct.

<!-- unit: kind=proof id=grp.linear.normal-subgroups-of-primitive-groups.proof-orbits-of-a-normal-subgroup-are-blocks of=grp.linear.normal-subgroups-of-primitive-groups check=attacked -->
**Proof A of statements 1 and 2 on normal subgroups: the orbits of $N$ are blocks.**

*Idea.* Because $gN = Ng$, an element $g$ carries the orbit of $x$ under $N$ onto the orbit of $g \cdot x$. So the orbits of $N$ are permuted by $G$, which makes each of them a block ([[tech.use-orbits-of-a-normal-subgroup-as-blocks]]).

*Statement 1.* Let $g \in G$ and $x \in X$. Since $N$ is normal, $gN = Ng$ as sets. So

$$g(N \cdot x) = \lbrace (gn) \cdot x : n \in N \rbrace = \lbrace (n'g) \cdot x : n' \in N \rbrace = N \cdot (g \cdot x).$$

Now let $G$ be transitive and $B = N \cdot x$. For $g \in G$ the set $gB = N \cdot (g \cdot x)$ is again an orbit of $N$. Two orbits of $N$ are equal or disjoint ([[grp.actions.orbits-partition]]). So $gB = B$ or $gB \cap B = \emptyset$: $B$ is a block.

*Statement 2.* Let the action be primitive and fix $x \in X$. By statement 1 the orbit $N \cdot x$ is a block, so it is $X$ or $\lbrace x \rbrace$. If $N \cdot x = X$, then $N$ is transitive. If $N \cdot x = \lbrace x \rbrace$, then for every $g \in G$ statement 1 gives $N \cdot (g \cdot x) = g(N \cdot x) = \lbrace g \cdot x \rbrace$, so $N$ fixes $g \cdot x$. Every point of $X$ is $g \cdot x$ for some $g$, because $G$ is transitive. So $N$ fixes every point: $N \le K$. $\blacksquare$

*Uses.* [[grp.actions.orbits-partition]], [[grp.permutations.block]], [[grp.permutations.primitive-group]]; normality of $N$ in the form $gN = Ng$.

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.normal-subgroups-of-primitive-groups.proof-stabiliser-is-maximal of=grp.linear.normal-subgroups-of-primitive-groups check=attacked -->
**Proof B of statement 2 on normal subgroups: $NG_x$ lies above a maximal subgroup.**

*Idea.* The product $NG_x$ is a subgroup containing the maximal subgroup $G_x$, so it is $G_x$ or $G$ ([[tech.supplement-a-maximal-subgroup]]). The first case puts $N$ inside every stabiliser; the second makes $N$ transitive.

Let the action be primitive and fix $x \in X$. By statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]], $G_x$ is a maximal subgroup. Because $N$ is normal, $NG_x = \lbrace ns : n \in N, s \in G_x \rbrace$ is a subgroup of $G$ ([[grp.cosets.product-is-subgroup]]), and it contains $G_x$. So $NG_x = G_x$ or $NG_x = G$.

*Case $NG_x = G_x$.* Then $N \le G_x$. For every $g \in G$, $N = gNg^{-1} \le gG_xg^{-1} = G_{g \cdot x}$, by normality of $N$ and [[grp.actions.stabilisers-conjugate]]. Since $G$ is transitive, every point is some $g \cdot x$, so $N$ lies in every stabiliser: $N \le K$.

*Case $NG_x = G$.* Then $X = G \cdot x = (NG_x) \cdot x = N \cdot (G_x \cdot x) = N \cdot x$, so $N$ is transitive. $\blacksquare$

*Uses.* [[grp.linear.primitive-iff-maximal-stabiliser]], [[grp.cosets.product-is-subgroup]], [[grp.actions.stabilisers-conjugate]], [[grp.actions.kernel-of-action]].

*Packaging.* Direct, in two cases.

<!-- unit: kind=proof id=grp.linear.normal-subgroups-of-primitive-groups.proof-two-transitive-through-the-stabiliser of=grp.linear.normal-subgroups-of-primitive-groups check=attacked -->
**Proof of statement 3: in a $2$-transitive action the stabiliser of a point is maximal.**

*Idea.* A subgroup $H$ strictly above $G_x$ contains an element moving $x$. Any other element moving $x$ differs from it only by elements of $G_x$, since $G_x$ can carry one point other than $x$ to any other.

Let the action be $2$-transitive. It is transitive: given $x, x' \in X$, choose $y \ne x$ and $y' \ne x'$ (possible since $X$ has at least two points) and take $g$ with $g \cdot x = x'$, $g \cdot y = y'$. Fix $x$, let $G_x \le H \le G$ with $H \ne G_x$, and choose $h \in H$ with $h \cdot x \ne x$. Let $g \in G$. If $g \cdot x = x$ then $g \in G_x \le H$. If $g \cdot x \ne x$, then $(x, h \cdot x)$ and $(x, g \cdot x)$ are two pairs of distinct points, so some $k \in G$ has $k \cdot x = x$ and $k \cdot (h \cdot x) = g \cdot x$. Then $(kh)^{-1}g$ fixes $x$, so $g \in kh\,G_x$. Here $k \in G_x \le H$, $h \in H$ and $G_x \le H$, so $g \in H$. Hence $H = G$, and $G_x$ is maximal ($G_x \ne G$ because $G$ is transitive on at least two points). By statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]] the action is primitive. $\blacksquare$

*Uses.* [[grp.linear.primitive-iff-maximal-stabiliser]], [[grp.permutations.k-transitive]].

*Packaging.* Direct.

**Comparing the proofs.** Proofs A and B of statement 2 are two views of one correspondence, the one in [[grp.linear.primitive-iff-maximal-stabiliser]]: Proof A works on the side of blocks and Proof B on the side of subgroups, and the block $N \cdot x$ of Proof A corresponds to the subgroup $NG_x$ of Proof B. Proof A needs nothing beyond the definition of a block, and it shows more: for any transitive group the orbits of a normal subgroup form a system of blocks, which is what goes wrong in [[grp.linear.false-iwasawa-without-primitive]]. Proof B is the form in which the result is used in the criterion, since it produces the factorisation $G = NG_x$ in the same breath. Statement 3 also has a proof on the side of blocks: a block containing $x$ and $y \ne x$ is pushed onto any third point by an element fixing $x$. That proof is given under [[grp.linear.sl-two-transitive-on-points]]; the proof here is its translation to subgroups. Read in double cosets, the proof here says that $G = G_x \cup G_xhG_x$ for any $h \notin G_x$; for $GL_2(F)$ acting on the projective line, with $x = \infty$, this is the decomposition $GL_2(F) = B \cup BwB$ of [[grp.linear.bruhat-gl2]].

<!-- unit: kind=proof id=grp.linear.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element of=grp.linear.transitive-subgroup-factorisation check=attacked -->
**Proof of the factorisation $G = HG_x$.**

*Idea.* Given $g$, let $H$ do what $g$ does to the point $x$; what is left over fixes $x$ ([[tech.frattini-argument]]).

Let $g \in G$. Since $H$ is transitive there is $h \in H$ with $h \cdot x = g \cdot x$. Then $(h^{-1}g) \cdot x = h^{-1} \cdot (g \cdot x) = h^{-1} \cdot (h \cdot x) = x$, so $s = h^{-1}g \in G_x$, and $g = hs \in HG_x$. $\blacksquare$

*Uses.* [[grp.actions.action]]. A second proof, by counting when $G$ is finite, is [[grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula]].

*Packaging.* Direct.

<!-- unit: kind=proof id=grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser of=grp.linear.iwasawa check=attacked -->
**Proof A of Iwasawa's criterion: $NA$ is normal, so it is everything.**

*Idea.* A normal subgroup $N$ outside $K$ is transitive, so $G = NG_x$. Both $N$ and $G_x$ normalise $NA$, so $NA$ is normal in $G$. A normal subgroup containing $A$ contains every conjugate of $A$, so $NA = G$, and then $G/N$ is a quotient of the abelian group $A$.

*Statement 1.* Let $N \trianglelefteq G$ and suppose $N \not\le K$.

*Step 1: $N$ is transitive.* The action is primitive and $N \not\le K$, so $N$ is transitive by statement 2 of [[grp.linear.normal-subgroups-of-primitive-groups]].

*Step 2: $G = NG_x$.* This is [[grp.linear.transitive-subgroup-factorisation]] for the transitive subgroup $N$ and the point $x$ of the hypotheses.

*Step 3: $NA$ is a normal subgroup of $G$.* It is a subgroup because $N$ is normal ([[grp.cosets.product-is-subgroup]]). Let $g \in G$ and write $g = ns$ with $n \in N$, $s \in G_x$, by step 2. First, $s(NA)s^{-1} = (sNs^{-1})(sAs^{-1}) = NA$: here $sNs^{-1} = N$ because $N \trianglelefteq G$, and $sAs^{-1} = A$ because $A \trianglelefteq G_x$ by hypothesis (i). Second, $n(NA)n^{-1} = NA$, because $n \in N \le NA$ and $NA$ is a subgroup. So $g(NA)g^{-1} = n\big(s(NA)s^{-1}\big)n^{-1} = NA$.

*Step 4: $G = NA$.* For every $g \in G$, $gAg^{-1} \le g(NA)g^{-1} = NA$ by step 3. So the subgroup $NA$ contains every conjugate of $A$, and by hypothesis (iii) these generate $G$. Hence $G = NA$.

*Step 5: $G' \le N$.* By the second isomorphism theorem ([[grp.homs.second-isomorphism]]), applied to the subgroup $A$ and the normal subgroup $N$,

$$G/N = NA/N \cong A/(A \cap N).$$

$A$ is abelian by hypothesis (ii), so $A/(A \cap N)$ is abelian, so $G/N$ is abelian, and therefore $G' \le N$ ([[grp.solvable.abelian-quotient-criterion]]).

*Statement 2.* Let $G$ be perfect. The group $G/K$ is not trivial: $G$ is transitive on a set with at least two points, so some element of $G$ moves a point and is not in $K$. Let $\overline{M}$ be a normal subgroup of $G/K$. By the correspondence theorem ([[grp.homs.correspondence]]), $\overline{M} = N/K$ for a normal subgroup $N$ of $G$ with $K \le N$. By statement 1, either $N \le K$, and then $N = K$ and $\overline{M}$ is the trivial subgroup; or $N \ge G' = G$, and then $\overline{M} = G/K$. So $G/K$ is simple. $\blacksquare$

*Uses.* [[grp.linear.normal-subgroups-of-primitive-groups]], [[grp.linear.transitive-subgroup-factorisation]], [[grp.cosets.product-is-subgroup]], [[grp.homs.second-isomorphism]], [[grp.solvable.abelian-quotient-criterion]], [[grp.homs.correspondence]].

*Packaging.* Direct. Techniques: [[tech.multiply-by-a-normal-subgroup]] (the subgroup $NA$), [[tech.slide-across-the-diamond]] (step 5), [[tech.catch-one-generator-and-conjugate]] in the form "a normal subgroup containing $A$ contains all its conjugates" (step 4).

<!-- unit: kind=proof id=grp.linear.iwasawa.proof-pass-to-the-quotient of=grp.linear.iwasawa check=attacked -->
**Proof B of statement 1 of the criterion: look at $A$ from inside $G/N$.**

*Idea.* In $G/N$ the image of $G_x$ is everything, so the image of $A$ is a normal subgroup of $G/N$. A normal subgroup is its own only conjugate; so the hypothesis that the conjugates of $A$ generate $G$ says, in $G/N$, that the image of $A$ is the whole group ([[tech.work-in-a-quotient]]).

Let $N \trianglelefteq G$ with $N \not\le K$, and let $\pi : G \to G/N$ be the quotient map. As in steps 1 and 2 of Proof A, $G = NG_x$. So every element of $G/N$ is $\pi(ns) = \pi(s)$ with $s \in G_x$: $\pi(G_x) = G/N$.

The subgroup $\pi(A)$ is normal in $G/N$: an element of $G/N$ is $\pi(s)$ with $s \in G_x$, and $\pi(s)\pi(A)\pi(s)^{-1} = \pi(sAs^{-1}) = \pi(A)$ by hypothesis (i).

For every $g \in G$, $\pi(gAg^{-1}) = \pi(g)\pi(A)\pi(g)^{-1} = \pi(A)$, by the normality just proved. By hypothesis (iii), $G$ is generated by the subgroups $gAg^{-1}$, so $G/N = \pi(G)$ is generated by their images, each of which is $\pi(A)$. Hence $G/N = \pi(A)$. This is the image of an abelian group under a homomorphism, so it is abelian, and $G' \le N$ ([[grp.solvable.abelian-quotient-criterion]]). Also $G/N = \pi(A)$ says that every $g \in G$ lies in a coset $aN = Na$ with $a \in A$, that is, $G = NA$. $\blacksquare$

*Uses.* [[grp.linear.normal-subgroups-of-primitive-groups]], [[grp.linear.transitive-subgroup-factorisation]], [[grp.solvable.abelian-quotient-criterion]].

*Packaging.* Direct.

**Comparing the proofs.** Proofs A and B have the same idea in two packagings, and count as one: "the image of $A$ in $G/N$ is normal" is the statement "$NA$ is normal in $G$" read through the correspondence between subgroups of $G/N$ and subgroups of $G$ containing $N$. Proof A stays inside $G$ and needs the second isomorphism theorem to name the quotient. Proof B needs no isomorphism theorem, and shows why the hypothesis is about *conjugates* of $A$: in the quotient they all become one subgroup. Neither is more general than the other. No proof of the criterion by a different idea is known to the writer. Exercise 6 gives a third packaging, element by element, which never mentions that $NA$ is normal.

<!-- unit: kind=proof id=grp.linear.iwasawa-with-solvable-subgroup.proof-perfect-and-solvable-is-trivial of=grp.linear.iwasawa-with-solvable-subgroup check=attacked -->
**Proof of the criterion with a solvable subgroup.**

*Idea.* The first four steps of Proof A never used that $A$ is abelian, so $G = NA$ still holds and $G/N$ is a quotient of $A$, hence solvable. If $G$ is perfect then $G/N$ is perfect too, and a group that is both perfect and solvable is trivial.

*Statement 1.* Let $N \trianglelefteq G$ with $N \not\le K$. Steps 1 to 4 of [[grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser]] use primitivity and hypotheses (i) and (iii) only, so $G = NA$. By the second isomorphism theorem $G/N \cong A/(A \cap N)$, a quotient of the solvable group $A$, which is solvable ([[grp.solvable.closure-properties]]).

*A perfect solvable group is trivial.* Let $Q$ be solvable: there are subgroups $Q = Q_0 \ge Q_1 \ge \dots \ge Q_m = \lbrace e \rbrace$ with $Q_{i+1} \trianglelefteq Q_i$ and $Q_i/Q_{i+1}$ abelian ([[grp.solvable.solvable-group]]). Let $Q$ also be perfect. If $Q_i = Q$, then $Q/Q_{i+1}$ is abelian, so $Q' \le Q_{i+1}$, and $Q' = Q$ gives $Q_{i+1} = Q$. Starting from $Q_0 = Q$, this gives $Q_m = Q$, so $Q = \lbrace e \rbrace$.

*Statement 2.* Let $G$ be perfect and $N \trianglelefteq G$ with $N \not\le K$. Every commutator of $G/N$ is the image of a commutator of $G$, and $G$ is generated by its commutators, so $G/N$ is generated by commutators: it is perfect ([[grp.solvable.derived-subgroup-functorial]]). It is solvable by statement 1. So $G/N$ is trivial and $N = G$. Hence every normal subgroup of $G$ is contained in $K$ or equal to $G$, and $G/K$ is simple by the argument for statement 2 in Proof A of the criterion.

*Statement 3.* Take $A = G_x$. It satisfies (i), since $G_x \trianglelefteq G_x$, and it is solvable by hypothesis. For (iii), let $M$ be the subgroup generated by the conjugates of $G_x$. It is normal in $G$ and contains $G_x$, which is a maximal subgroup by statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]]. So $M = G_x$ or $M = G$.

Suppose $M = G_x$. Then $G_x$ is normal in $G$, so $G_{g \cdot x} = gG_xg^{-1} = G_x$ for all $g$; as $G$ is transitive, $G_x$ fixes every point, so $G_x = K$. Since $G_x = K$ is maximal in $G$, the correspondence theorem shows that the group $G/K$ has no subgroups other than the trivial one and itself; and $G/K$ is not trivial. So $G/K$ is generated by any one of its non-identity elements, hence is cyclic, hence abelian. Then $G' \le K \ne G$, which contradicts $G = G'$.

So $M = G$, which is (iii), and statement 2 applies. $\blacksquare$

*Uses.* [[grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser]] (steps 1 to 4 and the argument for statement 2), [[grp.homs.second-isomorphism]], [[grp.solvable.closure-properties]], [[grp.solvable.solvable-group]], [[grp.solvable.derived-subgroup-functorial]], [[grp.linear.primitive-iff-maximal-stabiliser]], [[grp.homs.correspondence]].

*Packaging.* Direct; inside statement 3, one case is excluded by contradiction. Techniques: [[tech.ask-what-the-proof-used]] (rereading Proof A for where "abelian" enters); [[tech.slide-across-the-diamond]] in statement 1; [[tech.combine-all-conjugates]] and [[tech.supplement-a-maximal-subgroup]] in statement 3.

<!-- unit: kind=proof id=grp.linear.a5-by-iwasawa.proof-check-the-hypotheses of=grp.linear.a5-by-iwasawa check=attacked,script -->
**Proof that $A_5$ is simple: check the hypotheses.**

*Idea.* Each of the four hypotheses of the criterion is a short computation with cycle types. Conjugation relabels the points of a cycle ([[grp.permutations.conjugation-relabels]]): $\sigma(a\,b)(c\,d)\sigma^{-1} = (\sigma(a)\,\sigma(b))(\sigma(c)\,\sigma(d))$.

*Statement 1.* Let $a \ne b$ and $c \ne d$ in $X$. Some $\sigma \in S_5$ has $\sigma(a) = c$ and $\sigma(b) = d$. If $\sigma$ is odd, replace it by $\sigma\tau$, where $\tau$ is the transposition of two of the three points other than $a$ and $b$; then $\sigma\tau$ is even and still sends $a$ to $c$ and $b$ to $d$. So $A_5$ is $2$-transitive, and the action is primitive by statement 3 of [[grp.linear.normal-subgroups-of-primitive-groups]]. A permutation that fixes every point is $e$, so $K = \lbrace e \rbrace$.

*Statement 2.* An even permutation fixing $5$ is an even permutation of $\lbrace 1, 2, 3, 4 \rbrace$, so the stabiliser is $A_4$. Each of the three non-identity elements of $V$ has square $e$, and the product of two of them, in either order, is the third; for instance $(1\,2)(3\,4) \cdot (1\,3)(2\,4) = (1\,4)(2\,3)$. So $V$ is an abelian subgroup. If $\sigma$ permutes $\lbrace 1, 2, 3, 4 \rbrace$, then $\sigma(a\,b)(c\,d)\sigma^{-1}$ is again a product of two disjoint transpositions on $\lbrace 1, 2, 3, 4 \rbrace$, and $V$ contains all three of those. So $V$ is normal in $A_4$.

*Statement 3.* Let $g \in A_5$. By the relabelling rule, $gVg^{-1}$ consists of $e$ and the three products of two disjoint transpositions on the four points $g(1), g(2), g(3), g(4)$, that is, on the points other than $g(5)$. So $gVg^{-1} = V_{g(5)}$, and since $A_5$ is transitive every $V_j$ occurs. A product of two disjoint transpositions moves four points and fixes the fifth, say $j$, so it lies in $V_j$ and in no other; there are $5 \cdot 3 = 15$ of them. To see that they generate $A_5$, let $(a\,b\,c)$ be a $3$-cycle and let $d, e$ be the other two points. Since $(d\,e)$ commutes with $(b\,c)$ and has square the identity,

$$(a\,b)(d\,e) \cdot (b\,c)(d\,e) = (a\,b)(b\,c) = (a\,b\,c).$$

So the subgroup generated by the $15$ elements contains every $3$-cycle, and the $3$-cycles generate $A_5$ ([[grp.permutations.an-generated-by-3-cycles]]).

*Statement 4.* Put $x = (1\,2\,3)$ and $y = (1\,2\,4)$, so $x^{-1} = (1\,3\,2)$ and $y^{-1} = (1\,4\,2)$. Apply $y^{-1}$, then $x^{-1}$, then $y$, then $x$:

$$1 \mapsto 4 \mapsto 4 \mapsto 1 \mapsto 2, \qquad 2 \mapsto 1 \mapsto 3 \mapsto 3 \mapsto 1, \qquad 3 \mapsto 3 \mapsto 2 \mapsto 4 \mapsto 4, \qquad 4 \mapsto 2 \mapsto 1 \mapsto 2 \mapsto 3,$$

and $5$ is fixed. So $[x, y] = xyx^{-1}y^{-1} = (1\,2)(3\,4)$, and $(1\,2)(3\,4) \in A_5'$. Now let $t = (a\,b)(c\,d)$ be any product of two disjoint transpositions, fixing $j$. The permutation $\sigma$ with $\sigma(1) = a$, $\sigma(2) = b$, $\sigma(3) = c$, $\sigma(4) = d$, $\sigma(5) = j$ has $\sigma(1\,2)(3\,4)\sigma^{-1} = t$. If $\sigma$ is odd, replace it by $\sigma \cdot (1\,2)$, which is even and conjugates $(1\,2)(3\,4)$ to the same element $t$, because $(1\,2)$ commutes with $(1\,2)(3\,4)$. So $t$ is conjugate in $A_5$ to $(1\,2)(3\,4)$. The derived subgroup is normal, so it contains all $15$ such elements, and by statement 3 they generate $A_5$. Hence $A_5' = A_5$ ([[tech.write-generators-as-commutators]]).

*Statement 5.* By statements 1 to 4 the action of $A_5$ on $X$ is primitive with $K = \lbrace e \rbrace$, the subgroup $A = V$ satisfies (i), (ii) and (iii) at the point $x = 5$, and $A_5$ is perfect. By statement 2 of [[grp.linear.iwasawa]], $A_5 = A_5/K$ is simple. $\blacksquare$

*Uses.* [[grp.linear.iwasawa]], [[grp.linear.normal-subgroups-of-primitive-groups]], [[grp.permutations.conjugation-relabels]], [[grp.permutations.an-generated-by-3-cycles]].

*Packaging.* Direct. Techniques: [[tech.iwasawa-criterion]], [[tech.reach-a-known-generating-set]] (statement 3), [[tech.write-generators-as-commutators]] (statement 4). For two proofs of the same theorem by other ideas, counting class sizes and catching a $3$-cycle, see [[grp.permutations.a5-simple]].

## Examples and false neighbours

<!-- unit: kind=example id=grp.linear.eg-s4-on-four-points check=attacked,script -->
**Example ($S_4$ on four points: the hypotheses fail, as they must).** $S_4$ acts $2$-transitively, hence primitively, and faithfully on $\lbrace 1, 2, 3, 4 \rbrace$. The stabiliser of $4$ is $S_3$, the permutations of $\lbrace 1, 2, 3 \rbrace$. Its abelian normal subgroups are $\lbrace e \rbrace$ and $A_3 = \langle (1\,2\,3) \rangle$; the three subgroups of order $2$ are not normal in $S_3$. The conjugates of $A_3$ in $S_4$ are the four subgroups generated by a $3$-cycle, and they generate $A_4$, which has order $12$: every $3$-cycle is even, and the $3$-cycles generate $A_4$. So no subgroup $A$ satisfies (i), (ii) and (iii).

That is as it must be, because the conclusion of the criterion is false for this action. The four-group $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ is normal in $S_4$, is not contained in $K = \lbrace e \rbrace$, and does not contain $S_4' = A_4$. (That $S_4' = A_4$: the quotient $S_4/A_4$ has order $2$, so $S_4' \le A_4$; and $[(a\,b), (a\,c)] = (a\,b\,c)$ for distinct $a, b, c$, so $S_4'$ contains the $3$-cycles.) Following Proof A with $N = V_4$ and $A = A_3$: steps 1 to 3 go through, with $NA = V_4A_3 = A_4$, which is indeed normal. Step 4 stops, because the conjugates of $A_3$ generate only $A_4$.

<!-- unit: kind=example id=grp.linear.eg-s4-on-three-points check=attacked,script -->
**Example ($S_4$ on three points: the criterion finds all normal subgroups).** There are three ways to split $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs:

$$x_1 = \lbrace \lbrace 1,2 \rbrace, \lbrace 3,4 \rbrace \rbrace, \qquad x_2 = \lbrace \lbrace 1,3 \rbrace, \lbrace 2,4 \rbrace \rbrace, \qquad x_3 = \lbrace \lbrace 1,4 \rbrace, \lbrace 2,3 \rbrace \rbrace .$$

$S_4$ permutes $X = \lbrace x_1, x_2, x_3 \rbrace$. The transposition $(2\,3)$ exchanges $x_1$ and $x_2$ and fixes $x_3$, and $(1\,2)$ exchanges $x_2$ and $x_3$ and fixes $x_1$; these two transpositions of $X$ generate all six permutations of $X$. So the action is $2$-transitive, hence primitive, and the kernel $K$ has order $24/6 = 4$. Each element of $V_4$ fixes $x_1$, $x_2$ and $x_3$, so $K = V_4$.

The stabiliser of $x_2$ has order $24/3 = 8$. It contains $c = (1\,2\,3\,4)$, which exchanges $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$. Let $A = \langle c \rangle$, cyclic of order $4$. It is abelian, and it has index $2$ in the stabiliser, so it is normal there. Its conjugates are the three cyclic subgroups generated by the $4$-cycles. They generate $S_4$: the subgroup $M$ they generate is normal, it contains $(1\,2\,3\,4)(1\,2\,4\,3) = (1\,3\,2)$ and hence every $3$-cycle, so $A_4 \le M$; and $M$ contains the odd permutation $c$, so $M = S_4$.

The criterion applies and says: every normal subgroup of $S_4$ is contained in $V_4$ or contains $S_4' = A_4$. A normal subgroup inside $V_4$ that contains one of the three products of two disjoint transpositions contains all three, since they are conjugate; so it is $\lbrace e \rbrace$ or $V_4$. A subgroup containing $A_4$, which has index $2$, is $A_4$ or $S_4$. So the normal subgroups of $S_4$ are exactly $\lbrace e \rbrace$, $V_4$, $A_4$ and $S_4$ ([[grp.permutations.normal-subgroups-of-s4]]). The same group that defeated the criterion on four points yields to it on three: the criterion is about an action, not only about a group. $S_4$ is not perfect, and $G/K \cong S_3$ is not simple.

<!-- unit: kind=example id=grp.linear.eg-frobenius-group-of-order-20 check=attacked,script -->
**Example (the Frobenius group of order $20$).** Let $G = F_{20}$ be the group of maps $x \mapsto cx + k$ of $\mathbb{F}_5$, with $c \in \mathbb{F}_5^\ast$ and $k \in \mathbb{F}_5$ ([[grp.zoo.f20]]). It acts faithfully on the five elements of $\mathbb{F}_5$, and $2$-transitively: for $x \ne y$ and $x' \ne y'$ the map with $c = (x' - y')/(x - y)$ and $k = x' - cx$ sends $x$ to $x'$ and $y$ to $y'$. The stabiliser of $0$ is $G_0 = \lbrace x \mapsto cx \rbrace$, cyclic of order $4$. Take $A = G_0$. It is abelian and normal in itself. Its conjugates generate a normal subgroup $M$ containing the maximal subgroup $G_0$; and $G_0$ is not normal, since conjugating $x \mapsto 2x$ by the translation $x \mapsto x + 1$ gives $x \mapsto 2x - 1$. So $M = G$.

The criterion gives: every normal subgroup of $F_{20}$ other than $\lbrace e \rbrace$ contains the derived subgroup. The derived subgroup is the group $T$ of the five translations: the map $G \to \mathbb{F}_5^\ast$, $(x \mapsto cx + k) \mapsto c$, is a homomorphism onto an abelian group with kernel $T$, so $G' \le T$; and $G' \ne \lbrace e \rbrace$ because $G$ is not abelian, while $T$ has prime order. The subgroups containing $T$ correspond to the subgroups of $G/T \cong C_4$, of orders $1$, $2$, $4$. So $F_{20}$ has exactly four normal subgroups, of orders $1$, $5$, $10$ and $20$, in agreement with [[grp.zoo.f20-data-sheet]].

<!-- unit: kind=example id=grp.linear.eg-sl2-f3-on-four-points check=attacked,script -->
**Example ($SL_2(\mathbb{F}_3)$ on the four points of the projective line).** $G = SL_2(\mathbb{F}_3)$ has order $24$ and acts $2$-transitively on $P^1(\mathbb{F}_3) = \lbrace \infty, 0, 1, 2 \rbrace$ with kernel $K = \lbrace I, -I \rbrace$ ([[grp.linear.psl2-two-transitive]]). The stabiliser of $\infty$ is the group of upper triangular matrices of determinant $1$, of order $2 \cdot 3 = 6$, and $A = \lbrace E_{12}(b) : b \in \mathbb{F}_3 \rbrace$ is an abelian normal subgroup of it of order $3$, by the computation of Case 2. The conjugates of $A$ contain $E_{12}(b)$ and $E_{21}(b) = wE_{12}(-b)w^{-1}$, where $w$ is the matrix with rows $(0, -1)$ and $(1, 0)$, and these generate $SL_2(\mathbb{F}_3)$ ([[grp.linear.transvections-generate]]). So hypotheses (i), (ii) and (iii) hold.

Conclusion: every normal subgroup of $SL_2(\mathbb{F}_3)$ lies in $\lbrace I, -I \rbrace$ or contains the derived subgroup, which is the quaternion subgroup $Q$ of order $8$ and index $3$ ([[grp.zoo.sl2-f3-quaternion-subgroup]]). That leaves $\lbrace I \rbrace$, $\lbrace I, -I \rbrace$, $Q$ and $G$, and all four are normal. Here $G \ne G'$, and $G/K = PSL_2(\mathbb{F}_3)$, of order $12$, is not simple: the image of $Q$ is a normal subgroup of order $4$. This is one of the two exceptions in [[grp.linear.psl-simple]], and the criterion shows where the exception comes from: hypotheses (i) to (iii) hold over every field, and only perfectness fails ([[grp.linear.sl-perfect]]).

<!-- unit: kind=example id=grp.linear.eg-flags-are-not-primitive check=attacked,script -->
**Example (which stabilisers are maximal: points against flags).** $GL_n(F)$ acts transitively on the complete flags of $F^n$, and the stabiliser of the standard flag is the group $B$ of invertible upper triangular matrices ([[grp.linear.flag-action]]). For $n \ge 3$, $B$ is not a maximal subgroup ([[grp.linear.false-borel-is-maximal]]): exactly $2^{n-1}$ subgroups contain it ([[grp.linear.parabolic-subgroups]]). By statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]] the action on flags is not primitive, and by statement 3 the blocks containing the standard flag correspond to those $2^{n-1}$ subgroups. In $GL_3(\mathbb{F}_2)$, of order $168$, there are $21$ flags and four subgroups containing $B$, of orders $8$, $24$, $24$ and $168$; the corresponding blocks have $1$, $3$, $3$ and $21$ flags. One block of size $3$ consists of the flags with the same point as the standard flag, the other of those with the same line.

So the criterion cannot be run on the action on flags when $n \ge 3$. The action on points is the one to use: the stabiliser of a point is one of the $n - 1$ maximal subgroups containing $B$ (statement 4 of [[grp.linear.parabolic-subgroups]]), in agreement with the $2$-transitivity of [[grp.linear.sl-two-transitive-on-points]]. For $n = 2$ flags are points, and $B$ is maximal.

<!-- unit: kind=false-statement id=grp.linear.false-iwasawa-without-perfect check=attacked,script -->
**False statement (no need for $G = G'$).** "Let $G$ act faithfully and primitively on $X$, and let a point stabiliser have an abelian normal subgroup $A$ whose conjugates generate $G$. Then $G$ is simple."

*Why it is tempting.* The first three hypotheses are the ones that mention the action, and they do all the work in the proof up to $G = NA$. Perfectness is a property of the abstract group, checked separately, and is easily forgotten.

*Witness.* $S_3$ on $\lbrace 1, 2, 3 \rbrace$ with $A = \langle (1\,2) \rangle$, the stabiliser of $3$. The action is faithful and $2$-transitive. $A$ is abelian and normal in itself, and its conjugates are the three subgroups generated by a transposition, which generate $S_3$. But $A_3$ is a normal subgroup of order $3$, so $S_3$ is not simple.

*The step that fails.* Proof A reaches $G/N \cong A/(A \cap N)$, abelian, hence $N \ge G'$. Here $G' = A_3 \ne G$, and $N = A_3$ does contain $G'$. The step from "$N \ge G'$" to "$N = G$" is the one that needs $G = G'$. Other witnesses in this lesson: $S_4$ on three points, $F_{20}$, $SL_2(\mathbb{F}_3)$.

<!-- unit: kind=false-statement id=grp.linear.false-iwasawa-without-primitive check=attacked,script -->
**False statement (transitive is enough).** "Let $G$ be perfect and act faithfully and transitively on $X$, and let a point stabiliser have an abelian normal subgroup $A$ whose conjugates generate $G$. Then $G$ is simple."

*Why it is tempting.* Transitivity is what makes all point stabilisers conjugate, and the proof seems to be about one stabiliser. Primitivity enters at one place only, in step 1.

*Witness.* $G = SL_2(\mathbb{F}_5)$ acting on the $24$ non-zero vectors of $\mathbb{F}_5^2$. The action is faithful, since a matrix fixing $e_1$ and $e_2$ is $I$. It is transitive: for $v \ne 0$ choose $u$ with $\det(v \mid u) = 1$ (take any $u'$ not a multiple of $v$ and divide it by $\det(v \mid u')$); the matrix with columns $v, u$ lies in $G$ and sends $e_1$ to $v$. The stabiliser of $e_1$ consists of the matrices of determinant $1$ with first column $e_1$: it is $A = \lbrace E_{12}(b) : b \in \mathbb{F}_5 \rbrace$, abelian, and normal in itself. Its conjugates generate $G$, as in the example on $SL_2(\mathbb{F}_3)$. $G$ is perfect, because $\mathbb{F}_5$ has more than three elements ([[grp.linear.sl-perfect]]). But $\lbrace I, -I \rbrace$ is a normal subgroup of order $2$, so $G$ is not simple.

*The step that fails.* Step 1. The normal subgroup $N = \lbrace I, -I \rbrace$ is not contained in $K = \lbrace I \rbrace$ and is not transitive: its orbits are the $12$ pairs $\lbrace v, -v \rbrace$. These pairs are blocks, as statement 1 of [[grp.linear.normal-subgroups-of-primitive-groups]] says they must be. The four non-zero multiples of a vector form a larger block. On the side of subgroups: the stabiliser $A$ of $e_1$, of order $5$, lies strictly inside the stabiliser of the point $\langle e_1 \rangle$, of order $20$, so it is not maximal. Passing from the vectors to the blocks $\langle v \rangle$ gives the action on $P^1(\mathbb{F}_5)$ of Case 2, which is primitive.

<!-- unit: kind=false-statement id=grp.linear.false-iwasawa-without-generation check=attacked,script -->
**False statement (no need for the conjugates of $A$ to generate $G$).** "Let $G$ be perfect and act faithfully and primitively on $X$, and let a point stabiliser have an abelian normal subgroup $A$. Then $G$ is simple."

*Why it is tempting.* It reads like "a perfect group with a faithful primitive action and a stabiliser of a suitable shape is simple"; the condition on conjugates looks like a technicality.

*Witness.* As stated, the hypothesis on $A$ is empty, since $A = \lbrace e \rbrace$ is always allowed. So a witness is any perfect group with a faithful primitive action that is not simple. Let $S = A_5$ and let $G = S \times S$ act on the set $X = S$ by

$$(g, h) \cdot x = g x h^{-1}.$$

This is an action: $(g, h) \cdot ((g', h') \cdot x) = g g' x h'^{-1} h^{-1} = (gg', hh') \cdot x$.

- *Transitive:* $(g, e) \cdot e = g$.
- *Stabiliser of $e$:* $geh^{-1} = e$ exactly when $g = h$, so $G_e = D = \lbrace (g, g) : g \in S \rbrace$, the diagonal subgroup.
- *Faithful:* if $(g, h)$ fixes every $x$, then $x = e$ gives $g = h$, and then $gx = xg$ for all $x$, so $g \in Z(S)$. The centre of $S$ is a normal subgroup other than $S$, and $S$ is simple by [[grp.linear.a5-by-iwasawa]], so $g = e$.
- *Primitive:* by statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]] it is enough that $D$ is maximal. Let $D \le H \le G$ with $H \ne D$, and put $M = \lbrace g \in S : (g, e) \in H \rbrace$, a subgroup of $S$. It is normal in $S$: for $s \in S$, $(s, s)(g, e)(s, s)^{-1} = (sgs^{-1}, e) \in H$. It is not trivial: $H$ has an element $(g, h)$ with $g \ne h$, and $(g, h)(h, h)^{-1} = (gh^{-1}, e) \in H$. As $S$ is simple, $M = S$. Then every $(g, h) = (gh^{-1}, e)(h, h)$ lies in $H$, so $H = G$.
- *Perfect:* $[(a, b), (c, d)] = ([a, c], [b, d])$, so $G'$ contains $S' \times \lbrace e \rbrace$ and $\lbrace e \rbrace \times S'$, and $S' = S$.
- *Not simple:* $S \times \lbrace e \rbrace$ is a normal subgroup of order $60$ in a group of order $3600$.

*The step that fails.* With $A = \lbrace e \rbrace$ and $N = S \times \lbrace e \rbrace$: $N$ is transitive, $G = NG_e$, and $NA = N$ is normal. Step 4 fails: $NA$ contains every conjugate of $A$, but these generate $\lbrace e \rbrace$, not $G$, so nothing forces $NA = G$.

<!-- unit: kind=false-statement id=grp.linear.false-iwasawa-with-any-normal-subgroup check=attacked,script -->
**False statement ($A$ may be any normal subgroup of the stabiliser).** "Let $G$ be perfect and act faithfully and primitively on $X$, and let a point stabiliser have a normal subgroup $A$ whose conjugates generate $G$. Then $G$ is simple."

*Why it is tempting.* Steps 1 to 4 of Proof A never use that $A$ is abelian, and they are the steps that involve the action. One is left with $G = NA$ and may feel that the work is done.

*Witness.* The same action of $G = A_5 \times A_5$ on $A_5$ as in [[grp.linear.false-iwasawa-without-generation]], with $A = D$, the whole stabiliser of $e$. It is normal in itself. Its conjugates generate a normal subgroup $M$ containing the maximal subgroup $D$, and $D$ is not normal in $G$: for $g, s \in A_5$ that do not commute, $(g, e)(s, s)(g, e)^{-1} = (gsg^{-1}, s) \notin D$. So $M = G$. All the hypotheses of the statement hold, and $G$ is not simple.

*The step that fails.* Step 5. With $N = A_5 \times \lbrace e \rbrace$ one has $G = ND$ and $G/N \cong D/(D \cap N) \cong A_5$, which is not abelian, so nothing puts $G'$ inside $N$. The stabiliser $D \cong A_5$ is not solvable either, in agreement with [[grp.linear.iwasawa-with-solvable-subgroup]].

<!-- unit: kind=false-statement id=grp.linear.false-iwasawa-with-any-abelian-subgroup check=attacked,script -->
**False statement ($A$ need not be normal in the stabiliser).** "Let $G$ act primitively on $X$ with kernel $K$, and let a point stabiliser contain an abelian subgroup $A$ whose conjugates generate $G$. Then every normal subgroup of $G$ lies in $K$ or contains $G'$; and if $G$ is perfect, $G/K$ is simple."

*Why it is tempting.* Hypothesis (i) is used in one line of the proof, and "an abelian subgroup whose conjugates generate" already sounds strong: a transposition in $S_n$, a transvection in $SL_n(F)$.

*Witness for the first conclusion.* $S_4$ on $\lbrace 1, 2, 3, 4 \rbrace$ with $A = \langle (1\,2) \rangle$, inside the stabiliser $S_3$ of the point $4$. $A$ is abelian and its conjugates, generated by the six transpositions, generate $S_4$. But $A$ is not normal in $S_3$, and $V_4$ is a normal subgroup that neither lies in $K = \lbrace e \rbrace$ nor contains $S_4' = A_4$.

*Witness for the second conclusion.* $G = A_5 \times A_5$ acting on $A_5$ as before, with $A = \langle (a, a) \rangle$ for $a = (1\,2\,3)$. This is an abelian subgroup of the stabiliser $D$, not normal in $D$ because $\langle a \rangle$ is not normal in $A_5$. Its conjugates generate a normal subgroup $M$ of $G$. The set of first coordinates of elements of $M$ is a normal subgroup of $A_5$ containing $a$, so it is $A_5$; likewise for second coordinates. Now $M \cap (A_5 \times \lbrace e \rbrace)$ is normal in $G$, and it contains $(a, a)\big((g, e)(a, a)(g, e)^{-1}\big)^{-1} = (a\,g a^{-1} g^{-1}, e)$, which is not the identity when $g$ does not commute with $a$. As $A_5$ is simple, $M \supseteq A_5 \times \lbrace e \rbrace$; since the second coordinates of $M$ are all of $A_5$, it follows that $M = G$. So $G$ is perfect, faithful and primitive, the conjugates of the abelian subgroup $A$ generate it, and it is not simple.

*The step that fails.* Step 3. For $s \in G_x$ the proof needs $sAs^{-1} = A$ to get $s(NA)s^{-1} = NA$. In $S_4$ with $N = V_4$: $NA = V_4\langle (1\,2) \rangle$ has order $8$ and is not normal in $S_4$, since a normal subgroup containing $(1\,2)$ contains all transpositions.

<!-- unit: kind=false-statement id=grp.linear.false-solvable-version-without-perfect check=attacked,script -->
**False statement (the first conclusion survives for solvable $A$).** "Let $G$ act primitively on $X$ with kernel $K$, and let a point stabiliser have a solvable normal subgroup $A$ whose conjugates generate $G$. Then every normal subgroup of $G$ lies in $K$ or contains $G'$."

*Why it is tempting.* The theorem with a solvable subgroup has the same second conclusion as the criterion, so one expects the same first conclusion.

*Witness.* $S_4$ on $\lbrace 1, 2, 3, 4 \rbrace$ with $A = S_3$, the whole stabiliser of $4$. It is solvable, with the series $S_3 \ge A_3 \ge \lbrace e \rbrace$, and normal in itself, and its conjugates generate $S_4$, since they contain all transpositions. The normal subgroup $V_4$ is not in $K = \lbrace e \rbrace$ and does not contain $S_4' = A_4$.

*The step that fails.* Step 5. $G/N \cong A/(A \cap N)$ is here $S_4/V_4 \cong S_3$: solvable, as statement 1 of [[grp.linear.iwasawa-with-solvable-subgroup]] says, but not abelian. "Solvable quotient" forces $N = G$ only when $G$ is perfect.

<!-- unit: kind=false-statement id=grp.linear.false-perfect-two-transitive-is-simple check=attacked,script -->
**False statement (perfect and $2$-transitive is enough).** "A perfect group with a faithful $2$-transitive action is simple."

*Why it is tempting.* The examples one meets first, $A_n$ for $n \ge 5$ and $PSL_n(F)$, are all perfect and $2$-transitive, and $2$-transitivity is a strong condition: it already forces every non-trivial normal subgroup to be transitive.

*Witnesses.* Let $F$ be a finite field, $V = F^n$, and let $H \le GL_n(F)$. The maps $v \mapsto hv + t$ with $h \in H$, $t \in V$ form a group $G$ of permutations of $V$, with the translations $T = \lbrace v \mapsto v + t \rbrace$ as a normal subgroup isomorphic to $(V, +)$: conjugating the translation by $t$ by the map $v \mapsto hv + s$ gives the translation by $ht$. The stabiliser of $0$ is $H$.

- $F = \mathbb{F}_4$, $n = 2$, $H = SL_2(\mathbb{F}_4)$: $G$ has order $16 \cdot 60 = 960$ and acts on $16$ points.
- $F = \mathbb{F}_2$, $n = 3$, $H = GL_3(\mathbb{F}_2)$: $G$ has order $8 \cdot 168 = 1344$ and acts on $8$ points.

In both cases $H$ is transitive on the non-zero vectors (the first column of a matrix in $H$ can be any non-zero vector), and $T$ is transitive on $V$, so $G$ is $2$-transitive: move the first point to $0$ by a translation, then the second to where it should go by an element of $H$. $G$ is faithful by construction. $G$ is perfect: $H$ is perfect ([[grp.linear.sl-perfect]]; note $GL_3(\mathbb{F}_2) = SL_3(\mathbb{F}_2)$), so $H \le G'$; and for $h \in H$ and the translation $\tau_t$ by $t$, $[h, \tau_t] = \tau_{ht}\tau_t^{-1} = \tau_{ht - t}$, which is a non-identity translation for suitable $h, t$; its conjugates under $H$ are the translations by all non-zero vectors, so $T \le G'$, and $G = TH$. But $T$ is a normal subgroup of order $16$, respectively $8$, so $G$ is not simple.

*The step that fails.* There is nothing to take for $A$. Since $T$ is a normal subgroup that neither lies in $K = \lbrace e \rbrace$ nor contains $G' = G$, statement 1 of [[grp.linear.iwasawa]] shows that the stabiliser $H$ has *no* abelian normal subgroup whose conjugates generate $G$, and statement 2 of [[grp.linear.iwasawa-with-solvable-subgroup]] shows that it has no solvable one. (The script confirms that $H$ is not solvable in either case.) The criterion needs the subgroup $A$, not only the shape of the action.

## Exercises

In the exercises, "the criterion" is [[grp.linear.iwasawa]], and (i), (ii), (iii) are its three hypotheses on $A$.

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $G = D_5$, the group of the ten symmetries of a regular pentagon, acting on the five vertices.

(a) What is the stabiliser of a vertex?

(b) List the normal subgroups of $D_5$, with their orders.

<details><summary>Solution</summary>

**Answer.** (a) The identity and the reflection in the axis through that vertex; order $2$. (b) Three: $\lbrace e \rbrace$, the group $R$ of the five rotations, and $D_5$.

(a) The five rotations carry a vertex $v$ to the five vertices, so the action is transitive and $|G_v| = 10/5 = 2$. The reflection in the axis through $v$ fixes $v$.

(b) *The action is primitive.* A subgroup $H$ with $G_v \le H \le G$ has order divisible by $2$ and dividing $10$, so its order is $2$ or $10$: $G_v$ is maximal, and statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]] applies. Only the identity fixes all five vertices, so $K = \lbrace e \rbrace$.

*The hypotheses on $A$.* Take $A = G_v$. It has order $2$, so it is abelian, and it is normal in itself. Its conjugates are the stabilisers of the five vertices ([[grp.actions.stabilisers-conjugate]]), which contain the five reflections. The subgroup generated by them has at least $6$ elements and order dividing $10$, so it is $G$.

*Conclusion.* By the criterion every normal subgroup other than $\lbrace e \rbrace$ contains $G'$. Now $G/R$ has order $2$, so it is abelian and $G' \le R$; $G$ is not abelian, so $G' \ne \lbrace e \rbrace$; and $R$ has prime order. So $G' = R$. A subgroup containing $R$ has order $5$ or $10$. So the normal subgroups are $\lbrace e \rbrace$, $R$ and $G$, and each of these is normal.

**Techniques.** [[tech.iwasawa-criterion]]. (Maximality of $G_v$ comes from the orders alone.)

**Where else.** The same computation for $F_{20}$ is [[grp.linear.eg-frobenius-group-of-order-20]]; the normal subgroups of all dihedral groups are found directly in [[grp.zoo.dn-normal-subgroups]]; Exercise 10 treats every primitive group with abelian point stabilisers at once.

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In $A_5$ let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $P = \langle (1\,2\,3\,4\,5) \rangle$.

(a) How many conjugates has $V$ in $A_5$, and how many elements lie in their union?

(b) The same two questions for $P$.

(c) Which subgroup of $A_5$ do the conjugates of $P$ generate?

<details><summary>Solution</summary>

**Answer.** (a) $5$ conjugates, $16$ elements. (b) $6$ conjugates, $25$ elements. (c) $A_5$.

(a) By statement 3 of [[grp.linear.a5-by-iwasawa]] the conjugates are the five groups $V_j$, and their union is $e$ with the $15$ products of two disjoint transpositions.

(b) There are $5!/5 = 24$ cycles of length $5$ in $S_5$, all even. A subgroup of order $5$ is generated by any of its four non-identity elements, which are $5$-cycles, and two different subgroups of order $5$ meet in $\lbrace e \rbrace$. So $A_5$ has $24/4 = 6$ subgroups of order $5$, and their union has $1 + 24 = 25$ elements. All six are conjugates of $P$ in $A_5$: any two $5$-cycles are conjugate in $S_5$, so for a subgroup $P'$ of order $5$ there is $\sigma \in S_5$ with $\sigma P \sigma^{-1} = P'$. If $\sigma$ is odd, replace it by $\sigma\rho$ with $\rho = (2\,3\,5\,4)$: this $\rho$ is odd, and $\rho(1\,2\,3\,4\,5)\rho^{-1} = (1\,3\,5\,2\,4) = (1\,2\,3\,4\,5)^2$, so $\rho P \rho^{-1} = P$.

(c) The subgroup $M$ generated by the conjugates of $P$ is normal in $A_5$ and is not trivial. $A_5$ is simple ([[grp.linear.a5-by-iwasawa]]), so $M = A_5$. Without simplicity: $M$ contains $(1\,2\,3\,4\,5)(1\,5\,4\,2\,3) = (2\,4\,3)$, hence all $3$-cycles, which are conjugate in $A_5$ and generate it.

**Techniques.** [[tech.combine-all-conjugates]] (the subgroup generated by all conjugates is normal); [[tech.catch-one-generator-and-conjugate]] in the second argument for (c).

**Where else.** The six subgroups of order $5$ are the six points on which $A_5$ acts as $PSL_2(\mathbb{F}_5)$ acts on the projective line ([[grp.linear.psl2-f5-is-a5]]); conjugates that generate the group are hypothesis (iii) of [[grp.linear.iwasawa]]; the count of subgroups by counting generators is as in [[grp.permutations.a5-census]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false: if $G$ is a simple group, then every transitive action of $G$ on a set with at least two points is primitive.

<details><summary>Solution</summary>

**False.**

Let $G = A_5$ and $P = \langle c \rangle$ with $c = (1\,2\,3\,4\,5)$. $G$ acts transitively by left multiplication on the $12$ left cosets of $P$, and the stabiliser of the coset $P$ is $P$ itself ([[grp.actions.coset-action]]). The element $t = (2\,5)(3\,4)$ satisfies $tct^{-1} = (1\,5\,4\,3\,2) = c^{-1}$, so $t$ normalises $P$, and $D = P \cup tP$ is a subgroup of order $10$. So $P \le D \le G$ with all three different: the stabiliser is not maximal, and by statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]] the action is not primitive. The block that statement 1 of that theorem attaches to $D$ is $D \cdot P = \lbrace P, tP \rbrace$.

A shorter witness: any simple group whose order is not a prime acts on itself by left multiplication with trivial stabilisers, and the trivial subgroup is not maximal.

What is true is the converse direction of Exercise 9: the primitive actions of a simple group are its actions on the cosets of its maximal subgroups.

**Techniques.** [[tech.act-on-cosets]].

**Where else.** The dictionary between blocks and subgroups above the stabiliser is [[grp.permutations.primitive-iff-stabiliser-maximal]]; coset actions as the general transitive action are [[grp.actions.transitive-is-coset-action]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false: if $G$ acts primitively on $X$ and $N$ is a normal subgroup of $G$ that is transitive on $X$, then the action of $N$ on $X$ is primitive.

<details><summary>Solution</summary>

**False.**

$A_4$ acts $2$-transitively on $\lbrace 1, 2, 3, 4 \rbrace$: given $a \ne b$ and $c \ne d$, take $\sigma \in S_4$ with $\sigma(a) = c$, $\sigma(b) = d$, and if $\sigma$ is odd multiply it on the right by the transposition of the two points other than $a, b$. So the action is primitive (statement 3 of [[grp.linear.normal-subgroups-of-primitive-groups]]). The four-group $V_4$ is normal in $A_4$ and transitive: its elements send $1$ to $1, 2, 3, 4$. But $\lbrace 1, 2 \rbrace$ is a block for $V_4$: the four elements of $V_4$ send it to $\lbrace 1, 2 \rbrace$, $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$, $\lbrace 3, 4 \rbrace$.

**Techniques.** None from the registry. Degree four is the least possible for this failure, since a transitive action of degree two or three is primitive.

**Where else.** The same witness is planned as [[grp.permutations.false-normal-subgroup-of-primitive-is-primitive]]. Statement 2 of [[grp.linear.normal-subgroups-of-primitive-groups]] gives transitivity of $N$ and no more.

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.05 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 5.** Let $N \trianglelefteq G$, let $x \in X$ with $G = NG_x$, and let $A \trianglelefteq G_x$. Here is a proof that $NA \trianglelefteq G$ with one line missing. Supply it, with its reasons.

1. $NA$ is a subgroup of $G$, because $N$ is normal.
2. Let $g \in G$, and write $g = ns$ with $n \in N$ and $s \in G_x$.
3. (missing)
4. $n(NA)n^{-1} = NA$, because $n \in NA$ and $NA$ is a subgroup.
5. So $g(NA)g^{-1} = n\big(s(NA)s^{-1}\big)n^{-1} = n(NA)n^{-1} = NA$.

<details><summary>Solution</summary>

**The missing line.** $s(NA)s^{-1} = NA$.

*Reasons.* Conjugation by $s$ is an automorphism of $G$, so $s(NA)s^{-1} = (sNs^{-1})(sAs^{-1})$. The first factor is $N$ because $N$ is normal in $G$. The second is $A$ because $A$ is normal in $G_x$ and $s \in G_x$.

This is the only line that uses $A \trianglelefteq G_x$. If $A$ is merely a subgroup of $G_x$ the line can fail: see [[grp.linear.false-iwasawa-with-any-abelian-subgroup]].

**Techniques.** None from the registry. The solution conjugates a product of two subgroups factor by factor.

**Where else.** The line is step 3 of [[grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser]]. Checking normality only on a set of elements that generate the group, here $N \cup G_x$, is [[grp.cosets.normality-on-generators]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $G$ be a group, $N \trianglelefteq G$, and $S \le G$ a subgroup with $G = NS$. Let $A \trianglelefteq S$.

(a) Show, by a direct computation with elements, that $gag^{-1} \in NA$ for all $g \in G$ and $a \in A$.

(b) Deduce that if the conjugates of $A$ generate $G$, then $G = NA$ and $G/N \cong A/(A \cap N)$.

(c) No action appears in (a) and (b). Say exactly what the action contributes to the criterion.

<details><summary>Solution</summary>

(a) Write $g = ns$ with $n \in N$, $s \in S$. Then $gag^{-1} = n(sas^{-1})n^{-1} = na'n^{-1}$, where $a' = sas^{-1} \in A$ because $A \trianglelefteq S$. Now

$$na'n^{-1} = n\,(a'n^{-1}a'^{-1})\,a' ,$$

and $a'n^{-1}a'^{-1} \in N$ because $N$ is normal. So $na'n^{-1} \in N \cdot N \cdot A = NA$.

(b) $NA$ is a subgroup, since $N$ is normal ([[grp.cosets.product-is-subgroup]]). By (a) it contains every conjugate of $A$, so it contains the subgroup they generate, which is $G$. The second isomorphism theorem gives $G/N = NA/N \cong A/(A \cap N)$ ([[grp.homs.second-isomorphism]]).

(c) The action supplies the subgroup $S$. If $G$ acts primitively on $X$ and $N$ is a normal subgroup not contained in the kernel, then $N$ is transitive and so $G = NG_x$: the one subgroup $S = G_x$ satisfies $G = NS$ for *every* such $N$ at once. In terms of subgroups only: the criterion holds for any maximal subgroup $S$ of $G$, with $K$ the intersection of the conjugates of $S$, and Proof B of [[grp.linear.normal-subgroups-of-primitive-groups]] is the argument that $N \not\le K$ gives $G = NS$.

This computation proves statement 1 of the criterion without ever showing that $NA$ is normal in $G$; it is a third packaging of the one idea of Proofs A and B.

**Techniques.** [[tech.ask-what-the-proof-used]] for (c); [[tech.multiply-by-a-normal-subgroup]] for the subgroup $NA$.

**Where else.** The same rewriting $na'n^{-1} = n(a'n^{-1}a'^{-1})a'$ shows that $NA$ is closed under products in [[grp.cosets.product-is-subgroup]]; the maximal-subgroup form of primitivity is [[grp.permutations.primitive-iff-stabiliser-maximal]]; a maximal subgroup and a normal subgroup outside it are also the setting of [[grp.nilpotent.frattini-nilpotent]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.07 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 7.** The following "proof" claims more than the criterion does. Exactly one step is wrong. Which, and why?

*Claim.* Let $G$ act primitively on $X$ with kernel $K$, let $A$ satisfy (i), (ii) and (iii) at the point $x$, and let $N \trianglelefteq G$ with $N \not\le K$. Then $G$ is abelian.

1. $N$ is transitive, because the action is primitive and $N \not\le K$.
2. So $G = NG_x$.
3. Let $g \in G$ and write $g = ns$ with $n \in N$, $s \in G_x$. Then $gAg^{-1} = n(sAs^{-1})n^{-1} = nAn^{-1}$, because $A \trianglelefteq G_x$.
4. Since $N$ is a normal subgroup of $G$, $nAn^{-1} = A$.
5. So every conjugate of $A$ equals $A$, and by (iii) $G = A$.
6. $A$ is abelian by (ii), so $G$ is abelian.

<details><summary>Solution</summary>

**Step 4 is wrong.**

Normality of $N$ says that $gNg^{-1} = N$ for every $g \in G$: elements of $G$ normalise $N$. Step 4 uses the reverse, that elements of $N$ normalise $A$, which is a different statement and is not among the hypotheses. What is true is that $nAn^{-1} \subseteq NA$ (Exercise 6), and that is what the real proof uses.

A concrete failure: $G = N = A_5$ on five points with $A = V$ at the point $5$, as in [[grp.linear.a5-by-iwasawa]]. For $n = (1\,2\,5)$ we get $nVn^{-1} = V_{n(5)} = V_1 \ne V$. The claim itself is false there, since $A_5$ is not abelian.

Steps 1, 2 and 3 are steps of Proof A. Steps 5 and 6 follow correctly from step 4.

**Techniques.** None from the registry. The solution compares what a hypothesis says with what a step needs.

**Where else.** The same confusion between "$N$ is normalised by" and "$N$ normalises" is behind [[grp.cosets.normality-is-relative]]; the correct step is step 3 of [[grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $G$ act on $X$, let $x \in X$, and let $N \trianglelefteq G$ act *regularly* on $X$: $N$ is transitive, and only the identity of $N$ fixes a point.

(a) Show that every element of $G$ can be written in exactly one way as $ns$ with $n \in N$ and $s \in G_x$. What structure does this give $G$?

(b) Show that the map $\varphi : N \to X$, $\varphi(n) = n \cdot x$, is a bijection, and that $s \cdot \varphi(n) = \varphi(sns^{-1})$ for $s \in G_x$.

(c) Identify $N$, $G_x$ and the structure of (a) for $S_4$ acting on four points and for $F_{20}$ acting on $\mathbb{F}_5$.

<details><summary>Solution</summary>

(a) $N$ is transitive, so $G = NG_x$ by [[grp.linear.transitive-subgroup-factorisation]]. The intersection $N \cap G_x$ is the stabiliser of $x$ in $N$, which is trivial because $N$ is regular. If $ns = n's'$ then $n'^{-1}n = s's^{-1} \in N \cap G_x = \lbrace e \rbrace$, so $n = n'$ and $s = s'$. A normal subgroup $N$ and a subgroup $G_x$ with $G = NG_x$ and $N \cap G_x = \lbrace e \rbrace$: $G$ is the internal semidirect product of $N$ by $G_x$ ([[grp.products.internal-semidirect-product]]).

(b) $\varphi$ is onto because $N$ is transitive. If $n \cdot x = n' \cdot x$ then $n'^{-1}n$ fixes $x$, so $n = n'$. For $s \in G_x$:

$$s \cdot \varphi(n) = (sn) \cdot x = (sns^{-1}) \cdot (s \cdot x) = (sns^{-1}) \cdot x = \varphi(sns^{-1}),$$

and $sns^{-1} \in N$ because $N$ is normal. So $\varphi$ carries the action of $G_x$ on $N$ by conjugation to the action of $G_x$ on $X$.

(c) *$S_4$.* $N = V_4$: it is normal, its three non-identity elements fix no point, and it sends $1$ to all four points. $G_4 = S_3$. So $S_4$ is the semidirect product of $V_4$ by $S_3$, and $S_3$ permutes the three non-identity elements of $V_4$ as it permutes the points $1, 2, 3$, with $(1\,4)(2\,3)$ in the place of $1$, and so on, by (b).

*$F_{20}$.* $N = T$, the five translations, which is normal and regular on $\mathbb{F}_5$. $G_0$ is the group of the four maps $x \mapsto cx$. So $F_{20}$ is the semidirect product of $C_5$ by $C_4$, and $x \mapsto cx$ acts on $T$ by sending the translation by $k$ to the translation by $ck$.

**Techniques.** [[tech.frattini-argument]] for $G = NG_x$; the recognition of a semidirect product from a normal subgroup and a complement is [[tech.recognise-a-product-from-inside]].

**Where else.** [[grp.actions.regular-is-the-group-itself]] is statement (b) without the stabiliser; [[grp.zoo.s4-quotient-by-v4]] reads the same decomposition of $S_4$ from the quotient; the affine groups of [[grp.linear.affine-group]] are built this way, with the translations as $N$.

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be a simple group and $H$ a maximal subgroup of $G$, of finite index $n$.

(a) Show that $G$ acts faithfully and primitively on a set with $n$ points.

(b) Deduce that $|G|$ divides $n!$.

(c) Deduce that $A_5$ has no maximal subgroup of index $2$, $3$ or $4$.

<details><summary>Solution</summary>

(a) Let $G$ act by left multiplication on the set $G/H$ of left cosets of $H$, which has $n$ points. The action is transitive, the stabiliser of the coset $H$ is $H$, and the kernel is the intersection of the conjugates of $H$, a normal subgroup of $G$ contained in $H$ ([[grp.actions.coset-action]], [[grp.cosets.core]]). Since $H \ne G$ and $G$ is simple, the kernel is trivial: the action is faithful. A maximal subgroup is by definition not $G$, so $n \ge 2$; the action is transitive on at least two points and its point stabiliser $H$ is maximal, so it is primitive by statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]].

(b) A faithful action on $n$ points is an injective homomorphism from $G$ to the group of permutations of those points, which has order $n!$. So $G$ is finite and $|G|$ divides $n!$ by Lagrange's theorem.

(c) $A_5$ is simple ([[grp.linear.a5-by-iwasawa]]) of order $60$, and $60$ does not divide $2! = 2$, $3! = 6$ or $4! = 24$.

Maximality of $H$ was used only for primitivity. For any subgroup $H \ne G$ of finite index $n$ in a simple group, (a) without the word "primitively", and (b), still hold.

**Techniques.** [[tech.act-on-cosets]]; [[tech.list-the-possible-kernels]] (the kernel is a normal subgroup of a simple group).

**Where else.** [[grp.actions.n-factorial]] is statement (b) for arbitrary groups, with the core in place of the trivial group; [[grp.permutations.an-has-no-subgroup-of-index-two]]; the embedding of $PSL_2(\mathbb{F}_9)$ in $A_6$ in [[grp.linear.psl2-f9-is-a6]] starts from a subgroup of index $6$ in the same way.

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.10 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 10.** Let $G$ act faithfully and primitively on $X$, and suppose that the stabiliser $G_x$ of a point is abelian. Prove that one of the following holds.

- $G_x = \lbrace e \rbrace$ and $G$ is cyclic of prime order.
- $G' \ne \lbrace e \rbrace$, and every normal subgroup of $G$ other than $\lbrace e \rbrace$ contains $G'$.

<details><summary>Solution</summary>

By statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]], $G_x$ is a maximal subgroup of $G$.

*Case $G_x = \lbrace e \rbrace$.* Then the trivial subgroup is maximal: $G \ne \lbrace e \rbrace$, and $G$ has no subgroups other than $\lbrace e \rbrace$ and $G$. Take $g \ne e$; then $\langle g \rangle = G$, so $G$ is cyclic. If $g$ had infinite order, $\langle g^2 \rangle$ would be a subgroup different from both $\lbrace e \rbrace$ and $G$. So $G$ is finite, of order $m$ say. If $m = ab$ with $1 < a, b < m$, then $\langle g^a \rangle$ has order $b$, which is again excluded. So $m$ is prime.

*Case $G_x \ne \lbrace e \rbrace$.* Take $A = G_x$. It satisfies (i), being normal in itself, and (ii) by hypothesis. For (iii), let $M$ be the subgroup generated by the conjugates of $G_x$; it is normal and contains the maximal subgroup $G_x$, so $M = G_x$ or $M = G$. If $M = G_x$, then $G_x$ is normal in $G$, so $G_x = gG_xg^{-1} = G_{g \cdot x}$ for all $g$, and by transitivity $G_x$ fixes every point; as the action is faithful, $G_x = \lbrace e \rbrace$, against the assumption. So $M = G$.

The criterion now says that every normal subgroup $N$ either lies in $K = \lbrace e \rbrace$ or contains $G'$. It remains to see that $G' \ne \lbrace e \rbrace$. If $G' = \lbrace e \rbrace$ then $G$ is abelian, and a faithful transitive action of an abelian group is regular ([[grp.actions.abelian-faithful-transitive-is-regular]]), so $G_x = \lbrace e \rbrace$, against the assumption. $\blacksquare$

In the second case $G'$ is the unique minimal normal subgroup of $G$: it is a non-trivial normal subgroup contained in every non-trivial normal subgroup. Instances: $D_5$ with $G' = C_5$ (Exercise 1), $F_{20}$ with $G' = C_5$, $S_3$ with $G' = A_3$, and $A_4$ on four points, where $G_x$ has order $3$ and $G' = V_4$.

**Techniques.** [[tech.iwasawa-criterion]]; [[tech.combine-all-conjugates]] together with [[tech.supplement-a-maximal-subgroup]] for hypothesis (iii).

**Where else.** The argument for (iii) is the one in statement 3 of [[grp.linear.iwasawa-with-solvable-subgroup]]; that the centre of a faithful primitive group is trivial unless the group has prime order is a planned exercise beside [[grp.permutations.normal-subgroup-of-primitive-group]]; unique minimal normal subgroups return in [[grp.solvable.minimal-normal-elementary-abelian]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $G$ be a finite group acting faithfully and primitively on $X$, and let $N \ne \lbrace e \rbrace$ be an abelian normal subgroup of $G$.

(a) Show that $N$ acts regularly on $X$, so that $|X| = |N|$.

(b) Show that no normal subgroup of $G$ lies strictly between $\lbrace e \rbrace$ and $N$.

(c) Show that there is a prime $p$ such that every non-identity element of $N$ has order $p$. Deduce that $|X|$ is a power of $p$.

(d) Deduce that if a finite solvable group acts faithfully and primitively on $X$, then $|X|$ is a power of a prime.

(e) Which of (a), (b), (c) survive if $G$ is allowed to be infinite?

<details><summary>Solution</summary>

(a) The action is faithful, so $K = \lbrace e \rbrace$ and $N \not\le K$. By statement 2 of [[grp.linear.normal-subgroups-of-primitive-groups]], $N$ is transitive. The action of $N$ on $X$ is faithful, being a restriction of a faithful action. A faithful transitive action of an abelian group is regular ([[grp.actions.abelian-faithful-transitive-is-regular]]). So $n \mapsto n \cdot x$ is a bijection from $N$ to $X$, and $|X| = |N|$.

(b) Let $L$ be a normal subgroup of $G$ with $\lbrace e \rbrace \ne L \le N$. Then $L$ is an abelian normal subgroup of $G$, so by (a) applied to $L$, $|L| = |X| = |N|$. Hence $L = N$.

(c) Let $p$ be a prime dividing $|N|$, and put $L = \lbrace n \in N : n^p = e \rbrace$. Because $N$ is abelian, $(ab)^p = a^pb^p$, so $L$ is a subgroup. It is normal in $G$: for $g \in G$ and $n \in L$, $gng^{-1} \in N$ and $(gng^{-1})^p = gn^pg^{-1} = e$. It is not trivial, since $N$ has an element of order $p$ by Cauchy's theorem ([[grp.actions.cauchy]]). By (b), $L = N$. So every non-identity element of $N$ has order $p$. If another prime $q$ divided $|N|$, Cauchy's theorem would give an element of order $q$; so $|N|$ is a power of $p$, and so is $|X| = |N|$.

(d) Let $G$ be finite and solvable. $G \ne \lbrace e \rbrace$, since it is transitive on at least two points. Among the non-trivial normal subgroups of $G$ choose one, $N$, of least order; it is a minimal normal subgroup. By [[grp.solvable.minimal-normal-elementary-abelian]], $N$ is abelian. Now (a) and (c) apply.

(e) (a) survives, with "$|X| = |N|$" read as "$n \mapsto n \cdot x$ is a bijection": its proof does not use finiteness. (b) survives too, but the proof above does not, since it compares orders. Argue instead: $L$ and $N$ are both regular by (a), and $L \le N$; for $n \in N$ choose $l \in L$ with $l \cdot x = n \cdot x$; then $l^{-1}n \in N$ fixes $x$, so $l^{-1}n = e$ and $n \in L$. (c) does not survive. Let $G$ be the group of maps $x \mapsto cx + k$ of $\mathbb{Q}$ with $c \in \mathbb{Q}^\ast$, $k \in \mathbb{Q}$, acting on $\mathbb{Q}$. It is faithful and $2$-transitive, by the formula in [[grp.linear.eg-frobenius-group-of-order-20]], hence primitive. The translations form an abelian normal subgroup $N \cong (\mathbb{Q}, +)$, in which no element other than the identity has finite order. The proof of (c) breaks at Cauchy's theorem: here $L = \lbrace e \rbrace$ for every $p$.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]] (the subgroup $L$ is defined without choices inside $N$, so it is normal in $G$); [[tech.take-a-minimal-normal-subgroup]] in (d).

**Where else.** The affine groups $AGL_n(\mathbb{F}_p)$ are the model: [[grp.linear.affine-two-transitive]]; the same subgroup $L$ appears in [[grp.solvable.minimal-normal-elementary-abelian]]; regular normal subgroups give semidirect products as in Exercise 8.

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $G$ be a finite group acting $2$-transitively on $X$, and let $N$ be a normal subgroup of $G$ that acts regularly on $X$. Prove that $N$ is abelian and that all its non-identity elements have the same prime order. ($N$ is not assumed abelian.)

<details><summary>Solution</summary>

Fix $x \in X$ and let $\varphi : N \to X$, $\varphi(n) = n \cdot x$. As in Exercise 8(b), $\varphi$ is a bijection with $\varphi(e) = x$, and for $s \in G_x$

$$s \cdot \varphi(n) = (sns^{-1}) \cdot (s \cdot x) = \varphi(sns^{-1}).$$

*$G_x$ is transitive on $N \setminus \lbrace e \rbrace$ by conjugation.* Let $m, n \in N \setminus \lbrace e \rbrace$. Then $\varphi(m)$ and $\varphi(n)$ are points other than $x$. By $2$-transitivity, applied to the pairs $(x, \varphi(m))$ and $(x, \varphi(n))$, some $s \in G$ fixes $x$ and sends $\varphi(m)$ to $\varphi(n)$. Then $\varphi(sms^{-1}) = s \cdot \varphi(m) = \varphi(n)$, so $sms^{-1} = n$.

*One prime order.* Conjugate elements have the same order, so all elements of $N \setminus \lbrace e \rbrace$ have one order. $N$ is not trivial, because $|N| = |X| \ge 2$. Let $p$ be a prime dividing $|N|$; by Cauchy's theorem ([[grp.actions.cauchy]]) $N$ has an element of order $p$, so every non-identity element has order $p$. No other prime divides $|N|$, by Cauchy's theorem again, so $N$ is a $p$-group.

*Abelian.* A non-trivial finite $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]). For $s \in G_x$, conjugation by $s$ is an automorphism of $N$, so it maps $Z(N)$ onto $Z(N)$. Take $z \in Z(N)$, $z \ne e$. Every $n \in N \setminus \lbrace e \rbrace$ is $szs^{-1}$ for some $s \in G_x$, hence lies in $Z(N)$. So $Z(N) = N$. $\blacksquare$

So $|X| = |N|$ is a power of a prime, and $N$ is an elementary abelian group. The two affine groups of [[grp.linear.false-perfect-two-transitive-is-simple]] are instances, with $N$ the translations.

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]] (the centre of $N$ is preserved by $G_x$); [[tech.act-on-normal-subgroup-by-automorphisms]] ($G_x$ acting on $N$ by conjugation).

**Where else.** Exercise 11(c) reaches the same conclusion from "abelian" in place of "$2$-transitive"; elementary abelian groups are [[grp.pgroups.elementary-abelian]]; the translation subgroup of [[grp.linear.affine-two-transitive]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.13 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 13.** Let $G$ be the group of the $42$ maps $x \mapsto cx + k$ of $\mathbb{F}_7$, with $c \in \mathbb{F}_7^\ast$ and $k \in \mathbb{F}_7$. How many normal subgroups has $G$, and what are their orders?

<details><summary>Solution</summary>

**Answer.** Five, of orders $1$, $7$, $14$, $21$, $42$.

$G$ acts faithfully on $\mathbb{F}_7$, and $2$-transitively: for $x \ne y$ and $x' \ne y'$, the map with $c = (x' - y')/(x - y)$ and $k = x' - cx$ sends $x$ to $x'$ and $y$ to $y'$. So the action is primitive. The stabiliser of $0$ is $G_0 = \lbrace x \mapsto cx \rbrace \cong \mathbb{F}_7^\ast$, abelian of order $6$. Take $A = G_0$. Its conjugates generate a normal subgroup containing the maximal subgroup $G_0$, and $G_0$ is not normal (the conjugate of $x \mapsto 3x$ by $x \mapsto x + 1$ is $x \mapsto 3x - 2$), so they generate $G$.

By the criterion, every normal subgroup other than $\lbrace e \rbrace$ contains $G'$. Let $T$ be the group of the seven translations. The map $G \to \mathbb{F}_7^\ast$ sending $x \mapsto cx + k$ to $c$ is a surjective homomorphism with kernel $T$, so $G/T \cong \mathbb{F}_7^\ast$ is abelian and $G' \le T$. $G$ is not abelian, so $G' \ne \lbrace e \rbrace$, and $T$ has prime order: $G' = T$.

The subgroups of $G$ containing $T$ correspond to the subgroups of $G/T$, which is cyclic of order $6$ and has one subgroup of each order $1, 2, 3, 6$; all are normal, since $G/T$ is abelian ([[grp.homs.correspondence]]). Their preimages have orders $7, 14, 21, 42$. With $\lbrace e \rbrace$ that makes five normal subgroups.

**Techniques.** [[tech.iwasawa-criterion]]; [[tech.abelianise]] for $G' \le T$.

**Where else.** [[grp.linear.eg-frobenius-group-of-order-20]] is the same computation over $\mathbb{F}_5$; the general statement for the affine group of a line is in [[grp.linear.affine-group-of-the-line]]; Exercise 10 explains why the answer always has this shape when point stabilisers are abelian.

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.14 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 14.** Find a finite group $G$ with a faithful transitive action on a set $X$ such that the stabiliser $G_x$ of a point is abelian, the conjugates of $G_x$ generate $G$, and some normal subgroup $N \ne \lbrace e \rbrace$ of $G$ does not contain $G'$. Say which hypothesis of the criterion your example violates, and how.

<details><summary>Solution</summary>

**One answer.** $G = D_9$, the $18$ symmetries of a regular $9$-gon, acting on the nine vertices, with $N$ the group of the three rotations through multiples of $120^\circ$.

Let $r$ be the rotation through $40^\circ$ and $s$ the reflection in the axis through vertex $1$, so $srs^{-1} = r^{-1}$. The action is faithful and transitive, and $G_1 = \lbrace e, s \rbrace$ is abelian. Its conjugates are the stabilisers of the nine vertices; since $9$ is odd, each of the nine reflections fixes exactly one vertex, so the conjugates contain all nine reflections, and a subgroup with at least $10$ elements and order dividing $18$ is $G$. The derived subgroup: $[r, s] = r \cdot sr^{-1}s^{-1} = r^2$, and $r^2$ generates $\langle r \rangle$ because $9$ is odd; and $G/\langle r \rangle$ has order $2$. So $G' = \langle r \rangle$, of order $9$. The subgroup $N = \langle r^3 \rangle$ has order $3$ and is normal ($sr^3s^{-1} = r^{-3}$), and it does not contain $G'$.

*The hypothesis that fails* is primitivity. The orbits of $N$ are the three triangles $\lbrace 1, 4, 7 \rbrace$, $\lbrace 2, 5, 8 \rbrace$, $\lbrace 3, 6, 9 \rbrace$, which are blocks. Equivalently $G_1$ is not maximal: it lies in the subgroup $\langle r^3, s \rangle$ of order $6$. Hypotheses (i), (ii), (iii) all hold with $A = G_1$.

*Other answers.* $D_n$ on the vertices of an $n$-gon for any odd $n$ that is not prime; $SL_2(\mathbb{F}_3)$ on the $8$ non-zero vectors of $\mathbb{F}_3^2$ with $N = \lbrace I, -I \rbrace$; $SL_2(\mathbb{F}_5)$ on $24$ vectors ([[grp.linear.false-iwasawa-without-primitive]]). An answer is correct if the four stated properties are verified.

**Techniques.** [[tech.drop-a-hypothesis]]; [[tech.search-the-small-groups-first]] (the dihedral groups are the first place to look for a transitive group with stabilisers of order $2$); [[tech.use-orbits-of-a-normal-subgroup-as-blocks]] for naming what fails.

**Where else.** [[grp.zoo.dn-derived-subgroup-and-quotients]] and [[grp.zoo.dn-normal-subgroups]] for the dihedral facts; the orbits of $N$ as blocks are statement 1 of [[grp.linear.normal-subgroups-of-primitive-groups]]; [[grp.permutations.false-transitive-is-primitive]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.15 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 15.** Let $n \ge 7$, and let $A_n$ act on the set $X$ of all $3$-element subsets of $\lbrace 1, \dots, n \rbrace$ by $g \cdot T = g(T)$. Put $S = \lbrace 1, 2, 3 \rbrace$ and let $H$ be the stabiliser of $S$.

(a) Let any group $G$ act transitively on a set, and let $B$ be a block containing a point $x$. Show that $B$ is a union of orbits of $G_x$, and that $gB = B$ whenever $g \cdot x \in B$.

(b) Show that $H$ has exactly four orbits on $X$: for $j = 0, 1, 2, 3$, the set $O_j$ of all $T$ with $|T \cap S| = j$.

(c) Show that the action of $A_n$ on $X$ is primitive.

(d) Show that $A_n$ is simple.

(e) Where does the argument of (c) fail for $n = 6$, and is the action primitive then?

<details><summary>Solution</summary>

(a) If $s \in G_x$ then $x \in sB \cap B$, so $sB = B$. So $B$ is carried to itself by $G_x$, and is therefore a union of orbits of $G_x$. If $g \cdot x \in B$ then $g \cdot x \in gB \cap B$, so $gB = B$.

(b) An element of $H$ maps $S$ to $S$, so it preserves $|T \cap S|$; hence each orbit of $H$ lies in one $O_j$. Conversely let $T, T' \in O_j$. The sets $S \cap T$, $S \setminus T$, $T \setminus S$ and the complement of $S \cup T$ have $j$, $3 - j$, $3 - j$ and $n - 6 + j$ elements, and the same holds with $T'$ in place of $T$. Choose a permutation $\sigma$ of $\lbrace 1, \dots, n \rbrace$ mapping each of the four sets for $T$ onto the corresponding set for $T'$. Then $\sigma(S) = S$ and $\sigma(T) = T'$. If $\sigma$ is odd, replace it by $\sigma\tau$, where $\tau$ is a transposition of two points that both lie in $S \cap T$ or both lie in $S \setminus T$; one of these two sets has at least two elements, since their sizes add up to $3$. Then $\tau$ maps $S$ to $S$ and $T$ to $T$, so $\sigma\tau$ is an even permutation with the same two properties as $\sigma$: it lies in $H$ and maps $T$ to $T'$. Each $O_j$ is non-empty because $n \ge 6$. (For $j = 3$, $O_3 = \lbrace S \rbrace$.)

The same argument with $S$ replaced by any $3$-element subset $S'$ and $\sigma$ chosen with $\sigma(S) = S'$, corrected by a transposition inside $S$ if it is odd, shows that $A_n$ is transitive on $X$.

(c) $A_n$ is transitive on $X$, and $X$ has more than one point. Let $B$ be a block containing $S$, and suppose $B \ne \lbrace S \rbrace$ and $B \ne X$. By (a) and (b),

$$B = \lbrace S \rbrace \cup \bigcup_{j \in J} O_j$$

for a set $J \subseteq \lbrace 0, 1, 2 \rbrace$ that is neither empty nor all of $\lbrace 0, 1, 2 \rbrace$.

*Claim.* If $T \in B$ and $U \in X$ with $|T \cap U| \in J$, then $U \in B$. *Proof.* Choose $g \in A_n$ with $g(S) = T$. By (a), $gB = B$. Since $|g^{-1}(U) \cap S| = |U \cap g(S)| = |U \cap T| \in J$, the set $g^{-1}(U)$ lies in $B$, so $U \in gB = B$.

Now for each of the six possible $J$ here are sets $T$ and $U$ with $|S \cap T| \in J$ and $|T \cap U| \in J$, but $U \ne S$ and $|S \cap U| \notin J$. By the description of $B$, $T \in B$; by the claim, $U \in B$; by the description of $B$ again, $U \notin B$. This contradiction shows that no such $B$ exists.

| $J$ | $T$ | $U$ | sizes of $S \cap T$, $T \cap U$, $S \cap U$ |
|---|---|---|---|
| $\lbrace 2 \rbrace$ | $\lbrace 1,2,4 \rbrace$ | $\lbrace 1,4,5 \rbrace$ | $2$, $2$, $1$ |
| $\lbrace 1 \rbrace$ | $\lbrace 1,4,5 \rbrace$ | $\lbrace 1,2,6 \rbrace$ | $1$, $1$, $2$ |
| $\lbrace 0 \rbrace$ | $\lbrace 4,5,6 \rbrace$ | $\lbrace 1,2,7 \rbrace$ | $0$, $0$, $2$ |
| $\lbrace 1,2 \rbrace$ | $\lbrace 1,4,5 \rbrace$ | $\lbrace 4,5,6 \rbrace$ | $1$, $2$, $0$ |
| $\lbrace 0,2 \rbrace$ | $\lbrace 1,2,4 \rbrace$ | $\lbrace 3,5,6 \rbrace$ | $2$, $0$, $1$ |
| $\lbrace 0,1 \rbrace$ | $\lbrace 4,5,6 \rbrace$ | $\lbrace 1,2,4 \rbrace$ | $0$, $1$, $2$ |

Every block is $gB$ for a block $B$ containing $S$ and some $g$, by transitivity, so the only blocks are the one-point sets and $X$: the action is primitive.

(d) *Kernel.* Let $g \ne e$, say $g(a) = b \ne a$. Choose a $3$-element subset $T$ containing $a$ and not $b$. Then $b \in g(T)$, so $g(T) \ne T$. So $K = \lbrace e \rbrace$.

*The subgroup $A$.* Let $A = \langle (1\,2\,3) \rangle \le H$. It is abelian. For $h \in H$, $h(1\,2\,3)h^{-1} = (h(1)\,h(2)\,h(3))$ is a $3$-cycle on the set $h(S) = S$, so it is $(1\,2\,3)$ or $(1\,3\,2)$; hence $A \trianglelefteq H$. For a $3$-cycle $(a\,b\,c)$, choose $g \in A_n$ with $g(S) = \lbrace a, b, c \rbrace$; then $gAg^{-1}$ is generated by the $3$-cycle $(g(1)\,g(2)\,g(3))$ on $\lbrace a, b, c \rbrace$ and contains both $3$-cycles on that set. So the conjugates of $A$ contain all $3$-cycles, which generate $A_n$ ([[grp.permutations.an-generated-by-3-cycles]]).

*Perfect.* For distinct $a, b, c, d, e$: $(a\,b\,c) = [(a\,b\,d), (a\,c\,e)]$, so $A_n'$ contains the $3$-cycles and $A_n' = A_n$ ([[grp.solvable.an-perfect]]).

By (c) and the criterion, $A_n = A_n/K$ is simple.

(e) For $n = 6$ everything goes through except the row $J = \lbrace 0 \rbrace$ of the table, which uses a seventh point. And indeed no choice works: when $n = 6$ the only set disjoint from $T$ is its complement, so "equal or disjoint" is an equivalence relation on $X$, and $B = \lbrace S, \lbrace 4, 5, 6 \rbrace \rbrace$ is a block: $g$ sends it to $\lbrace g(S), \text{the complement of } g(S) \rbrace$, which is equal to $B$ or disjoint from it. So the action of $A_6$ on the $20$ three-element subsets is not primitive. ($A_6$ is simple all the same: Exercise 16(e) reaches it by another action.)

**Techniques.** [[tech.blocks-are-unions-of-suborbits]] for (a) to (c); [[tech.iwasawa-criterion]] for (d); [[tech.write-generators-as-commutators]] and [[tech.reach-a-known-generating-set]] inside (d).

**Where else.** The same method proves that $GL_4(\mathbb{F}_q)$ is primitive on lines in [[x.grp.linear.projective-space.14]], with dimensions of intersections in place of sizes; the standard proofs of [[grp.permutations.an-simple]] go by induction on $n$ or by shrinking the support of a permutation; the criterion applied to transvections in place of $3$-cycles is [[grp.linear.psl-simple]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.16 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 16.** For $1 \le k \le n - 1$ let $S_n$ act on the set $X_k$ of all $k$-element subsets of $\lbrace 1, \dots, n \rbrace$.

(a) For $n = 4$, $k = 2$, find a block that is neither a point nor everything.

(b) For $k = 2$ and $n \ge 5$, find the orbits of the stabiliser of $\lbrace 1, 2 \rbrace$ on $X_2$ and decide whether the action is primitive.

(c) Guess for which pairs $(n, k)$ the action on $X_k$ is primitive. Test the guess, and prove as much of it as you can.

(d) What does the criterion say about $S_n$, for $n \ge 5$, when applied to the action on $X_2$?

(e) What does the action on $X_2$ give for $A_5$ and for $A_6$?

<details><summary>Solution</summary>

(a) $B = \lbrace \lbrace 1, 2 \rbrace, \lbrace 3, 4 \rbrace \rbrace$. A permutation sends $B$ to a set $\lbrace P, \text{complement of } P \rbrace$, and two such sets are equal or disjoint. The three blocks of this kind are the three points of [[grp.linear.eg-s4-on-three-points]].

(b) Let $P = \lbrace 1, 2 \rbrace$. Its stabiliser $H$ consists of the permutations mapping $P$ to $P$; it can permute $P$ and the complement of $P$ independently. So its orbits are $\lbrace P \rbrace$, the set $O_1$ of the $2(n - 2)$ subsets meeting $P$ in one point, and the set $O_0$ of the $\binom{n-2}{2}$ subsets disjoint from $P$. Let $B$ be a block containing $P$, other than $\lbrace P \rbrace$ and $X_2$. If $s \in H$ then $P \in sB \cap B$, so $sB = B$: $B$ is a union of orbits of $H$, so $B = \lbrace P \rbrace \cup O_1$ or $B = \lbrace P \rbrace \cup O_0$. As in Exercise 15(c): if $T \in B$ and $g(P) = T$ then $gB = B$, so $B$ contains every $U$ whose intersection with $T$ has the same size as the intersections that define $B$.

- $B = \lbrace P \rbrace \cup O_1$: $T = \lbrace 1, 3 \rbrace \in B$, and $U = \lbrace 3, 4 \rbrace$ meets $T$ in one point, so $U \in B$. But $U$ is disjoint from $P$. Contradiction.
- $B = \lbrace P \rbrace \cup O_0$: $T = \lbrace 3, 4 \rbrace \in B$, and $U = \lbrace 1, 5 \rbrace$ is disjoint from $T$, so $U \in B$. But $U$ meets $P$ in one point. Contradiction. This uses a fifth point.

So for $n \ge 5$ the action on $X_2$ is primitive. It is not $2$-transitive, since $H$ has two orbits besides $\lbrace P \rbrace$.

(c) *A guess.* Small cases, by hand or by machine for $n \le 7$: the action is primitive except for $(n, k) = (4, 2)$ and $(6, 3)$. The pattern of (a) explains these: when $n = 2k$, a subset and its complement form a block. So the guess is: *the action on $X_k$ is primitive unless $n = 2k$ and $k \ge 2$.* (For $n = 2$, $k = 1$ there are only two points, and the pair is all of $X_1$.)

*Proof that it is imprimitive for $n = 2k$, $k \ge 2$.* $\lbrace T, \text{complement of } T \rbrace$ is a block, as in (a), and it is not all of $X_k$ because $\binom{2k}{k} > 2$.

*Proof that it is primitive for $n \ne 2k$.* Taking complements is a bijection $X_k \to X_{n-k}$ that commutes with the action, so we may assume $k < n - k$. Let $T \in X_k$ with complement $T^c$, and let $H$ be its stabiliser: all permutations mapping $T$ to $T$. The action is transitive and $H \ne S_n$. By statement 4 of [[grp.linear.primitive-iff-maximal-stabiliser]] it is enough to show that $H$ is maximal. Let $H \le M \le S_n$ with $M \ne H$, and take $g \in M$ with $g(T) \ne T$. The set $g(T^c)$ has $n - k > k$ elements, so it is not contained in $T$. It is not equal to $T^c$, and it has the same size as $T^c$, so it is not contained in $T^c$. So there are $c, d \in T^c$ with $g(c) \in T$ and $g(d) \in T^c$. The transposition $(c\,d)$ lies in $H \le M$, so $g(c\,d)g^{-1} = (g(c)\,g(d))$ lies in $M$: a transposition of a point of $T$ with a point of $T^c$. Conjugating it by elements of $H$ gives every such transposition, and $H$ contains every transposition of two points of $T$ and of two points of $T^c$. So $M$ contains all transpositions, and $M = S_n$.

(d) Let $n \ge 5$. The action on $X_2$ is primitive by (b). It is faithful: if $g(a) = b \ne a$, take $c$ different from $a$ and $b$; then $g$ does not fix $\lbrace a, c \rbrace$. Let $A = \langle (1\,2) \rangle$. It lies in $H$, it is abelian, and it is normal in $H$ because $h(1\,2)h^{-1} = (h(1)\,h(2)) = (1\,2)$ for $h \in H$. Its conjugates are the subgroups generated by the transpositions, which generate $S_n$. So the criterion applies: every normal subgroup of $S_n$ other than $\lbrace e \rbrace$ contains $S_n'$. Now $S_n' = A_n$: $[(a\,b), (a\,c)] = (a\,b\,c)$, so $S_n'$ contains the $3$-cycles and hence $A_n$, and $S_n/A_n$ is abelian ([[grp.solvable.eg-derived-subgroup-of-symmetric-groups]]). A subgroup containing $A_n$ is $A_n$ or $S_n$. Hence:

*for $n \ge 5$ the normal subgroups of $S_n$ are $\lbrace e \rbrace$, $A_n$ and $S_n$.*

This was obtained without knowing that $A_n$ is simple. For $n = 4$ the action on $X_2$ is not primitive, and the conclusion is false as well, because of $V_4$.

(e) The restriction to $A_n$ of the action on $X_2$ is still primitive for $n \ge 5$: the argument of (b) only needs that the stabiliser of $P$ in $A_n$ has the same three orbits, and it does, since a permutation fixing $P$ and carrying $T$ to $T'$ can be made even by multiplying it on the right by $(1\,2)$ if $T$ is disjoint from $P$, or by a transposition of two points outside $P \cup T$ if $T$ meets $P$ in one point (there are $n - 3 \ge 2$ such points); and $A_n$ is transitive on $X_2$ for the same reason.

*$A_5$.* The stabiliser of $\lbrace 1, 2 \rbrace$ has order $60/10 = 6$, and $A = \langle (3\,4\,5) \rangle$ is an abelian normal subgroup of it: an element of the stabiliser permutes $\lbrace 3, 4, 5 \rbrace$. The conjugates of $A$ contain all $3$-cycles. With perfectness, the criterion gives a second proof that $A_5$ is simple.

*$A_6$.* The stabiliser of $\lbrace 1, 2 \rbrace$ has order $360/15 = 24$. It permutes $\lbrace 3, 4, 5, 6 \rbrace$, so it normalises the four-group $V$ consisting of $e$ and the three products of two disjoint transpositions on $\lbrace 3, 4, 5, 6 \rbrace$, which is abelian. Every product of two disjoint transpositions $(a\,b)(c\,d)$ lies in a conjugate of $V$: take $g \in A_6$ mapping $\lbrace 3, 4, 5, 6 \rbrace$ onto $\lbrace a, b, c, d \rbrace$. These products generate $A_6$, by the identity $(a\,b)(d\,e)\cdot(b\,c)(d\,e) = (a\,b\,c)$. $A_6$ is perfect and acts faithfully on $X_2$. So $A_6$ is simple. This fills the gap left by Exercise 15, and with [[grp.linear.a5-by-iwasawa]] the criterion has now proved $A_n$ simple for every $n \ge 5$.

*What else a reader might find.* The orbits of a point stabiliser in (b) say that two $2$-subsets can sit in two ways relative to one another; for $k$-subsets there are $\min(k, n - k)$ ways besides equality, and the action on $X_k$ is $2$-transitive only for $k = 1$ and $k = n - 1$. The normal subgroups of $S_n$ can also be found from the simplicity of $A_n$ ([[grp.permutations.normal-subgroups-of-sn]]); here the order of deduction is reversed. For $S_n$ acting on points, no suitable $A$ exists when $n \ge 4$ (Exercise 17 for $n = 5$).

**Techniques.** [[tech.blocks-are-unions-of-suborbits]] in (b) and (e); [[tech.reach-a-known-generating-set]] in (c), where maximality is shown by producing all transpositions; [[tech.iwasawa-criterion]] in (d) and (e); [[tech.write-generators-as-commutators]] for $S_n' = A_n$.

**Where else.** [[grp.permutations.normal-subgroups-of-sn]]; [[grp.permutations.primitive-iff-stabiliser-maximal]] applied to the subgroups $S_k \times S_{n-k}$ of $S_n$; orbits of a point stabiliser as orbits on pairs, [[grp.actions.orbits-on-pairs]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.17 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 17.** True or false: for $S_5$ acting on $\lbrace 1, 2, 3, 4, 5 \rbrace$, the stabiliser of a point has an abelian normal subgroup whose conjugates in $S_5$ generate $S_5$.

<details><summary>Solution</summary>

**False.**

The stabiliser of $5$ is $S_4$, whose normal subgroups are $\lbrace e \rbrace$, $V_4$, $A_4$ and $S_4$ ([[grp.linear.eg-s4-on-three-points]]). The abelian ones are $\lbrace e \rbrace$ and $V_4$. The conjugates of $\lbrace e \rbrace$ generate $\lbrace e \rbrace$. The conjugates of $V_4$ consist of even permutations, so they generate a subgroup of $A_5$ (in fact $A_5$, by [[grp.linear.a5-by-iwasawa]]), not $S_5$.

So the criterion cannot be applied to this action. Its conclusion is true for it all the same: the normal subgroups of $S_5$ are $\lbrace e \rbrace$, $A_5$, $S_5$, each of which is trivial or contains $S_5' = A_5$ (Exercise 16(d)). The criterion gives a sufficient condition on an action, not a necessary one; for $S_5$ another action, on $2$-element subsets, does satisfy it.

**Techniques.** None from the registry. The solution lists the abelian normal subgroups of the stabiliser and tests hypothesis (iii) on each.

**Where else.** The same failure for $S_4$ on four points is [[grp.linear.eg-s4-on-four-points]], where the conclusion fails too; [[grp.zoo.s5-normal-subgroups-and-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.18 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 18.** Let $G$ act primitively on $X$ with kernel $K$, let $x \in X$ and let $N \trianglelefteq G$. The lines below, in the right order and with two of them removed, prove that $N \le K$ or $N$ is transitive, treating the case $NG_x = G_x$ before the case $NG_x = G$. Give the order, and say which two lines do not belong and why.

- (A) Then for every $g \in G$, $N = gNg^{-1} \le gG_xg^{-1} = G_{g \cdot x}$.
- (B) Since $N$ is transitive, $G = NG_x$.
- (C) Since the action is primitive, $G_x$ is a maximal subgroup; so $NG_x = G_x$ or $NG_x = G$.
- (D) If $NG_x = G$, then $N \cdot x = (NG_x) \cdot x = G \cdot x = X$, so $N$ is transitive.
- (E) Since $N$ is normal in $G$, the set $NG_x$ is a subgroup of $G$, and it contains $G_x$.
- (F) Since $G_x$ is normal in $G$, the set $NG_x$ is a subgroup of $G$.
- (G) If $NG_x = G_x$, then $N \le G_x$.
- (H) Every point of $X$ is $g \cdot x$ for some $g$, so $N$ lies in every stabiliser, that is, $N \le K$.

<details><summary>Solution</summary>

**Order: E, C, G, A, H, D.** Lines B and F do not belong.

- (B) assumes that $N$ is transitive, which is one of the two alternatives to be proved; and its conclusion is not needed, since (C) produces the two cases without it.
- (F) is false in general: a point stabiliser of a primitive group is normal only when it equals the kernel. For instance the stabiliser $A_4$ of a point in $A_5$ is not normal. The subgroup property of $NG_x$ comes from the normality of $N$, as in (E).

The order is forced: (C) needs the subgroup of (E); (G), (A), (H) are the first case, each using the line before; (D) is the second case.

**Techniques.** [[tech.supplement-a-maximal-subgroup]].

**Where else.** This is [[grp.linear.normal-subgroups-of-primitive-groups.proof-stabiliser-is-maximal]]; a normal subgroup set against a maximal subgroup is also the move in [[grp.nilpotent.frattini-nilpotent]]; step 2 of [[grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser]] uses the outcome of line (D).

</details>

<!-- unit: kind=exercise id=x.grp.linear.iwasawa.19 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 19.** Let $G$ be a finite perfect group acting faithfully and primitively on $X$.

(a) Suppose the order of a point stabiliser is a power of a prime. Show that $G$ is simple.

(b) Suppose the order of a point stabiliser is a product of two primes. Show that $G$ is simple.

(c) Show by an example that "perfect" cannot be left out of (a).

<details><summary>Solution</summary>

(a) A finite group of prime-power order is solvable ([[grp.solvable.p-groups-solvable]]); this includes the trivial group. So $G_x$ is solvable, and statement 3 of [[grp.linear.iwasawa-with-solvable-subgroup]] says that $G/K$ is simple. The action is faithful, so $K = \lbrace e \rbrace$ and $G$ is simple.

(b) A group whose order is a product of two primes, equal or different, is solvable ([[grp.solvable.orders-pq-p2q-pqr-solvable]] for different primes; for equal primes it is a $p$-group). Conclude as in (a).

(c) $S_3$ on three points: faithful, primitive, with point stabilisers of order $2$, and not simple. It is not perfect, since $S_3' = A_3$.

Primitivity and solvability of the stabiliser give simplicity of the faithful quotient $G/K$. Faithfulness identifies this quotient with $G$. In both parts the solvable stabiliser itself serves as $A$. For instance, $A_5$ on five points has the stabiliser $A_4$, of order $12$, which is solvable; that proves $A_5$ simple without locating $V_4$ and without checking hypothesis (iii).

**Techniques.** [[tech.iwasawa-criterion]], in its form for solvable stabilisers.

**Where else.** The stabiliser of a point of the projective line in $SL_2(F)$ is the group of upper triangular matrices, which is solvable ([[grp.linear.triangular-group-solvable]]); with statement 3 this gives a short route to [[grp.linear.psl-simple]] for $n = 2$ over a field with more than three elements. The witnesses of [[grp.linear.false-perfect-two-transitive-is-simple]] have stabilisers that are not solvable.

</details>

## Techniques in this lesson

**[[tech.iwasawa-criterion]]: to find the normal subgroups of a group, or to prove it simple, look for a primitive action and an abelian normal subgroup of a point stabiliser whose conjugates generate the group.** Proposed in `proposals.yaml`. Used in the proof of [[grp.linear.a5-by-iwasawa]], in the examples on $S_4$, $F_{20}$ and $SL_2(\mathbb{F}_3)$, and in Exercises 1, 10, 13, 15, 16 and 19. Where else: [[grp.linear.psl-simple]], where $A$ is the group of transvections with a fixed direction; [[grp.linear.exceptional-cases-solvable]] for the two cases in which only perfectness fails.

**[[tech.use-orbits-of-a-normal-subgroup-as-blocks]]: the orbits of a normal subgroup are permuted by the group, so they are blocks.** Used in Proof A of [[grp.linear.normal-subgroups-of-primitive-groups]], in the failing step of [[grp.linear.false-iwasawa-without-primitive]], and in Exercise 14. Where else: [[grp.actions.normal-subgroup-orbits-equal-size]]; [[grp.permutations.normal-subgroup-of-primitive-group]]; [[grp.permutations.a5-simple]].

**[[tech.supplement-a-maximal-subgroup]]: a normal subgroup not inside a maximal subgroup $M$ gives $G = MN$.** Used in Proof B of [[grp.linear.normal-subgroups-of-primitive-groups]], in the proof of statement 3 of [[grp.linear.iwasawa-with-solvable-subgroup]], and in Exercises 10 and 18. Where else: [[grp.nilpotent.frattini-nilpotent]]; [[grp.permutations.primitive-group]].

**[[tech.frattini-argument]]: a transitive subgroup $H$ gives $G = HG_x$, by correcting an element of $G$ with an element of $H$.** Used in the proof of [[grp.linear.transitive-subgroup-factorisation]], in step 2 of both proofs of the criterion, and in Exercise 8. Where else: [[grp.sylow.frattini-argument]]; [[grp.actions.transitive-subgroup-factorisation]].

**[[tech.multiply-by-a-normal-subgroup]] and [[tech.slide-across-the-diamond]]: form $NA$, and read $NA/N$ as $A/(A \cap N)$.** Used in steps 3 to 5 of Proof A of the criterion, in the proof of the solvable version, and in Exercise 6. Where else: [[grp.homs.second-isomorphism]]; [[grp.solvable.closure-properties]].

**[[tech.work-in-a-quotient]]: pass to $G/N$, where the conjugates of $A$ become one subgroup.** Used in Proof B of the criterion. Where else: [[grp.solvable.abelian-quotient-criterion]]; [[grp.homs.correspondence]].

**[[tech.catch-one-generator-and-conjugate]] and [[tech.combine-all-conjugates]]: a normal subgroup containing $A$ contains all conjugates of $A$, and the subgroup generated by all conjugates is normal.** Used in step 4 of Proof A, in checking hypothesis (iii) in every example, and in Exercises 2 and 10. Where else: [[grp.permutations.normal-subgroup-containing-a-3-cycle]]; [[grp.cosets.normal-closure]].

**[[tech.reach-a-known-generating-set]] and [[tech.write-generators-as-commutators]]: show that a set generates by producing known generators from it; show that a group is perfect by writing generators as commutators.** Used in statements 3 and 4 of the proof for $A_5$ and in Exercises 15 and 16. Where else: [[grp.solvable.an-perfect]]; [[grp.linear.sl-perfect]]; [[grp.linear.transvections-generate]].

**[[tech.drop-a-hypothesis]] and [[tech.ask-what-the-proof-used]]: remove one hypothesis and look for a witness; reread the proof for where each hypothesis enters.** Used in the seven false statements, in the solvable version of the criterion, and in Exercises 6 and 14. Where else: [[grp.actions.abelian-faithful-transitive-is-regular]]; [[grp.permutations.a5-simple]].

**[[tech.blocks-are-unions-of-suborbits]]: a block containing $x$ is a union of orbits of $G_x$, and it looks the same from each of its points.** Proposed in `proposals.yaml`. Used in Exercises 15 and 16. Where else: [[x.grp.linear.projective-space.14]]; [[grp.permutations.two-transitive-is-primitive]], which is the case of a single orbit besides $\lbrace x \rbrace$.

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup of $N$ defined without choices is normal in $G$.** Used in Exercises 11 and 12. Where else: [[grp.homs.characteristic-subgroup]]; [[grp.solvable.minimal-normal-elementary-abelian]].

**[[tech.act-on-cosets]]: every transitive action is an action on cosets, with kernel the core.** Used in Exercises 3 and 9. Where else: [[grp.actions.coset-action]]; [[grp.actions.n-factorial]].

**[[tech.search-the-small-groups-first]]: test on $S_3$, $S_4$, the dihedral groups.** Used for the witnesses of [[grp.linear.false-iwasawa-without-perfect]], [[grp.linear.false-iwasawa-with-any-abelian-subgroup]] and [[grp.linear.false-solvable-version-without-perfect]], and in Exercise 14. Where else: [[grp.zoo.counterexamples]].

**[[tech.abelianise]], [[tech.list-the-possible-kernels]], [[tech.recognise-a-product-from-inside]], [[tech.take-a-minimal-normal-subgroup]], [[tech.act-on-normal-subgroup-by-automorphisms]]: five moves from other clusters, each used once.** A homomorphism onto an abelian group bounds $G'$ (Exercise 13, and the examples on $F_{20}$ and $D_5$); the kernel of an action of a simple group is trivial (Exercise 9); a normal subgroup with a complement is a semidirect product (Exercise 8); a least non-trivial normal subgroup of a finite solvable group is abelian (Exercise 11(d)); a stabiliser acts on a regular normal subgroup by conjugation as it acts on the points (Exercise 12). Where else: [[grp.solvable.abelianisation]]; [[grp.actions.n-factorial]]; [[grp.products.internal-semidirect-product]]; [[grp.solvable.minimal-normal-elementary-abelian]]; [[grp.actions.regular-is-the-group-itself]].

## Connections

- **What the results use.** The criterion rests on three facts about actions: a primitive action has maximal point stabilisers ([[grp.permutations.primitive-iff-stabiliser-maximal]], proved here as [[grp.linear.primitive-iff-maximal-stabiliser]]); a normal subgroup of a primitive group fixes every point or is transitive ([[grp.permutations.normal-subgroup-of-primitive-group]]); and a transitive subgroup together with a point stabiliser fills the group ([[grp.actions.transitive-subgroup-factorisation]]). After that it is the second isomorphism theorem ([[grp.homs.second-isomorphism]]) and the fact that $G/N$ is abelian exactly when $N \ge G'$ ([[grp.solvable.abelian-quotient-criterion]]).
- **What uses them.** [[grp.linear.psl-simple]] applies the criterion to $SL_n(F)$ on the points of projective space. The four hypotheses are supplied by earlier lessons of this cluster: the action is $2$-transitive with kernel the scalar matrices ([[grp.linear.sl-two-transitive-on-points]]), the stabiliser of a point has the abelian normal subgroup of transvections with that direction ([[grp.linear.point-stabiliser-structure]]), the transvections generate ([[grp.linear.transvections-generate]]), and $SL_n(F)$ is perfect outside two small cases ([[grp.linear.sl-perfect]]). This lesson does not carry out that application; Case 2 of the opening pair and the example on $SL_2(\mathbb{F}_3)$ show its shape.
- **What they are equivalent to or duplicate.** [[grp.linear.normal-subgroups-of-primitive-groups]] is the same statement as [[grp.permutations.normal-subgroup-of-primitive-group]] together with [[grp.permutations.two-transitive-is-primitive]], and [[grp.linear.transitive-subgroup-factorisation]] is half of [[grp.actions.transitive-subgroup-factorisation]]. [[grp.linear.a5-by-iwasawa]] is a third proof of [[grp.permutations.a5-simple]]. Exercises 15 and 16 give [[grp.permutations.an-simple]] and [[grp.permutations.normal-subgroups-of-sn]] by the criterion.
- **Same idea elsewhere.** The factorisation $G = NG_x$ is the Frattini argument ([[grp.sylow.frattini-argument]]) with points in place of Sylow subgroups.
- **Easily confused with.** "Perfect and $2$-transitive implies simple" is false ([[grp.linear.false-perfect-two-transitive-is-simple]]). The criterion is a statement about an action together with a subgroup $A$: one group can satisfy it in one action and not in another ([[grp.linear.eg-s4-on-four-points]] against [[grp.linear.eg-s4-on-three-points]]). It is sufficient, not necessary (Exercise 17).
- **Looked for and not found.** A proof of the criterion by an idea different from "$NA$ is normal": Proofs A and B and Exercise 6 are three packagings of one idea.

## Check record

Written on 9 December 2026. Mathematically verified on 10 December 2026. Four objections were resolved concerning the least degree in Exercise 4, minimal normal subgroups, the direction of the parity correction, and the role of faithfulness. SageMath independently checks normal closures, normal subgroups and the affine examples in `../../audit/cas/sage/iwasawa.py`.

**What the script asserts.** `checks/iwasawa.py` (plain Python, no libraries) builds each group as a set of permutations and asserts the concrete claims of the units marked `check=script`:

- the pair: orders, kernels, stabilisers, the subgroup $A$, the number of its conjugates, the size of their union and what they generate, the derived subgroups and the orders of all normal subgroups, for $A_5$ on $5$ points and $SL_2(\mathbb{F}_5)$ on $6$;
- [[grp.linear.a5-by-iwasawa]]: the commutator $[(1\,2\,3), (1\,2\,4)]$, the identity $(a\,b)(d\,e)\cdot(b\,c)(d\,e) = (a\,b\,c)$ for all choices of five points, the class of $15$ elements, and each hypothesis of the criterion;
- the five examples and the seven false statements: every order, every normal closure and derived subgroup named, primitivity or its failure, the block named, and the list of orders of normal subgroups; the groups of order $960$, $1344$ and $3600$ are built in full;
- Exercises 1 to 4, 7, 8, 10, 13 to 17 and 19 (and instances of the statements of Exercises 11 and 12): the answers, the witnesses, the table of Exercise 15(c), the orbit sizes $1, 4, 12, 18$ for $A_7$ on $35$ subsets, primitivity of $S_n$ on $k$-subsets for all $n \le 7$, and the hypotheses and conclusion of the criterion for $S_5$, $S_6$, $A_5$, $A_6$ on $2$-subsets and $A_7$ on $3$-subsets.

For the four general theorems the script also tests the statement on a batch of seventeen small transitive groups, and tests the conclusion of the criterion in each instance where it checks the hypotheses. It does so on the normal closure of one element from each conjugacy class; this is enough, because every normal subgroup $N \not\le K$ contains such a closure that is not in $K$, and a subgroup containing one that contains $G'$ contains $G'$. The general theorems were verified by reading their proofs.

**Departures from the plan.**

- Added the theorem [[grp.linear.primitive-iff-maximal-stabiliser]] with a proof. It duplicates the planned [[grp.permutations.primitive-iff-stabiliser-maximal]], whose lesson is not written; Proof B of the plan needs it.
- "Primitive" here includes "at least two points". With one point the statement "$G/K$ is simple" would be false.
- The plan's gist of the theorem on normal subgroups speaks of a normal subgroup whose action on $X$ is trivial; the statement says "$N \le K$", which is the same thing.
- [[grp.linear.transitive-subgroup-factorisation]] is already written as [[grp.actions.transitive-subgroup-factorisation]]. The plan's id is kept, with one direction of the statement and one proof.
- Added a second proof of the criterion, in the quotient, and said that it is the same idea as the planned one.
- The solvable version has two statements the plan does not: what remains true without $G = G'$ (statement 1), and the case $A = G_x$ (statement 3).
- Added a proof that a $2$-transitive action is primitive by way of the stabiliser, different from the one in lesson 07.
- Added two false statements: [[grp.linear.false-iwasawa-with-any-abelian-subgroup]] and [[grp.linear.false-solvable-version-without-perfect]]. Added the examples on $S_4$ acting on three points, on $SL_2(\mathbb{F}_3)$ and on flags.
- The plan's non-example "$SL_2(\mathbb{F}_5)$ on non-zero vectors" is given once, as the false statement [[grp.linear.false-iwasawa-without-primitive]], not also as an example.
- The plan's pair has $SL_2(\mathbb{F}_5)$ on the projective line. The pair shows its data, computed by the script, and does not prove that $PSL_2(\mathbb{F}_5)$ is simple: the cluster's route gives that to lesson 10.
- Exercise themes of the plan not taken as stated: "the affine group of $\mathbb{F}_3$" is replaced by the affine group of $\mathbb{F}_7$ (Exercise 13), and $S_4$ is treated in an example, on three points, because on four points the hypotheses fail. "$A_n$ on $3$-element subsets for $n = 5$" is replaced by $A_5$ and $A_6$ on $2$-element subsets (Exercise 16(e)); $n \ge 7$ is Exercise 15.
- Four of the plan's five technique ids are not in the registry (`tech.normal-subgroup-times-stabiliser`, `tech.orbits-of-a-normal-subgroup-are-blocks`, `tech.generate-by-conjugates`, `tech.identify-by-a-faithful-action`). Registry ids are used in their place; `tech.iwasawa-criterion` (named in the plan's entry for `psl-simple`) and `tech.blocks-are-unions-of-suborbits` are proposed.
