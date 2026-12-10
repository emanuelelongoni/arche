---
id: lesson.grp.cosets.centre-and-centralisers
title: The centre and centralisers
cluster: grp.cosets
state: draft
assumes:
  - id: grp.foundations.subgroup
    reason: "The proofs that a centraliser and the centre are subgroups check the conditions of the subgroup test."
  - id: grp.foundations.intersection-of-subgroups
    reason: "C_G(S) is the intersection of the centralisers of the elements of S, and Z(G) the intersection of all centralisers; that these are subgroups uses that an intersection of subgroups is a subgroup."
  - id: grp.foundations.generated-subgroup
    reason: "Proof A that C_G(S) = C_G(<S>), and Proof A of the test on generators, use that <S> is the smallest subgroup containing S; Proof B of the test on generators uses that <S> is the set of finite products of elements of S and their inverses; the proof on maximal abelian subgroups uses that the subgroup C_G(B) contains B = <T> once it contains T."
  - id: grp.foundations.order-of-element
    reason: "Orders of elements are used in the pair (r^2 is not e), Exercise 1(a) (<a> has order 3 and a^4 = a), Exercises 2 and 10 (elements of order 2 and 3), Exercises 8(d) and 9(b) (x^n = e for x of order n), Exercise 9(c) (x^m = e forces m = 0 when x has infinite order), Exercise 11 (no element of order 4) and Exercise 21 (an element of order 6), among other places."
  - id: grp.foundations.laws-of-exponents
    reason: "Exercises 8 and 9 write x as a power of x^k, using x^{ak + bn} = (x^k)^a (x^n)^b."
  - id: grp.foundations.general-linear-group
    reason: "The example of a diagonal matrix and Exercises 4 and 5 compute in GL_n(F) and GL_2(F)."
  - id: grp.cosets.conjugate
    reason: "The theorem on class sizes counts the conjugacy class Cl_G(x); the examples and Exercises 1, 2, 16, 17, 18 and 22 use conjugacy classes and the fact that they partition G."
  - id: grp.cosets.conjugation-preserves-structure
    reason: "Proof B that a centraliser is a subgroup uses part 6 (conjugating by g and then by h is conjugating by hg); the proof on centralisers of conjugates uses parts 1 (c_{g^{-1}} is the inverse of c_g) and 5 (conjugation preserves commuting); Exercises 2 and 10 use part 4 (conjugation preserves orders)."
  - id: grp.cosets.eg-classes-of-small-groups
    reason: "Exercise 1(a) takes from it that the class of (1 2 3) in A_4 has 4 elements; Exercises 17 and 22 take the numbers of classes of S_3, A_4, D_4 and Q_8."
  - id: grp.cosets.class-of-central-element
    reason: "The definition of the centre describes Z(G) as the union of the one-element conjugacy classes; Exercises 18 and 22 count central elements as one-element classes."
  - id: grp.cosets.conjugate-subgroup
    reason: "The proposition on centralisers of conjugates concludes that conjugate centralisers are isomorphic and have the same index."
  - id: grp.cosets.conjugation-respects-meets-and-joins
    reason: "The proof on centralisers of conjugates, for a subset S, uses that the conjugate of an intersection of subgroups is the intersection of the conjugates."
  - id: grp.cosets.normal-subgroup
    reason: "The proposition on the centre shows that Z(G) and each of its subgroups is normal, using the condition g N g^{-1} = N for every g; Exercises 10 and 15 use normal subgroups."
  - id: grp.cosets.abelian-all-normal
    reason: "Part 2 of that proposition (a subgroup of central elements is normal) is the normality half of the proposition on the centre, proved again here in two lines."
  - id: grp.cosets.coset-equality
    reason: "Proof A of the theorem on class sizes rewrites gC = hC as h^{-1} g in C."
  - id: grp.cosets.index
    reason: "The theorem on class sizes is stated with the index [G : C_G(x)], the number of left cosets, finite or not."
  - id: grp.cosets.lagrange
    reason: "For finite G the theorem on class sizes turns the index into |G| / |C_G(x)|; the example of the centres of small groups and Exercises 1, 10, 18, 21 and 22 use Lagrange's theorem for orders of subgroups."
  - id: grp.cosets.index-multiplicative
    reason: "The solution of Exercise 14 (the index of the centre is never a prime) writes [G : Z(G)] = [G : C_G(x)][C_G(x) : Z(G)]."
  - id: grp.cosets.quotient-group
    reason: "The false statement on the centre of a quotient compares Z(G/N) with the image of Z(G)."
  - id: grp.actions.action
    reason: "Proof B of the theorem on class sizes, an extra proof, lets G act on itself by conjugation; the default route does not need it."
  - id: grp.actions.orbit-stabiliser
    reason: "Proof B of the theorem on class sizes, an extra proof, is the orbit–stabiliser theorem for the action by conjugation."
  - id: grp.permutations.cycle-decomposition
    reason: "Cycle notation is used in the pair, the examples, the false statements and many exercises; the false statement on abelian centralisers and Exercise 1(b) use that disjoint cycles commute, and Exercise 21 that a product of disjoint cycles has order the lcm of their lengths. No proof of a general statement uses it."
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: "Exercises 1, 17 and 21 and the false statement on abelian centralisers count conjugacy classes in S_4 and S_5 by cycle type; Exercise 2, the example of the centres of small groups (sigma (1 2) sigma^{-1} = (sigma(1) sigma(2))) and the false statement on normal centralisers ((1 3)(1 2)(1 3)^{-1} = (2 3)) conjugate a permutation by applying the conjugating permutation to its entries."
  - id: grp.permutations.alternating-group
    reason: "A_3 and A_4 appear in the examples, the false statements and Exercises 1, 2, 7, 9, 10 and 20; the false statements on abelian normal subgroups and on the centre of a quotient use that A_3 is normal in S_3, of index 2; A_5 appears in the Where else of Exercise 21."
  - id: grp.zoo.dn
    reason: "D_n = {r^k, r^k s : 0 <= k < n} with r^n = s^2 = e and s r s^{-1} = r^{-1}, used in the pair, the examples on D_4 and D_n, and Exercises 8 and 16."
  - id: grp.zoo.q8
    reason: "Q_8 and its multiplication are used in the examples and in Exercises 10, 11, 20 and 22."
  - id: grp.zoo.smallest-nonabelian-group
    reason: "The claims that S_3 is a smallest witness to several false statements, the second witness to the false statement on the centre of a quotient (D_4 modulo its centre has order 4), and the minimality in Exercise 20, use that every group of order at most 5 is abelian."
  - id: grp.products.direct-product
    reason: "Exercise 11 computes the centre of a direct product; Exercises 9 and 10 use the groups Z × S_3 and C_3 × S_3."
techniques: [tech.check-on-generators, tech.fibres-are-cosets, tech.turn-coset-equality-into-membership, tech.act-by-conjugation-on-elements, tech.transport-structure-along-an-isomorphism, tech.measure-the-failure-with-a-subgroup, tech.count-two-ways, tech.orbit-sizes-divide-the-order, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.bezout-on-exponents, tech.conjugate-by-relabelling, tech.compare-sizes-to-force-equality]
connections:
  - from: grp.cosets.class-size-is-index
    rel: specialises
    to: grp.actions.orbit-stabiliser
    reason: "For G acting on itself by g · x = g x g^{-1}, the orbit of x is Cl_G(x) and its stabiliser is C_G(x); the theorem on class sizes is the orbit–stabiliser theorem for this action, and Proof B says so."
  - from: grp.cosets.centraliser
    rel: specialises
    to: grp.actions.stabiliser
    reason: "C_G(x) is the stabiliser of x under conjugation, and C_G(S) the intersection of the stabilisers of the points of S; Proof B that C_G(x) is a subgroup is the stabiliser proof in this case."
  - from: grp.cosets.centraliser-of-conjugate
    rel: specialises
    to: grp.actions.stabilisers-conjugate
    reason: "The formula C_G(g x g^{-1}) = g C_G(x) g^{-1} is the formula G_{g·x} = g G_x g^{-1} for the action by conjugation."
  - from: grp.actions.class-equation
    rel: uses
    to: grp.cosets.class-size-is-index
    reason: "The class equation adds the sizes of the conjugacy classes, each written as [G : C_G(x)], with the classes of the central elements gathered into |Z(G)|."
  - from: grp.pgroups.centre-nontrivial
    rel: uses
    to: grp.cosets.class-size-is-index
    reason: "Each class of a group of order p^n has size a power of p because it is the index of a centraliser; Exercise 18 gives the argument."
  - from: grp.cosets.quotient-by-centre-cyclic
    rel: uses
    to: grp.cosets.centraliser-sandwich
    reason: "One proof that G/Z(G) cyclic forces G abelian notes that C_G(g) contains Z(G) and g, which together generate G."
  - from: grp.cosets.centre-from-generators
    rel: same-idea-as
    to: grp.cosets.normality-on-generators
    reason: "Both test a property on a generating set after showing that the elements with the property form a subgroup: commuting with z here, normalising H there."
checks:
  scripts: [checks/centre_and_centralisers.py]
  attack: {date: 2026-12-05, objections: 23, open: 0, note: "two rounds: round 1 read the whole lesson (11 objections: 3 gap, 3 unclear, 5 nit); round 2 the changed units, the Techniques section and the assumes (12 objections: 1 gap, 2 unclear, 9 nit); all 23 fixed; no error of mathematics found; nothing disputed"}
---

# The centre and centralisers

Throughout, $G$ is a group with identity $e$. Elements $x, y \in G$ *commute* if $xy = yx$. An element is *central* in $G$ if it commutes with every element of $G$; by [[grp.cosets.class-of-central-element]] this happens exactly when its conjugacy class has one element. Conjugates are written out in full, $g x g^{-1}$, and $\operatorname{Cl}_G(x)$ is the conjugacy class of $x$ ([[grp.cosets.conjugate]]).

This lesson measures how far a group is from being abelian, element by element (the centraliser of $x$: everything that commutes with $x$) and all at once (the centre: everything that commutes with everything).

## Two cases first

<!-- unit: kind=pair id=grp.cosets.pair-d4-commuting-with-r-and-with-s check=attacked,script -->
**What commutes with a rotation, and what commutes with a reflection.**

Label the corners of a square $1, 2, 3, 4$ anticlockwise. Its symmetry group $D_4$ has eight elements. As permutations of the corners, with $r = (1\,2\,3\,4)$ the quarter turn and $s = (2\,4)$ the reflection in the diagonal through corners $1$ and $3$, they are

$$e,\quad r,\quad r^2 = (1\,3)(2\,4),\quad r^3 = (1\,4\,3\,2),\quad s,\quad rs = (1\,2)(3\,4),\quad r^2 s = (1\,3),\quad r^3 s = (1\,4)(2\,3).$$

Permutations are composed right to left throughout this lesson: $\sigma\tau$ means first $\tau$, then $\sigma$. For instance $rs$ sends $2$ to $s(2) = 4$ and then to $r(4) = 1$.

The rule $s r s^{-1} = r^{-1}$ gives $s r^k = r^{-k} s$ for every integer $k$ ([[grp.zoo.dn]]).

*Case 1: the quarter turn $r$.* The four rotations are powers of $r$, so they commute with $r$. A reflection $r^k s$ does not: $(r^k s) r = r^k r^{-1} s = r^{k-1} s$, while $r (r^k s) = r^{k+1} s$, and these differ because $r^2 \ne e$. So exactly four elements commute with $r$:

$$e,\ r,\ r^2,\ r^3 .$$

The conjugates of $r$: a rotation $g$ gives $g r g^{-1} = r$, and a reflection gives $(r^k s) r (r^k s)^{-1} = r^k (s r s^{-1}) r^{-k} = r^k r^{-1} r^{-k} = r^{-1} = r^3$. So $r$ has exactly $2$ conjugates, $r$ and $r^3$.

*Case 2: the reflection $s$.* The element $r^2$ commutes with $s$, because $s r^2 = r^{-2} s = r^2 s$. So do $e$ and $s$, and so does $r^2 s$, because $s (r^2 s) = r^{-2} s s = r^2$ and $(r^2 s) s = r^2 s^2 = r^2$. The other four do not: $rs = s r^{-1} = s r^3 \ne sr$ because $r \ne r^3$, so $r$ fails, and so does $r^3$ by the same computation; and $s(rs) = r^{-1} s s = r^3$ while $(rs)s = r$, so $rs$ fails, and $r^3 s$ likewise. So exactly four elements commute with $s$:

$$e,\ r^2,\ s,\ r^2 s .$$

The conjugates of $s$: $r^j s r^{-j} = r^j r^{j} s = r^{2j} s$, and $(r^k s) s (r^k s)^{-1} = r^k s r^{-k} = r^{2k} s$. These are $s$ and $r^2 s$: exactly $2$ conjugates.

**Prompt.** In each case, is the set of elements commuting with the chosen element closed under products and inverses? Multiply its size by the number of conjugates. Which elements lie in both sets, and what can you say about them?

<details>
<summary>What the two cases share</summary>

Both sets are subgroups: the first is the cyclic subgroup $\langle r \rangle$, and the second is a four-group in which every element other than $e$ has order $2$. In both cases the size of the subgroup times the number of conjugates is $4 \times 2 = 8 = |D_4|$.

The reason is the same as for orbits and stabilisers. Sort the eight elements $g$ by the conjugate $g r g^{-1}$ they produce: the four that give $r$ are the elements commuting with $r$, and the four that give $r^3$ are the reflections, which form the other left coset $s \langle r \rangle$. One conjugate for each coset of the subgroup of elements commuting with $r$.

The two sets meet in $e$ and $r^2$. These commute with $r$ and with $s$, and every element of $D_4$ is a product of copies of $r$ and $s$, so $e$ and $r^2$ commute with every element of $D_4$. A third case fits the same pattern: all $8$ elements commute with $r^2$, and $r^2$ has $1$ conjugate, and $8 \times 1 = 8$.

</details>

## Statements

<!-- unit: kind=definition id=grp.cosets.centraliser check=attacked -->
**Definition and proposition (centralisers).** For $x \in G$, the *centraliser* of $x$ in $G$ is the set of elements commuting with $x$:

$$C_G(x) = \lbrace g \in G : gx = xg \rbrace .$$

For a subset $S$ of $G$, the *centraliser* of $S$ is the set of elements commuting with every element of $S$:

$$C_G(S) = \lbrace g \in G : gs = sg \text{ for all } s \in S \rbrace = \bigcap_{s \in S} C_G(s) ,$$

with $C_G(\varnothing) = G$, since the condition is then empty. An element of $C_G(S)$ is said to *centralise* $S$. Then:

1. $C_G(x)$ and $C_G(S)$ are subgroups of $G$, and $x \in C_G(x)$.
2. $C_G(S) = C_G(\langle S \rangle)$: an element commuting with each element of $S$ commutes with every element of the subgroup that $S$ generates. In particular, if $H = \langle S \rangle$ then $C_G(H) = \bigcap_{s \in S} C_G(s)$: to centralise a subgroup it is enough to centralise a generating set.
3. If $S \subseteq T$ then $C_G(T) \subseteq C_G(S)$.
4. For a subgroup $H$ of $G$ and $x \in H$, the centraliser of $x$ in $H$ is $C_H(x) = C_G(x) \cap H$.

Equivalently, $g \in C_G(x)$ exactly when $g x g^{-1} = x$ (multiply $gx = xg$ on the right by $g^{-1}$, or $g x g^{-1} = x$ on the right by $g$).

<!-- unit: kind=definition id=grp.cosets.centre check=attacked -->
**Definition and proposition (the centre).** The *centre* of $G$ is the set of central elements:

$$Z(G) = \lbrace z \in G : zg = gz \text{ for all } g \in G \rbrace = C_G(G) = \bigcap_{x \in G} C_G(x) .$$

It is the union of the conjugacy classes of $G$ that have one element ([[grp.cosets.class-of-central-element]]). The group $G$ is *centreless*, or has *trivial centre*, if $Z(G) = \lbrace e \rbrace$. Then:

1. $Z(G)$ is a subgroup of $G$, and it is abelian.
2. $Z(G)$ is normal in $G$, and so is every subgroup of $Z(G)$.
3. $Z(G) = G$ if and only if $G$ is abelian.

<!-- unit: kind=theorem id=grp.cosets.centre-from-generators check=attacked -->
**Proposition (testing the centre on generators).** Let $S$ be a subset of $G$.

1. $Z(G) \subseteq C_G(S)$, whatever $S$ is.
2. If $S$ generates $G$, then $Z(G) = C_G(S)$: an element is central as soon as it commutes with each element of $S$.

So the centre of a group given by generators is found by testing each element against the generators only. Part 1 gives an upper bound from any set of elements; equality in part 2 needs $\langle S \rangle = G$ ([[grp.cosets.false-commuting-with-a-non-generating-set]]).

<!-- unit: kind=theorem id=grp.cosets.class-size-is-index check=attacked -->
**Theorem (the size of a class is the index of a centraliser).** Let $x \in G$ and write $C = C_G(x)$. The rule $gC \mapsto g x g^{-1}$ is a well-defined bijection from the set of left cosets of $C$ in $G$ to the conjugacy class $\operatorname{Cl}_G(x)$. Consequently:

1. $|\operatorname{Cl}_G(x)| = [G : C_G(x)]$, for every group $G$, as cardinals. In particular the class of $x$ is finite exactly when $C_G(x)$ has finite index; $G$ itself may be infinite.
2. If $G$ is finite, then $|\operatorname{Cl}_G(x)| = |G| / |C_G(x)|$, which divides $|G|$.

<!-- unit: kind=theorem id=grp.cosets.centraliser-of-conjugate check=attacked -->
**Proposition (centralisers of conjugates).** For $g, x \in G$,

$$C_G(g x g^{-1}) = g\, C_G(x)\, g^{-1},$$

and for a subset $S$ of $G$, $C_G(g S g^{-1}) = g\, C_G(S)\, g^{-1}$. So conjugate elements have conjugate centralisers, which are isomorphic and have the same index ([[grp.cosets.conjugate-subgroup]]).

<!-- unit: kind=theorem id=grp.cosets.centraliser-sandwich check=attacked -->
**Proposition (the centraliser lies between the centre and the group).** Let $x \in G$.

1. $Z(G) \subseteq C_G(x)$ and $x \in C_G(x)$; so the subgroup generated by $Z(G)$ and $x$ lies in $C_G(x)$.
2. $C_G(x) = G$ if and only if $x \in Z(G)$.
3. If $x \notin Z(G)$, then $Z(G) \subsetneq C_G(x) \subsetneq G$.
4. If $G$ is not abelian, then $Z(G) \subsetneq C_G(x)$ for every $x \in G$, central or not.

No finiteness is assumed.

<!-- unit: kind=theorem id=grp.cosets.maximal-abelian-self-centralising check=attacked -->
**Proposition (maximal abelian subgroups are their own centralisers).** Let $A$ be a subgroup of $G$.

1. $A$ is abelian if and only if $A \subseteq C_G(A)$.
2. $A$ is a *maximal abelian subgroup* (an abelian subgroup that no abelian subgroup of $G$ contains properly) if and only if $C_G(A) = A$.
3. Every maximal abelian subgroup contains $Z(G)$.

## Proofs

<!-- unit: kind=proof id=grp.cosets.centraliser.proof-subgroup-test of=grp.cosets.centraliser check=attacked -->
**Proof A of the proposition on centralisers: the subgroup test.**

*Idea.* If $a$ and $b$ commute with $x$, so do $ab$ and $a^{-1}$. And "$g$ commutes with $s$" is symmetric in $g$ and $s$, so an element $g$ centralises $S$ exactly when $S$ lies in the subgroup $C_G(g)$, which then contains $\langle S \rangle$.

*Part 1.* Fix $x$. The identity commutes with $x$. If $a, b \in C_G(x)$ then $(ab)x = a(bx) = a(xb) = (ax)b = (xa)b = x(ab)$, using associativity and the hypotheses on $b$ and then on $a$; so $ab \in C_G(x)$. If $a \in C_G(x)$, multiply both sides of $ax = xa$ on the left and on the right by $a^{-1}$: $a^{-1}(ax)a^{-1} = a^{-1}(xa)a^{-1}$, that is $x a^{-1} = a^{-1} x$; so $a^{-1} \in C_G(x)$. By the subgroup test ([[grp.foundations.subgroup]]), $C_G(x)$ is a subgroup, and $x \in C_G(x)$ because $xx = xx$. For a non-empty $S$, $C_G(S)$ is the intersection of the subgroups $C_G(s)$, $s \in S$, so it is a subgroup ([[grp.foundations.intersection-of-subgroups]]); for $S$ empty it is $G$.

*Part 2.* Since $S \subseteq \langle S \rangle$, every element commuting with all of $\langle S \rangle$ commutes with all of $S$, so $C_G(\langle S \rangle) \subseteq C_G(S)$. Conversely let $g \in C_G(S)$. For each $s \in S$, $gs = sg$, which says $s \in C_G(g)$. So $S \subseteq C_G(g)$. By part 1, $C_G(g)$ is a subgroup, and $\langle S \rangle$ is the smallest subgroup containing $S$ ([[grp.foundations.generated-subgroup]]), so $\langle S \rangle \subseteq C_G(g)$. That says $g$ commutes with every element of $\langle S \rangle$: $g \in C_G(\langle S \rangle)$. Taking $H = \langle S \rangle$ gives the formula for $C_G(H)$: it equals $C_G(S)$, which is $\bigcap_{s \in S} C_G(s)$ by definition.

*Part 3.* An element commuting with every element of $T$ commutes with every element of the smaller set $S$.

*Part 4.* An element $h$ of $H$ lies in $C_H(x)$ exactly when $hx = xh$, that is when $h \in C_G(x)$. $\blacksquare$

*Uses.* [[grp.foundations.subgroup]], [[grp.foundations.intersection-of-subgroups]], [[grp.foundations.generated-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.centraliser.proof-fixed-points-of-conjugation of=grp.cosets.centraliser check=attacked -->
**Proof B that $C_G(x)$ is a subgroup: the elements whose conjugation fixes $x$.**

*Idea.* Write $c_g(y) = g y g^{-1}$. Then $C_G(x)$ is the set of $g$ with $c_g(x) = x$, and $g \mapsto c_g$ turns products into composites, so the set of $g$ whose map fixes $x$ is closed under products and inverses.

By the remark after the definition, $g \in C_G(x)$ exactly when $c_g(x) = x$. The map $c_e$ is the identity map, so $e \in C_G(x)$. If $c_g(x) = x$ and $c_h(x) = x$, then $c_{gh}(x) = c_g(c_h(x)) = c_g(x) = x$, by part 6 of [[grp.cosets.conjugation-preserves-structure]] ($c_g \circ c_h = c_{gh}$). If $c_g(x) = x$, apply $c_{g^{-1}}$ to both sides: $x = c_{g^{-1} g}(x) = c_{g^{-1}}(c_g(x)) = c_{g^{-1}}(x)$. So $C_G(x)$ is a subgroup. $\blacksquare$

*Uses.* [[grp.cosets.conjugation-preserves-structure]], [[grp.foundations.subgroup]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof A works with the equation $gx = xg$ and needs only associativity. Proof B never multiplies $g$ past $x$: it uses only that $g \mapsto c_g$ respects products. That is what makes it generalise. For any action of $G$ on a set, the elements fixing a point form a subgroup by the same three lines ([[grp.actions.stabiliser]]), and $C_G(x)$ is the stabiliser of $x$ when $G$ acts on itself by conjugation. They are two ideas: the first is about commuting, the second about fixed points of a homomorphism into the permutations of $G$.

<!-- unit: kind=proof id=grp.cosets.centre.proof-subgroup-test-then-conjugate of=grp.cosets.centre check=attacked -->
**Proof of the proposition on the centre.**

*Idea.* Commuting with everything is preserved by products and inverses; and conjugating a central element does nothing.

*Part 1.* $Z(G) = C_G(G)$ is a subgroup by the proposition on centralisers ([[grp.cosets.centraliser]]). Directly, by the subgroup test: $e$ commutes with every $g$. If $y, z \in Z(G)$ and $g \in G$ then $(yz)g = y(gz) = (yg)z = g(yz)$, using $zg = gz$ and then $yg = gy$. If $z \in Z(G)$ and $g \in G$, multiply $zg = gz$ on the left and on the right by $z^{-1}$ to get $g z^{-1} = z^{-1} g$. So $yz$ and $z^{-1}$ are central. Any two elements of $Z(G)$ commute, since each commutes with everything, so $Z(G)$ is abelian.

*Part 2.* Let $H$ be a subgroup of $Z(G)$ and $g \in G$. For $h \in H$, $g h g^{-1} = h g g^{-1} = h$, because $h$ is central. So $g H g^{-1} = H$ for every $g \in G$, which is the definition of a normal subgroup ([[grp.cosets.normal-subgroup]]). Taking $H = Z(G)$ shows that the centre is normal. This is part 2 of [[grp.cosets.abelian-all-normal]].

*Part 3.* $Z(G) = G$ says that every element commutes with every element, which is the definition of an abelian group.

The description as a union of classes: $z \in Z(G)$ exactly when $g z g^{-1} = z$ for all $g$, that is when $\operatorname{Cl}_G(z) = \lbrace z \rbrace$. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]], [[grp.foundations.subgroup]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.centre-from-generators.proof-centraliser-of-generated-subgroup of=grp.cosets.centre-from-generators check=attacked -->
**Proof A of the test on generators: centralise a set, centralise what it generates.**

*Idea.* Part 2 of the proposition on centralisers says that $C_G(S)$ only depends on $\langle S \rangle$.

*Part 1.* A central element commutes with every element of $G$, in particular with every element of $S$.

*Part 2.* By part 2 of [[grp.cosets.centraliser]], $C_G(S) = C_G(\langle S \rangle) = C_G(G) = Z(G)$. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.cosets.centre-from-generators.proof-induction-on-word-length of=grp.cosets.centre-from-generators check=attacked -->
**Proof B of part 2: induction on the length of a word.**

*Idea.* Every element of $G$ is a product of elements of $S$ and their inverses; push $z$ through such a product one letter at a time.

Let $z$ commute with every element of $S$. It also commutes with $s^{-1}$ for $s \in S$: multiply $zs = sz$ on the left and on the right by $s^{-1}$. Since $S$ generates $G$, every $g \in G$ can be written $g = t_1 t_2 \cdots t_m$ with $m \ge 0$ and each $t_i$ in $S$ or the inverse of an element of $S$ ([[grp.foundations.generated-subgroup]]); the empty product, $m = 0$, is $e$. We show $zg = gz$ by induction on $m$. For $m = 0$, $ze = z = ez$. For $m \ge 1$, write $g = g' t_m$ with $g' = t_1 \cdots t_{m-1}$; by the induction hypothesis $zg' = g'z$, so

$$z g = (z g') t_m = g' (z t_m) = g' (t_m z) = g z .$$

So $z \in Z(G)$. Together with part 1, $C_G(S) = Z(G)$. $\blacksquare$

*Uses.* [[grp.foundations.generated-subgroup]].
*Packaging.* Induction on the length $m$ of a word in $S$.

**Comparing the two proofs.** They are one idea, that the elements commuting with a fixed $z$ are closed under products and inverses, written against the two descriptions of $\langle S \rangle$: the smallest subgroup containing $S$ (Proof A) and the set of words in $S$ (Proof B). Proof A is shorter because the closure was proved once, in the proposition on centralisers. Proof B shows what is happening inside a single product. The same pattern proves [[grp.cosets.normality-on-generators]], with "normalises $H$" in place of "commutes with $z$".

<!-- unit: kind=proof id=grp.cosets.class-size-is-index.proof-coset-bijection of=grp.cosets.class-size-is-index check=attacked -->
**Proof A of the theorem on class sizes: cosets of the centraliser.**

*Idea.* Two elements conjugate $x$ to the same element exactly when they lie in the same left coset of $C_G(x)$: $g x g^{-1} = h x h^{-1}$ if and only if $h^{-1} g$ commutes with $x$.

Let $C = C_G(x)$, a subgroup by [[grp.cosets.centraliser]], and let $g, h \in G$. Conjugating both sides of $g x g^{-1} = h x h^{-1}$ by $h^{-1}$ gives $(h^{-1} g) x (h^{-1} g)^{-1} = x$, using $h^{-1} (g x g^{-1}) h = (h^{-1} g) x (g^{-1} h)$ and $(h^{-1} g)^{-1} = g^{-1} h$; conjugating back by $h$ reverses the step. By the remark after the definition of the centraliser, $(h^{-1} g) x (h^{-1} g)^{-1} = x$ holds exactly when $h^{-1} g \in C$, and $h^{-1} g \in C$ holds exactly when $gC = hC$ ([[grp.cosets.coset-equality]]). So

$$g x g^{-1} = h x h^{-1} \iff gC = hC . \qquad (\ast)$$

Define $\varphi(gC) = g x g^{-1}$ on the set of left cosets of $C$.

*$\varphi$ is well defined.* If $gC = hC$ then $g x g^{-1} = h x h^{-1}$ by $(\ast)$ read from right to left, so the value does not depend on the element chosen to name the coset.

*$\varphi$ is injective.* If $g x g^{-1} = h x h^{-1}$ then $gC = hC$ by $(\ast)$ read from left to right.

*$\varphi$ is surjective.* Every element of $\operatorname{Cl}_G(x)$ is $g x g^{-1}$ for some $g$, which is $\varphi(gC)$.

So $\varphi$ is a bijection, and the number of left cosets is by definition $[G : C]$ ([[grp.cosets.index]]); this is statement 1. If $G$ is finite, Lagrange's theorem ([[grp.cosets.lagrange]]) gives $[G : C] = |G| / |C|$, a divisor of $|G|$; this is statement 2. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]], [[grp.cosets.coset-equality]], [[grp.cosets.index]], and for statement 2 [[grp.cosets.lagrange]].
*Packaging.* Direct: an explicit bijection.

This is the argument of [[x.grp.cosets.conjugation.15]], stated here for every group and with the bijection named.

<!-- unit: kind=proof id=grp.cosets.class-size-is-index.proof-orbit-stabiliser of=grp.cosets.class-size-is-index check=attacked -->
**Proof B of the theorem on class sizes: an orbit and its stabiliser.**

*Idea.* Let $G$ act on itself by conjugation; the class of $x$ is an orbit and $C_G(x)$ is the stabiliser of $x$.

The rule $g \cdot y = g y g^{-1}$ is an action of $G$ on the set $G$ ([[grp.actions.action]]): $e \cdot y = y$, and $(gh) \cdot y = g h y h^{-1} g^{-1} = g \cdot (h \cdot y)$, using $(gh)^{-1} = h^{-1} g^{-1}$. The orbit of $x$ is $\lbrace g x g^{-1} : g \in G \rbrace = \operatorname{Cl}_G(x)$. The stabiliser of $x$ is $\lbrace g : g x g^{-1} = x \rbrace = C_G(x)$. The orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) gives a bijection $g C_G(x) \mapsto g \cdot x = g x g^{-1}$ from the left cosets of $C_G(x)$ to $\operatorname{Cl}_G(x)$, with both statements as consequences. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct: a special case of a general theorem.

**Comparing the two proofs.** Proof B is Proof A with the work moved into the orbit–stabiliser theorem, whose own proof is the same chain of equivalences with "$g \cdot x = h \cdot x$" in place of "$g x g^{-1} = h x h^{-1}$". So they are one idea. Proof A stays inside this cluster and needs no actions. Proof B shows where the theorem sits: every action of $G$ has the same structure, and the class equation, the count of orbits and the non-triviality of the centre of a $p$-group come from this one action ([[grp.actions.class-equation]], [[grp.pgroups.centre-nontrivial]]).

<!-- unit: kind=proof id=grp.cosets.centraliser-of-conjugate.proof-conjugate-the-condition of=grp.cosets.centraliser-of-conjugate check=attacked -->
**Proof of the proposition on centralisers of conjugates.**

*Idea.* $y$ commutes with $x$ if and only if $g y g^{-1}$ commutes with $g x g^{-1}$: conjugation by $g$ respects products, so it respects commuting.

Write $c_g(y) = g y g^{-1}$. By part 5 of [[grp.cosets.conjugation-preserves-structure]], if $y$ commutes with $x$ then $c_g(y)$ commutes with $c_g(x)$; applying the same to $c_{g^{-1}}$, which is the inverse map of $c_g$ (part 1), gives the converse. So, for $w \in G$,

$$w \in C_G(g x g^{-1}) \iff c_{g^{-1}}(w) \in C_G(x) \iff w \in g\, C_G(x)\, g^{-1} ,$$

where the second step is $w = c_g(c_{g^{-1}}(w))$. For a subset $S$: $C_G(g S g^{-1})$ is the intersection of the $C_G(g s g^{-1}) = g C_G(s) g^{-1}$ over $s \in S$, and the conjugate of an intersection is the intersection of the conjugates ([[grp.cosets.conjugation-respects-meets-and-joins]]). For $S$ empty both sides are $G$. $\blacksquare$

*Uses.* [[grp.cosets.conjugation-preserves-structure]], [[grp.cosets.conjugation-respects-meets-and-joins]].
*Packaging.* Direct; a chain of equivalences.

Part (a) of [[x.grp.cosets.conjugation.14]] is the case of one element.

<!-- unit: kind=proof id=grp.cosets.centraliser-sandwich.proof-x-commutes-with-itself of=grp.cosets.centraliser-sandwich check=attacked -->
**Proof of the proposition on the centraliser between the centre and the group.**

*Idea.* $x$ commutes with itself, and a central element commutes with $x$; when $x$ is not central, $x$ is a witness that $C_G(x)$ is bigger than $Z(G)$, and an element not commuting with $x$ is a witness that $C_G(x)$ is smaller than $G$.

*Part 1.* A central element commutes with $x$, so $Z(G) \subseteq C_G(x)$; and $x \in C_G(x)$. Since $C_G(x)$ is a subgroup ([[grp.cosets.centraliser]]), it contains the subgroup generated by $Z(G)$ and $x$.

*Part 2.* $C_G(x) = G$ says that every element commutes with $x$, which is $x \in Z(G)$.

*Part 3.* Let $x \notin Z(G)$. Then $x \in C_G(x)$ and $x \notin Z(G)$, so $Z(G) \ne C_G(x)$, and $Z(G) \subseteq C_G(x)$ by part 1. And $C_G(x) \ne G$ by part 2.

*Part 4.* Let $G$ be non-abelian, so $Z(G) \ne G$. If $x \notin Z(G)$, part 3 applies. If $x \in Z(G)$, then $C_G(x) = G \ne Z(G)$ by part 2, and $Z(G) \subseteq G$. In both cases $Z(G) \subsetneq C_G(x)$. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]], [[grp.cosets.centre]].
*Packaging.* Direct; part 4 by cases.

<!-- unit: kind=proof id=grp.cosets.maximal-abelian-self-centralising.proof-adjoin-a-commuting-element of=grp.cosets.maximal-abelian-self-centralising check=attacked -->
**Proof of the proposition on maximal abelian subgroups.**

*Idea.* If $y$ centralises an abelian subgroup $A$ and lies outside it, then $A$ together with $y$ generates a larger abelian subgroup.

*Part 1.* $A \subseteq C_G(A)$ says that every element of $A$ commutes with every element of $A$, which is what $A$ abelian means.

*Part 2.* Suppose $C_G(A) = A$. Then $A \subseteq C_G(A)$, so $A$ is abelian by part 1. Let $B$ be an abelian subgroup with $A \subseteq B$. Each $b \in B$ commutes with every element of $B$, in particular with every element of $A$, so $B \subseteq C_G(A) = A$. Hence $B = A$, and $A$ is maximal abelian.

Conversely, a maximal abelian subgroup is abelian by definition, so it is enough to show that an abelian $A$ with $C_G(A) \ne A$ is not maximal abelian. Let $A$ be abelian with $C_G(A) \ne A$. By part 1, $A \subseteq C_G(A)$, so there is $y \in C_G(A)$ with $y \notin A$. Let $T = A \cup \lbrace y \rbrace$ and $B = \langle T \rangle$. Any two elements of $T$ commute: two elements of $A$ because $A$ is abelian, $y$ with an element of $A$ because $y \in C_G(A)$, and $y$ with itself. So $T \subseteq C_G(T)$. By part 2 of [[grp.cosets.centraliser]], $C_G(T) = C_G(B)$, so $T \subseteq C_G(B)$, and since $C_G(B)$ is a subgroup it contains $\langle T \rangle = B$. So $B \subseteq C_G(B)$, and $B$ is abelian by part 1. It contains $A$ and also $y \notin A$. So $A$ is not maximal abelian.

*Part 3.* If $A$ is maximal abelian then $Z(G) \subseteq C_G(A)$, since central elements commute with everything, and $C_G(A) = A$ by part 2. $\blacksquare$

*Uses.* [[grp.cosets.centraliser]], [[grp.foundations.generated-subgroup]].
*Packaging.* Part 2: the backward direction directly, with part 1 giving that $A$ is abelian; the forward direction by contrapositive (an element of $C_G(A)$ outside an abelian $A$ yields a larger abelian subgroup).

In a finite group every abelian subgroup lies in a maximal one, since a chain of strictly larger abelian subgroups cannot go on for ever; for example $\lbrace e \rbrace$ lies in one, and every element $x$ lies in one, as $\langle x \rangle$ is abelian. In an infinite group the same is true by Zorn's lemma, which this lesson does not use.

## Examples and false neighbours

<!-- unit: kind=example id=grp.cosets.eg-centres-of-small-groups check=attacked,script -->
**Example (the centres of $S_3$, $D_4$ and $Q_8$, found from generators).** In each case the group is generated by two elements $a$ and $b$, so by [[grp.cosets.centre-from-generators]] its centre is $C_G(a) \cap C_G(b)$.

- $S_3 = \langle (1\,2), (1\,2\,3) \rangle$. A permutation $\sigma$ commutes with $(1\,2)$ exactly when $\sigma (1\,2) \sigma^{-1} = (\sigma(1)\ \sigma(2))$ equals $(1\,2)$, that is when $\sigma$ maps the set with elements $1, 2$ to itself; so $C_{S_3}((1\,2)) = \lbrace e, (1\,2) \rbrace$. The centraliser of $(1\,2\,3)$ contains its powers, the subgroup $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and does not contain $(1\,2)$, since $(1\,2)(1\,2\,3) = (2\,3)$ and $(1\,2\,3)(1\,2) = (1\,3)$. A subgroup of $S_3$ containing $A_3$ has order $3$ or $6$ by Lagrange's theorem, so $C_{S_3}((1\,2\,3)) = A_3$. The two centralisers meet in $\lbrace e \rbrace$: $S_3$ is centreless.
- $D_4 = \langle r, s \rangle$. The pair computed $C_{D_4}(r) = \lbrace e, r, r^2, r^3 \rbrace$ and $C_{D_4}(s) = \lbrace e, r^2, s, r^2 s \rbrace$. So $Z(D_4) = \lbrace e, r^2 \rbrace$.
- $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$ ([[grp.zoo.q8]]), is generated by $i$ and $j$, since $ij = k$ and $i^2 = -1$. The element $i$ commutes with $\pm 1$ and $\pm i$, and not with $\pm j$ or $\pm k$, because $ij = -ji \ne ji$ and $ik = -ki \ne ki$; so $C_{Q_8}(i) = \lbrace \pm 1, \pm i \rbrace$, and in the same way $C_{Q_8}(j) = \lbrace \pm 1, \pm j \rbrace$. So $Z(Q_8) = \lbrace 1, -1 \rbrace$.

In an abelian group the centre is the whole group. Other centreless groups are $A_4$ and $S_4$ (Exercise 1), $S_n$ for $n \ge 3$ (Exercise 19) and $D_n$ for odd $n$ (next example).

<!-- unit: kind=example id=grp.cosets.eg-centre-of-dn check=attacked -->
**Example (the centre of $D_n$).** Let $n \ge 3$ and $D_n = \langle r, s \rangle$ with $r$ of order $n$, $s^2 = e$ and $s r^k = r^{-k} s$ ([[grp.zoo.dn]]). Every element is $r^k$ or $r^k s$ with $0 \le k < n$. By [[grp.cosets.centre-from-generators]], $Z(D_n) = C(r) \cap C(s)$.

- *Reflections are never central.* $(r^k s) r = r^{k-1} s$ and $r (r^k s) = r^{k+1} s$; these are equal only if $r^2 = e$, which fails for $n \ge 3$.
- *A rotation $r^k$ always commutes with $r$, and commutes with $s$ exactly when $n$ divides $2k$*, because $s r^k = r^{-k} s$ equals $r^k s$ exactly when $r^{2k} = e$.

For $0 \le k < n$, $n$ divides $2k$ only for $k = 0$, and also for $k = n/2$ when $n$ is even. So

$$Z(D_n) = \lbrace e \rbrace \ \text{for } n \text{ odd}, \qquad Z(D_n) = \lbrace e, r^{n/2} \rbrace \ \text{for } n \text{ even},$$

where $r^{n/2}$ is the half turn. This is [[grp.zoo.dn-centre]]. The script checks it for $3 \le n \le 12$; those are instances of a statement about every $n$, so the unit is not marked `script`.

<!-- unit: kind=example id=grp.cosets.eg-centralisers-in-s3-d4-q8 check=attacked,script -->
**Example (every centraliser in $S_3$, $D_4$ and $Q_8$, with the class sizes).** For each element $x$: the centraliser $C_G(x)$, the class $\operatorname{Cl}_G(x)$, and the check $|\operatorname{Cl}_G(x)| \cdot |C_G(x)| = |G|$ of [[grp.cosets.class-size-is-index]].

- $S_3$. $C(e) = S_3$, class of size $1$. For a transposition, say $(1\,2)$: $C = \lbrace e, (1\,2) \rbrace$, and the class is the three transpositions: $3 \cdot 2 = 6$. For a 3-cycle: $C = A_3$, and the class is the two 3-cycles: $2 \cdot 3 = 6$.
- $D_4$. $C(e) = C(r^2) = D_4$, classes $\lbrace e \rbrace$ and $\lbrace r^2 \rbrace$. $C(r) = C(r^3) = \lbrace e, r, r^2, r^3 \rbrace$, class $\lbrace r, r^3 \rbrace$. $C(s) = C(r^2 s) = \lbrace e, r^2, s, r^2 s \rbrace$, class $\lbrace s, r^2 s \rbrace$. $C(rs) = C(r^3 s) = \lbrace e, r^2, rs, r^3 s \rbrace$, class $\lbrace rs, r^3 s \rbrace$. Each non-central element: $2 \cdot 4 = 8$.
- $Q_8$. $C(1) = C(-1) = Q_8$. For $u \in \lbrace i, j, k \rbrace$: $C(u) = C(-u) = \lbrace \pm 1, \pm u \rbrace$, class $\lbrace u, -u \rbrace$: $2 \cdot 4 = 8$.

Each non-central element of $D_4$ or $Q_8$ has a centraliser of order $4$, strictly between the centre (order $2$) and the group (order $8$), as [[grp.cosets.centraliser-sandwich]] requires. In $S_3$ the centraliser of each element other than $e$ is the cyclic subgroup it generates.

<!-- unit: kind=example id=grp.cosets.eg-centraliser-of-diagonal-matrix check=attacked -->
**Example (the centraliser of a diagonal matrix).** Let $F$ be a field and $D$ the diagonal $n \times n$ matrix with diagonal entries $d_1, \dots, d_n$, all non-zero and pairwise distinct. For a matrix $A$ with entries $a_{ij}$, the $(i, j)$ entry of $AD$ is $a_{ij} d_j$ (column $j$ of $A$ is multiplied by $d_j$) and that of $DA$ is $d_i a_{ij}$ (row $i$ is multiplied by $d_i$). So $AD = DA$ exactly when $a_{ij}(d_j - d_i) = 0$ for all $i, j$, that is when $a_{ij} = 0$ for $i \ne j$. Hence

$$C_{GL_n(F)}(D) = \lbrace \text{invertible diagonal matrices} \rbrace ,$$

an abelian group, a copy of the product of $n$ copies of the multiplicative group of $F$. Repeated diagonal entries enlarge the centraliser: if all $d_i$ are equal, $D$ is a scalar matrix and its centraliser is all of $GL_n(F)$. The scalar matrices are exactly the centre of $GL_n(F)$ ([[grp.linear.centre-of-gl]]; Exercise 4 for $n = 2$). The script checks $n = 2$ over the fields with $3$, $5$ and $7$ elements, and the linear computation for $n = 3$ over the field with $5$ elements; these are instances, so the unit is not marked `script`.

<!-- unit: kind=example id=grp.cosets.eg-maximal-abelian-subgroups-of-d4 check=attacked,script -->
**Example (the maximal abelian subgroups of $D_4$).** They are

$$R = \lbrace e, r, r^2, r^3 \rbrace, \qquad V_1 = \lbrace e, r^2, s, r^2 s \rbrace, \qquad V_2 = \lbrace e, r^2, rs, r^3 s \rbrace .$$

Each is abelian. $R$ is cyclic. In $V_1$ and in $V_2$, the elements $e$ and $r^2$ are central ([[grp.cosets.eg-centres-of-small-groups]]), so they commute with everything, and the two remaining elements commute with each other: $s (r^2 s) = r^{-2} s s = r^2 = r^2 s s = (r^2 s) s$, and $(rs)(r^3 s) = r r^{-3} s s = r^{-2} = r^2$, while $(r^3 s)(rs) = r^3 r^{-1} s s = r^2$. Each equals its own centraliser. For $R$: it is abelian, so $R \subseteq C(R)$ by part 1 of [[grp.cosets.maximal-abelian-self-centralising]]; and $r \in R$, so $C(R) \subseteq C(r) = R$ by part 3 of [[grp.cosets.centraliser]] and [[grp.cosets.eg-centralisers-in-s3-d4-q8]]. In the same way $V_1 \subseteq C(V_1) \subseteq C(s) = V_1$ and $V_2 \subseteq C(V_2) \subseteq C(rs) = V_2$. So by [[grp.cosets.maximal-abelian-self-centralising]] each is maximal abelian. There are no others. Let $M$ be a maximal abelian subgroup of $D_4$. If $M \subseteq Z(D_4) = \lbrace e, r^2 \rbrace$, then $M$ lies properly in the abelian subgroup $R$, so $M$ is not maximal; this case does not occur. Otherwise $M$ contains some $x \notin Z(D_4)$. Every element of $M$ commutes with $x$, since $M$ is abelian, so $M \subseteq C(x)$; by [[grp.cosets.eg-centralisers-in-s3-d4-q8]] $C(x)$ is one of $R, V_1, V_2$, which is abelian, and maximality gives $M = C(x)$. Any two of $R, V_1, V_2$ meet in $Z(D_4)$.

The subgroup $\langle s \rangle = \lbrace e, s \rbrace$ is abelian but not maximal: its centraliser $C(s) = V_1$ is larger, and $V_1$ is the larger abelian subgroup that the proof of the proposition builds from it with $y = r^2$.

<!-- unit: kind=false-statement id=grp.cosets.false-centraliser-is-normal check=attacked,script -->
**False: "the centraliser of an element is a normal subgroup."**

*Why it is tempting.* $C_G(x)$ is defined by the condition $g x g^{-1} = x$, which looks like a condition about conjugation; the centre, defined the same way with every $x$ at once, is normal.

*Witness.* $G = S_3$ and $x = (1\,2)$. Then $C_{S_3}((1\,2)) = \lbrace e, (1\,2) \rbrace$, and $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$ is not in it. No smaller group will do: every group of order less than $6$ is abelian ([[grp.zoo.smallest-nonabelian-group]]), and there every centraliser is the whole group.

*Where the argument fails.* Conjugating $C_G(x)$ by $g$ gives the centraliser of a different element: $g C_G(x) g^{-1} = C_G(g x g^{-1})$ ([[grp.cosets.centraliser-of-conjugate]]). Here $(1\,3) C(1\,2) (1\,3)^{-1} = C((2\,3)) = \lbrace e, (2\,3) \rbrace$. The centraliser of $x$ is normal when $x$ is fixed by every conjugation, and more generally the centraliser of a normal subgroup is normal (Exercise 15).

<!-- unit: kind=false-statement id=grp.cosets.false-centraliser-is-abelian check=attacked,script -->
**False: "the centraliser of a non-central element is abelian."**

*Why it is tempting.* In $S_3$, $D_4$ and $Q_8$ every non-central element has an abelian centraliser (the example above), and an element commutes with everything in its centraliser.

*Witness.* $G = S_4$ and $x = (1\,2)(3\,4)$. By cycle type ([[grp.permutations.conjugacy-is-cycle-type]]) the class of $x$ is the three products of two disjoint transpositions, so $|C_{S_4}(x)| = 24/3 = 8$ by [[grp.cosets.class-size-is-index]]. The eight permutations

$$e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3),\ (1\,3\,2\,4),\ (1\,4\,2\,3)$$

each commute with $x$: $e$ and $x$ do; $(1\,2)$ commutes with itself and with the disjoint cycle $(3\,4)$, hence with their product $x$, and likewise $(3\,4)$; $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ lie with $x$ in the four-group $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which is abelian (each element other than $e$ has order $2$, and the product of any two of them, in either order, is the third); and $(1\,3\,2\,4)^2 = (1\,2)(3\,4) = x$, so $(1\,3\,2\,4)$ commutes with $x$, as does its inverse $(1\,4\,2\,3)$. They are eight distinct elements of a set of size $8$, so they are all of $C_{S_4}(x)$.

The element $x$ is not central, since $|C_{S_4}(x)| = 8 < 24$. But $(1\,2)$ and $(1\,3)(2\,4)$ both lie in $C_{S_4}(x)$ and do not commute: $(1\,2) \cdot (1\,3)(2\,4) = (1\,3\,2\,4)$ while $(1\,3)(2\,4) \cdot (1\,2) = (1\,4\,2\,3)$. The centraliser is a copy of $D_4$, the symmetries of a square with corners $1, 3, 2, 4$ in that order.

*Where the argument fails.* Every element of $C_G(x)$ commutes with $x$; nothing makes two elements of $C_G(x)$ commute with each other. What is true is that $x$ is central in $C_G(x)$, so $\langle x \rangle \subseteq Z(C_G(x))$.

<!-- unit: kind=false-statement id=grp.cosets.false-normal-abelian-is-central check=attacked,script -->
**False: "an abelian normal subgroup lies in the centre."**

*Why it is tempting.* Subgroups of the centre are abelian and normal (the proposition on the centre); this is the converse.

*Witness.* $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ in $S_3$: it is cyclic, so abelian, and normal, being the kernel of the sign map, of index $2$ ([[grp.permutations.alternating-group]]); but $Z(S_3) = \lbrace e \rbrace$. Concretely $(1\,2)(1\,2\,3) = (2\,3) \ne (1\,3) = (1\,2\,3)(1\,2)$. Again $S_3$ is a smallest witness, since every group of order less than $6$ is abelian ([[grp.zoo.smallest-nonabelian-group]]) and in an abelian group every subgroup is central. This is also part (c) of [[x.grp.cosets.normal-subgroups.03]].

*Where the argument fails.* Normality says $g a g^{-1} \in A$, not $g a g^{-1} = a$: conjugation may permute the elements of $A$ among themselves, here swapping the two 3-cycles. What is true: an abelian subgroup $A$ satisfies $A \subseteq C_G(A)$, and a normal subgroup $N = \lbrace e, n \rbrace$ of order $2$ is central, because $g n g^{-1}$ lies in $N$ and is not $e$ (else $n = e$), so it is $n$. That is part (d) of [[x.grp.cosets.normal-subgroups.03]].

<!-- unit: kind=false-statement id=grp.cosets.false-centre-of-subgroup-in-centre check=attacked,script -->
**False: "if $H \le G$ then $Z(H) \subseteq Z(G)$."**

*Why it is tempting.* It looks like a monotonicity statement, and the inclusion $Z(G) \cap H \subseteq Z(H)$, which is true, reads the same at a glance.

*Witness.* $G = S_3$ and $H = A_3$. Since $H$ is abelian, $Z(H) = H$, which has three elements, while $Z(S_3) = \lbrace e \rbrace$. A smallest witness again, for the same reason.

*Where the argument fails.* An element of $Z(H)$ commutes with every element of $H$; being central in $G$ needs it to commute with the elements outside $H$ too. The true inclusion goes the other way: an element of $Z(G)$ that lies in $H$ commutes with all of $H$, so $Z(G) \cap H \subseteq Z(H)$.

<!-- unit: kind=false-statement id=grp.cosets.false-centre-of-quotient check=attacked,script -->
**False: "if $N$ is a normal subgroup of $G$, the centre of $G/N$ is the image of the centre of $G$, namely $Z(G)N/N$."**

*Why it is tempting.* The image of a central element is central in the quotient (if $zg = gz$ then $zN \cdot gN = gN \cdot zN$), so $Z(G)N/N \subseteq Z(G/N)$, and one expects equality.

*Witness.* $G = S_3$ and $N = A_3$, which is normal of index $2$ ([[grp.permutations.alternating-group]], [[grp.cosets.quotient-group]]). The quotient has order $2$, so it is abelian and $Z(S_3/A_3) = S_3/A_3$ has two elements; the image of $Z(S_3) = \lbrace e \rbrace$ has one. A second witness: $D_4$ with $N = Z(D_4) = \lbrace e, r^2 \rbrace$, where $D_4/N$ has order $4$, so it is abelian ([[grp.zoo.smallest-nonabelian-group]]) and its centre has four elements, but the image of $Z(D_4) = N$ is the identity coset alone. The same false statement is recorded as [[grp.zoo.false-centre-of-quotient-is-image-of-centre]].

*Where the argument fails.* $gN$ is central in $G/N$ when $g h g^{-1} h^{-1} \in N$ for every $h$, that is when $g$ commutes with everything up to an element of $N$. This is weaker than commuting with everything. The elements central up to $Z(G)$ are the subject of [[grp.nilpotent.central-series]].

<!-- unit: kind=false-statement id=grp.cosets.false-commuting-with-a-non-generating-set check=attacked,script -->
**False: "an element that commutes with every element of a set $S$ is central" (the hypothesis that $S$ generates $G$, dropped).**

*Why it is tempting.* The test on generators says exactly this when $S$ generates $G$, and in computations the set $S$ is often a pair of elements whose span is not checked.

*Witness.* $G = D_4$ and $S = \lbrace s, r^2 \rbrace$. The element $s$ commutes with $s$ and with $r^2$ (the pair), but it is not central, since $rs \ne sr$. Here $\langle S \rangle = V_1$ has order $4$.

*Where the argument fails.* Both proofs of [[grp.cosets.centre-from-generators]] show that an element commuting with $S$ commutes with $\langle S \rangle$, and nothing more. Part 1 of that proposition is still true: $Z(G) \subseteq C_G(S)$ for every $S$, so testing against any set of elements gives an upper bound for the centre, which is how Exercise 4 is solved.

## Exercises

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Find the centre of $A_4$. (b) Find the centre of $S_4$.

<details>
<summary>Solution</summary>

**Answer.** Both are $\lbrace e \rbrace$.

Only part 1 of [[grp.cosets.centre-from-generators]] is needed: for any elements $a, b$, the centre lies in $C(a) \cap C(b)$. When that intersection is $\lbrace e \rbrace$, nothing has to be known about what $a$ and $b$ generate.

(a) Let $a = (1\,2\,3)$ and $b = (1\,2)(3\,4)$. They do not commute: $ab = (1\,3\,4)$ and $ba = (2\,4\,3)$. The class of $a$ in $A_4$ has $4$ elements ([[grp.cosets.eg-classes-of-small-groups]]), so $|C_{A_4}(a)| = 12/4 = 3$ by [[grp.cosets.class-size-is-index]]; since $C_{A_4}(a)$ contains $\langle a \rangle$, which has order $3$, $C_{A_4}(a) = \lbrace e, a, a^2 \rbrace$. Of these three, $e$ commutes with $b$, and $a$ does not. Nor does $a^2$: if $a^2$ commuted with $b$, so would $(a^2)^2 = a^4 = a$. So $Z(A_4) \subseteq C_{A_4}(a) \cap C_{A_4}(b) = \lbrace e \rbrace$. (In fact $a$ and $b$ generate $A_4$: the subgroup they generate contains $b$ and $a b a^{-1} = (1\,4)(2\,3)$, hence the four-group $V$, and $a$, so its order is divisible by $4$ and $3$.)

(b) Let $t = (1\,2)$ and $c = (1\,2\,3\,4)$. By cycle type ([[grp.permutations.conjugacy-is-cycle-type]]) the class of $t$ is the six transpositions and the class of $c$ is the six 4-cycles, so both centralisers have order $24/6 = 4$. The four permutations $e$, $(1\,2)$, $(3\,4)$, $(1\,2)(3\,4)$ commute with $t$ (disjoint or equal cycles commute), so they are $C_{S_4}(t)$; and $C_{S_4}(c) = \langle c \rangle = \lbrace e, c, (1\,3)(2\,4), (1\,4\,3\,2) \rbrace$. The intersection is $\lbrace e \rbrace$: $c$ and $c^3 = (1\,4\,3\,2)$ are not in $C_{S_4}(t)$, and neither is $c^2 = (1\,3)(2\,4)$, since $c^2 t c^{-2} = (3\,4) \ne t$. So $Z(S_4) = \lbrace e \rbrace$.

**Techniques.** [[tech.compare-sizes-to-force-equality]].

**Where else.** The same bound by two centralisers gives the centres in [[grp.cosets.eg-centres-of-small-groups]] and [[grp.cosets.eg-centre-of-dn]]; for every $n \ge 3$ the centre of $S_n$ is found in Exercise 19 by another route.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** For every element $x$ of $A_4$, find $C_{A_4}(x)$ and $\operatorname{Cl}_{A_4}(x)$, each without using the other, and then check that $|\operatorname{Cl}_{A_4}(x)| \cdot |C_{A_4}(x)| = 12$.

<details>
<summary>Solution</summary>

**Answer.** Let $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.

- $C(e) = A_4$ and $\operatorname{Cl}(e) = \lbrace e \rbrace$: $1 \cdot 12 = 12$.
- For each of the three elements $x \in V$ other than $e$: $C(x) = V$ and $\operatorname{Cl}(x) = V \setminus \lbrace e \rbrace$: $3 \cdot 4 = 12$.
- For each of the eight 3-cycles $x$: $C(x) = \langle x \rangle = \lbrace e, x, x^2 \rbrace$, and $\operatorname{Cl}(x) = \lbrace v x v^{-1} : v \in V \rbrace$, four 3-cycles: $4 \cdot 3 = 12$. The two classes of 3-cycles are $\lbrace (1\,2\,3), (1\,3\,4), (1\,4\,2), (2\,4\,3) \rbrace$ and $\lbrace (1\,3\,2), (1\,4\,3), (1\,2\,4), (2\,3\,4) \rbrace$; each 3-cycle lies in one and its inverse in the other.

The twelve elements of $A_4$ are $e$, the three elements of $V$ other than $e$, which have order $2$ and move every point, and the eight 3-cycles, which have order $3$ and fix exactly one point each. $V$ is an abelian subgroup: its elements other than $e$ have order $2$, and the product of any two of them is the third. Two facts are used throughout.

- *Conjugation moves fixed points.* If $x(d) = d$, then $(g x g^{-1})(g(d)) = g(x(d)) = g(d)$, so $g x g^{-1}$ fixes $g(d)$.
- *$V$ moves a point $d$ to every point.* The three elements of $V$ other than $e$ are the three ways of splitting $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs, and in each of them $d$ is paired with a different one of the other three points. So the four elements of $V$ send $d$ to four different points.

*$x$ a 3-cycle, fixing the point $d$: the centraliser.* Let $g \in C(x)$. Then $g x g^{-1} = x$ fixes $g(d)$, and $d$ is the only point that $x$ fixes, so $g(d) = d$. The elements of $A_4$ that fix $d$ are $e$ and the two 3-cycles on the other three points, which are $x$ and $x^2 = x^{-1}$. So $C(x) \subseteq \langle x \rangle$, and $\langle x \rangle \subseteq C(x)$ because powers of $x$ commute with $x$. So $C(x) = \langle x \rangle$.

*$x$ a 3-cycle: the class.* The twelve products $v x^j$ with $v \in V$ and $j \in \lbrace 0, 1, 2 \rbrace$ are distinct: if $v x^j = v' x^{j'}$ then $v'^{-1} v = x^{j' - j}$ lies in $V \cap \langle x \rangle$, which is $\lbrace e \rbrace$ since the elements of $V$ other than $e$ have order $2$ and those of $\langle x \rangle$ other than $e$ have order $3$. So these twelve products are all of $A_4$. For $g = v x^j$, $g x g^{-1} = v x^j x x^{-j} v^{-1} = v x v^{-1}$. So $\operatorname{Cl}(x) = \lbrace v x v^{-1} : v \in V \rbrace$, which has at most four elements. It has exactly four. Each $v x v^{-1}$ has order $3$, since conjugation preserves orders (part 4 of [[grp.cosets.conjugation-preserves-structure]]), so it is a 3-cycle and fixes exactly one point; it fixes $v(d)$, so $v(d)$ is its only fixed point. The four points $v(d)$ are different, so the four conjugates are different. For $x = (1\,2\,3)$, with $d = 4$, applying the three elements of $V$ other than $e$ to the entries gives $(2\,1\,4) = (1\,4\,2)$, $(3\,4\,1) = (1\,3\,4)$ and $(4\,3\,2) = (2\,4\,3)$, which is the first class listed in the answer. The classes partition $A_4$ ([[grp.cosets.conjugate]]), so the other four 3-cycles are a union of classes of 3-cycles, each with four elements: they form the second class. The inverses of the four 3-cycles of the first class are the four of the second.

*$x \in V$, $x \ne e$: the centraliser.* $V$ is abelian, so $V \subseteq C(x)$. No 3-cycle $y$ lies in $C(x)$: otherwise $x$ commutes with $y$, so $x \in C(y) = \langle y \rangle$ by the case above, but $x$ has order $2$ and the elements of $\langle y \rangle$ have order $1$ or $3$. So $C(x) = V$.

*$x \in V$, $x \ne e$: the class.* Conjugation preserves orders (part 4 of [[grp.cosets.conjugation-preserves-structure]]), and the elements of order $2$ in $A_4$ are the three elements of $V$ other than $e$, so $\operatorname{Cl}(x) \subseteq V \setminus \lbrace e \rbrace$. A conjugate $\sigma \tau \sigma^{-1}$ of a permutation $\tau$ is found by applying $\sigma$ to the entries of the cycles of $\tau$ ([[grp.permutations.conjugacy-is-cycle-type]]). So $(1\,2\,3)$ conjugates $(1\,2)(3\,4)$ to $(2\,3)(1\,4) = (1\,4)(2\,3)$, and $(1\,3\,2)$ conjugates it to $(3\,1)(2\,4) = (1\,3)(2\,4)$. So the class of $(1\,2)(3\,4)$ is all of $V \setminus \lbrace e \rbrace$, and since the classes partition $A_4$ ([[grp.cosets.conjugate]]) it is also the class of each of the other two.

*$x = e$.* Every element commutes with $e$, and $g e g^{-1} = e$.

In every case the product is $12$, as [[grp.cosets.class-size-is-index]] says it must be; that theorem was not used.

**Techniques.** [[tech.conjugate-by-relabelling]], for the conjugates of $(1\,2)(3\,4)$ and for the fixed point of a conjugate; [[tech.compare-sizes-to-force-equality]], where twelve distinct products fill $A_4$.

**Where else.** Exercise 19 finds $Z(S_n)$ by watching where conjugation sends the points of a transposition. Exercise 1(a) and Exercise 21 go the other way, reading the order of a centraliser off a known class size.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.03 form=compute marking=rule level=2 check=attacked -->
**Exercise 3.** Let $F$ be a field, and let $\mathrm{UT}_3(F)$ be the set of $3 \times 3$ matrices over $F$ of the form

$$M(a, b, c) = \begin{pmatrix} 1 & a & b \\ 0 & 1 & c \\ 0 & 0 & 1 \end{pmatrix}, \qquad a, b, c \in F,$$

a group under matrix multiplication. Find $Z(\mathrm{UT}_3(F))$. When $F$ is the field with $p$ elements, $p$ a prime, find $|\mathrm{UT}_3(F)|$ and $|Z(\mathrm{UT}_3(F))|$.

<details>
<summary>Solution</summary>

**Answer.** $Z(\mathrm{UT}_3(F)) = \lbrace M(0, b, 0) : b \in F \rbrace$. For $F$ with $p$ elements, $|\mathrm{UT}_3(F)| = p^3$ and $|Z(\mathrm{UT}_3(F))| = p$.

Multiplying out,

$$M(a, b, c)\, M(a', b', c') = M(a + a',\ b + b' + a c',\ c + c') .$$

So $M(a, b, c)$ and $M(a', b', c')$ commute exactly when $b + b' + ac' = b' + b + a'c$, that is when $ac' = a'c$. An element $M(a, b, c)$ is central when this holds for all $a', c'$. Taking $a' = 1$, $c' = 0$ gives $0 = c$; taking $a' = 0$, $c' = 1$ gives $a = 0$. Conversely, if $a = c = 0$ the condition reads $0 = 0$. So the centre is the set of $M(0, b, 0)$, one for each $b \in F$. For $F$ with $p$ elements there are $p^3$ choices of $(a, b, c)$ and $p$ choices of $b$.

The group is not abelian: $M(1, 0, 0)$ and $M(0, 0, 1)$ do not commute, since $1 \cdot 1 \ne 0 \cdot 0$. The script checks the product formula and the centre for $p = 2, 3, 5$, which are instances only.

**Techniques.** None from the registry. The solution writes the commuting condition in coordinates and specialises it to two chosen elements.

**Where else.** This is the unitriangular group [[grp.linear.unitriangular-group]]; for $F$ with $p$ elements it is [[grp.linear.heisenberg-group]], a non-abelian group of order $p^3$ to which Exercise 22 applies. The map $M(a, b, c) \mapsto (a, c)$ is a homomorphism onto $F \times F$ with kernel $Z(\mathrm{UT}_3(F))$, so here $\mathrm{UT}_3(F)/Z(\mathrm{UT}_3(F))$ is abelian although $\mathrm{UT}_3(F)$ is not, as in [[grp.cosets.false-abelian-central-quotient]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.04 form=compute marking=rule level=2 check=attacked -->
**Exercise 4.** Let $F$ be a field. Find the centre of $GL_2(F)$, and the centre of the subgroup $SL_2(F)$ of matrices of determinant $1$.

<details>
<summary>Solution</summary>

**Answer.** $Z(GL_2(F))$ is the set of scalar matrices $aI$ with $a \ne 0$. $Z(SL_2(F)) = \lbrace I, -I \rbrace$, which has one element when $F$ has characteristic $2$ and two otherwise.

Let $U = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $L = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, both of determinant $1$. For $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$,

$$AU = \begin{pmatrix} a & a + b \\ c & c + d \end{pmatrix}, \quad UA = \begin{pmatrix} a + c & b + d \\ c & d \end{pmatrix}, \quad AL = \begin{pmatrix} a + b & b \\ c + d & d \end{pmatrix}, \quad LA = \begin{pmatrix} a & b \\ a + c & b + d \end{pmatrix} .$$

So $AU = UA$ exactly when $c = 0$ and $a = d$, and $AL = LA$ exactly when $b = 0$ and $a = d$. A matrix commuting with both is $aI$.

*$GL_2(F)$.* A central element commutes with $U$ and $L$, so it is a scalar matrix $aI$, with $a \ne 0$ since it is invertible. Conversely $aI$ commutes with every matrix, since $(aI)B = aB = B(aI)$. So the centre is the non-zero scalar matrices. Here $U$ and $L$ were used only to bound the centre from above, as in part 1 of [[grp.cosets.centre-from-generators]]; whether they generate $GL_2(F)$ does not matter, because the candidates that survive were then shown to be central directly.

*$SL_2(F)$.* $U$ and $L$ lie in $SL_2(F)$, so the same computation shows that a central element of $SL_2(F)$ is a scalar matrix $aI$, and $\det(aI) = a^2 = 1$. In a field $a^2 = 1$ means $(a - 1)(a + 1) = 0$, so $a = \pm 1$; and $\pm I$ are central. In characteristic $2$, $-I = I$.

The script checks both answers over the fields with $2, 3, 5, 7$ elements, which are instances only.

**Techniques.** None from the registry. The solution brackets the centre between the centraliser of two chosen elements and a set of elements that commute with everything.

**Where else.** For every $n$ the centre of $GL_n(F)$ is the scalars ([[grp.linear.centre-of-gl]]), by the same method with the elementary matrices in place of $U$ and $L$. Dividing out these centres gives the projective groups of [[grp.linear.projective-groups-centreless]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.05 form=compute marking=rule level=2 check=attacked -->
**Exercise 5.** Let $F$ be a field. Find the centraliser in $GL_2(F)$ of each of the following, and say whether it is abelian.

(a) $D = \begin{pmatrix} \lambda & 0 \\ 0 & \mu \end{pmatrix}$ with $\lambda, \mu$ non-zero and $\lambda \ne \mu$.
(b) The shear $U = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$.
(c) The quarter turn $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.

<details>
<summary>Solution</summary>

**Answer.** (a) The invertible diagonal matrices. (b) The matrices $\begin{pmatrix} a & b \\ 0 & a \end{pmatrix}$ with $a \ne 0$. (c) The matrices $\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$ with $a^2 + b^2 \ne 0$. All three are abelian.

Write $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$.

(a) $AD = \begin{pmatrix} \lambda a & \mu b \\ \lambda c & \mu d \end{pmatrix}$ and $DA = \begin{pmatrix} \lambda a & \lambda b \\ \mu c & \mu d \end{pmatrix}$. Equality means $(\mu - \lambda) b = 0$ and $(\lambda - \mu) c = 0$, so $b = c = 0$. This is the case $n = 2$ of [[grp.cosets.eg-centraliser-of-diagonal-matrix]]. Diagonal matrices commute with each other.

(b) By the computation of Exercise 4, $AU = UA$ exactly when $c = 0$ and $a = d$. The determinant is then $a^2$, non-zero exactly when $a \ne 0$. Such a matrix is $aI + bN$ with $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, and any two matrices of the form $aI + bN$ commute, because $I$ and $N$ commute.

(c) $AJ = \begin{pmatrix} b & -a \\ d & -c \end{pmatrix}$ and $JA = \begin{pmatrix} -c & -d \\ a & b \end{pmatrix}$. Equality means $b = -c$ and $a = d$. So $A = \begin{pmatrix} a & -c \\ c & a \end{pmatrix}$; renaming $c$ as $b$ gives the form in the answer, which is $aI + bJ$. Its determinant is $a^2 + b^2$. Any two matrices $aI + bJ$ commute, because $I$ and $J$ commute.

Over the real numbers $a^2 + b^2 \ne 0$ means that $a$ and $b$ are not both $0$, and $aI + bJ \mapsto a + bi$ identifies the centraliser of $J$ with the non-zero complex numbers under multiplication. Over the field with $5$ elements it means more: $1^2 + 2^2 = 5 = 0$, so $I + 2J$ is not invertible, and the centraliser has $25 - 1 - 8 = 16$ elements. The script checks (a), (b) and (c) over the fields with $3$, $5$ and $7$ elements; these are instances only.

**Techniques.** None from the registry. Each centraliser is found by solving the linear equations $AX = XA$ in the entries of $A$.

**Where else.** All three centralisers are abelian because each is the set of invertible matrices of the form $aI + bX$ for one matrix $X$: for any $2 \times 2$ matrix that is not scalar this holds, which is part of [[grp.linear.tori-of-gl2]] and of [[grp.linear.conjugacy-classes-of-gl2]], where the class sizes are read off these centralisers.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.06 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 6.** Supply the missing equation in this proof that the centre is closed under inverses, and give the reasons for the simplification that produces it and for the step that follows it.

> Let $z \in Z(G)$ and $g \in G$. Then $zg = gz$. Multiplying both sides of this equation on the left by $z^{-1}$, and simplifying, gives $\underline{\qquad\qquad}$. Hence $g z^{-1} = z^{-1} g$. As $g$ was arbitrary, $z^{-1} \in Z(G)$.

<details>
<summary>Solution</summary>

**Answer.** $g = z^{-1} g z$. The rule for marking: accept this equation with its two sides in either order and with any placing of brackets, and nothing else; the unsimplified $z^{-1}(zg) = z^{-1}(gz)$ is not accepted, since the line asks for the equation after simplifying.

*The missing equation.* Equal elements give equal products, so $z^{-1}(zg) = z^{-1}(gz)$. The left side simplifies by associativity and $z^{-1} z = e$: $z^{-1}(zg) = (z^{-1} z) g = e g = g$. The right side is $z^{-1} g z$ by associativity. So $g = z^{-1} g z$.

*The next step.* Multiply both sides of $g = z^{-1} g z$ on the right by $z^{-1}$: $g z^{-1} = (z^{-1} g z) z^{-1} = z^{-1} g (z z^{-1}) = z^{-1} g e = z^{-1} g$, by associativity and $z z^{-1} = e$.

**Techniques.** None from the registry. The step multiplies an equation on both sides by an inverse and cancels.

**Where else.** The same step shows that a centraliser is closed under inverses in [[grp.cosets.centraliser.proof-subgroup-test]], and that $z$ commutes with $s^{-1}$ in [[grp.cosets.centre-from-generators.proof-induction-on-word-length]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.07 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 7.** True or false? Give a proof or a witness for each.

(a) If $G$ is not abelian, then $Z(G) \ne C_G(g)$ for every $g \in G$.
(b) If $G$ is not abelian, then $C_G(g) \ne G$ for every $g \in G$.
(c) For every group $G$ and every $g \in G$, $Z(G)$ is a proper subgroup of $C_G(g)$.
(d) For every group $G$ and every $g \notin Z(G)$, $C_G(g)$ is the subgroup generated by $Z(G)$ and $g$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) False.

(a) Always $Z(G) \subseteq C_G(g)$. If $g$ is not central, then $g \in C_G(g)$ and $g \notin Z(G)$, so the two differ. If $g$ is central, then $C_G(g) = G$, and $G \ne Z(G)$ because $G$ is not abelian. This is part 4 of [[grp.cosets.centraliser-sandwich]].

(b) Take $g = e$, or any central $g$: then $C_G(g) = G$. For instance $C_{D_4}(r^2) = D_4$. The statement becomes true for $g \notin Z(G)$.

(c) In an abelian group, $Z(G) = G = C_G(g)$ for every $g$; for instance $G = C_4$. By (a), the statement holds exactly for the non-abelian groups.

(d) In $A_4$ take $g = (1\,2)(3\,4)$. Then $Z(A_4) = \lbrace e \rbrace$ (Exercise 1), so the subgroup generated by $Z(A_4)$ and $g$ is $\lbrace e, g \rbrace$, but $C_{A_4}(g) = V$ has four elements (Exercise 2). The statement is tempting because it holds for every non-central element of $S_3$, $D_4$ and $Q_8$ ([[grp.cosets.eg-centralisers-in-s3-d4-q8]]); what is always true is the inclusion of part 1 of [[grp.cosets.centraliser-sandwich]].

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Statement (a) is used in [[grp.cosets.central-quotient-not-prime]] and in Exercise 14. The standard small groups supply the witnesses for the false statements of [[grp.cosets.false-centraliser-is-abelian]] and [[grp.cosets.false-every-subgroup-normal]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $x$ be an element of a group $G$. True or false?

(a) $C_G(x) = C_G(x^{-1})$.
(b) $C_G(x) \subseteq C_G(x^2)$.
(c) $C_G(x) = C_G(x^2)$.
(d) If $x$ has finite odd order, then $C_G(x) = C_G(x^2)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True.

(a) $\langle x \rangle = \langle x^{-1} \rangle$, and $C_G(S) = C_G(\langle S \rangle)$ by part 2 of [[grp.cosets.centraliser]]. So both centralisers equal $C_G(\langle x \rangle)$.

(b) If $gx = xg$ then $g x^2 = x g x = x^2 g$.

(c) In $D_4$ take $x = r$: $C_{D_4}(r) = \lbrace e, r, r^2, r^3 \rbrace$, while $r^2$ is central, so $C_{D_4}(r^2) = D_4$.

(d) Let $x$ have order $n$, odd. Then $n + 1$ is even and $x = x^{n+1} = (x^2)^{(n+1)/2}$. So $x \in \langle x^2 \rangle$, and an element commuting with $x^2$ commutes with every power of $x^2$, since $C_G(g)$ is a subgroup; in particular with $x$. So $C_G(x^2) \subseteq C_G(x)$, and (b) gives the other inclusion.

**Techniques.** [[tech.bezout-on-exponents]], in (d).

**Where else.** Exercise 9 is the general form of (b) and (d). Writing $x$ as a power of $x^k$ is the same move as in [[grp.foundations.order-of-power]], where it shows that $x^k$ generates $\langle x \rangle$ when $k$ is coprime to the order.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $x \in G$ and let $k$ be an integer.

(a) Prove that $C_G(x) \subseteq C_G(x^k)$.
(b) Prove that if $x$ has finite order $n$ and $\gcd(k, n) = 1$, then $C_G(x) = C_G(x^k)$.
(c) Show that (b) has no analogue for elements of infinite order: give a group $G$, an element $x$ of infinite order and an integer $k \ne 0$ with $C_G(x^k) \ne C_G(x)$.

<details>
<summary>Solution</summary>

(a) Let $g \in C_G(x)$. Then $x \in C_G(g)$, and $C_G(g)$ is a subgroup ([[grp.cosets.centraliser]]), so it contains every power of $x$, in particular $x^k$. So $g$ commutes with $x^k$.

(b) Since $\gcd(k, n) = 1$ there are integers $a, b$ with $ak + bn = 1$. Then $x = x^{ak + bn} = (x^k)^a (x^n)^b = (x^k)^a$, using $x^n = e$. So $x$ is a power of $x^k$, and (a) applied to $x^k$ and the exponent $a$ gives $C_G(x^k) \subseteq C_G((x^k)^a) = C_G(x)$. With (a), equality.

(c) Let $G = \mathbb{Z} \times S_3$, with the first factor written additively and products taken coordinate by coordinate, and let $x = (1, c)$ with $c = (1\,2\,3)$. Then $x$ has infinite order, since its first coordinate does. Its centraliser is $\mathbb{Z} \times C_{S_3}(c) = \mathbb{Z} \times A_3$, because $(m, \sigma)$ commutes with $(1, c)$ exactly when $\sigma$ commutes with $c$, and $C_{S_3}(c) = A_3$ ([[grp.cosets.eg-centres-of-small-groups]]). But $x^3 = (3, c^3) = (3, e)$, and $(3, e)$ commutes with every $(m, \sigma)$. So $C_G(x^3) = G \ne C_G(x)$. For the same $x$, $k = 2$ happens to give equality, since $x^2 = (2, c^2)$ and $c^2$ also generates $A_3$. What fails for elements of infinite order is the argument of (b): $x$ is a power of $x^k$ only when $k = \pm 1$, since $(x^k)^a = x$ would give $x^{ka - 1} = e$, which for $x$ of infinite order forces $ka = 1$. The condition $k \ne 0$ in the question excludes the empty case $x^0 = e$, whose centraliser is $G$ for every $x$.

**Techniques.** [[tech.check-on-generators]] in (a), [[tech.bezout-on-exponents]] in (b), [[tech.test-against-infinite-groups]] in (c).

**Where else.** The same identity $x = (x^k)^a$ shows that $\langle x^k \rangle = \langle x \rangle$ when $k$ is coprime to $n$ ([[grp.foundations.order-of-power]]), and that conjugation by $x$ and by $x^k$ fix the same subgroups in that case. Equivalently, (a) is parts 2 and 3 of [[grp.cosets.centraliser]]: $C_G(x) = C_G(\langle x \rangle)$ by part 2 with $S = \lbrace x \rbrace$, and $C_G(\langle x \rangle) \subseteq C_G(x^k)$ by part 3, since $x^k \in \langle x \rangle$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** (a) Suppose $G$ has exactly one element $t$ of order $2$. Prove that $t \in Z(G)$.
(b) Let $N$ be a normal subgroup of $G$ with exactly three elements. Prove that either $N \subseteq Z(G)$ or $C_G(N)$ has index $2$ in $G$. Give an example of each.

<details>
<summary>Solution</summary>

(a) Let $g \in G$. Conjugation preserves orders (part 4 of [[grp.cosets.conjugation-preserves-structure]]), so $g t g^{-1}$ has order $2$, and it is therefore $t$. So $gt = tg$ for every $g$. In $Q_8$ this is the element $-1$.

(b) A group with three elements is cyclic, generated by either of its elements other than $e$, each of order $3$ (Lagrange's theorem, [[grp.cosets.lagrange]]). Write $N = \lbrace e, a, a^{-1} \rbrace$ with $a \ne a^{-1}$. By part 2 of [[grp.cosets.centraliser]], $C_G(N) = C_G(\langle a \rangle) = C_G(a)$. For $g \in G$, the conjugate $g a g^{-1}$ lies in $N$, because $N$ is normal, and is not $e$, because $g a g^{-1} = e$ would give $a = e$. So $\operatorname{Cl}_G(a) \subseteq \lbrace a, a^{-1} \rbrace$ has $1$ or $2$ elements. By [[grp.cosets.class-size-is-index]], $[G : C_G(a)] = |\operatorname{Cl}_G(a)|$ is $1$ or $2$. Index $1$ means $C_G(N) = G$, that is $N \subseteq Z(G)$. No finiteness of $G$ was used.

*Examples.* In $S_3$ with $N = A_3$: $(1\,2)$ conjugates $(1\,2\,3)$ to $(1\,3\,2)$, so $C_{S_3}(N) = A_3$ has index $2$. In $C_3 \times S_3$ with $N = C_3 \times \lbrace e \rbrace$: $N$ is central, because the first factor is abelian and commutes coordinatewise with everything.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (a), [[tech.act-by-conjugation-on-elements]] in (b).

**Where else.** A normal subgroup of order $2$ is always central: part (d) of [[x.grp.cosets.normal-subgroups.03]]. In general $G/C_G(N)$ embeds in the automorphism group of $N$ ([[grp.homs.n-over-c]]), which for $N$ of order $3$ has order $2$; that is (b) again.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Let $G$ and $H$ be groups. (a) Find $Z(G \times H)$ in terms of $Z(G)$ and $Z(H)$. (b) Find the order of the centre of $S_3 \times C_4$ and of $D_4 \times Q_8$, and say whether each centre is cyclic.

<details>
<summary>Solution</summary>

**Answer.** (a) $Z(G \times H) = Z(G) \times Z(H)$. (b) $Z(S_3 \times C_4) = \lbrace e \rbrace \times C_4$ has order $4$ and is cyclic. $Z(D_4 \times Q_8) = \lbrace e, r^2 \rbrace \times \lbrace 1, -1 \rbrace$ has order $4$ and is not cyclic.

(a) In $G \times H$ the product is taken coordinate by coordinate ([[grp.products.direct-product]]), so $(g, h)$ and $(g', h')$ commute exactly when $g g' = g' g$ and $h h' = h' h$. If $g \in Z(G)$ and $h \in Z(H)$ both conditions hold for all $(g', h')$, so $(g, h)$ is central. Conversely, if $(g, h)$ is central, it commutes with $(g', e)$ for every $g' \in G$, so $g \in Z(G)$, and with $(e, h')$ for every $h' \in H$, so $h \in Z(H)$.

(b) $Z(S_3) = \lbrace e \rbrace$ and $Z(C_4) = C_4$, so the centre is $\lbrace e \rbrace \times C_4$, cyclic of order $4$. $Z(D_4) = \lbrace e, r^2 \rbrace$ and $Z(Q_8) = \lbrace \pm 1 \rbrace$ ([[grp.cosets.eg-centres-of-small-groups]]), so the centre has four elements, each of order at most $2$; a cyclic group of order $4$ has an element of order $4$, so this centre is not cyclic.

**Techniques.** None from the registry. The commuting condition is split into its two coordinates, and each coordinate is tested against a set of elements that is enough to force centrality.

**Where else.** Part (a) is [[grp.products.centre-of-product]]. It shows that a product of centreless groups is centreless, and that $D_4 \times C_2$, of order $16$, has a centre of order $4$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.12 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 12.** The following argument claims to prove that $C_G(x)$ is normal in $G$ for every $x \in G$. Exactly one step is wrong. Which, and why?

> Let $c \in C_G(x)$ and $g \in G$. We must show that $g c g^{-1} \in C_G(x)$, that is $(g c g^{-1})\, x\, (g c g^{-1})^{-1} = x$.
> (1) $(g c g^{-1})^{-1} = g c^{-1} g^{-1}$, by the rule for the inverse of a product.
> (2) So the left side equals $g c g^{-1} x g c^{-1} g^{-1}$.
> (3) The condition defining $C_G(x)$ is a condition about conjugation, and conjugating it by $g$ does not change it; so $g^{-1} x g = x$.
> (4) Substituting (3) into (2), the left side equals $g c x c^{-1} g^{-1}$.
> (5) Since $c \in C_G(x)$, $c x c^{-1} = x$, so the left side equals $g x g^{-1}$.
> (6) By (3) again, $g x g^{-1} = g (g^{-1} x g) g^{-1} = x$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

Step (3) asserts $g^{-1} x g = x$ for an arbitrary $g \in G$, which says that $x$ is central. Nothing in the hypotheses gives this. Every other step is a rule of group arithmetic or the hypothesis $c \in C_G(x)$, and step (6) only reuses (3). The claim is false: in $S_3$, $C((1\,2)) = \lbrace e, (1\,2) \rbrace$, and conjugating $(1\,2)$ by $(1\,3)$ gives $(2\,3)$, which does not commute with $(1\,2)$ ([[grp.cosets.false-centraliser-is-normal]]).

If $x$ is central the argument is correct and proves something true, since then $C_G(x) = G$. In general the correct statement is $g C_G(x) g^{-1} = C_G(g x g^{-1})$ ([[grp.cosets.centraliser-of-conjugate]]).

**Techniques.** None from the registry. Each step is tested against the hypotheses and the rules of group arithmetic.

**Where else.** The same slip, treating a conjugate as equal to the original, is the flaw in [[x.grp.actions.orbit-stabiliser.10]] (stabilisers along an orbit) and in [[grp.cosets.false-normal-abelian-is-central]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.13 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 13.** Let $x \in G$ and $C = C_G(x)$. Put the lines below in order to prove that $|\operatorname{Cl}_G(x)| = [G : C]$. One line does not belong. Give the order and name the line that does not belong.

- **A.** Read from right to left, this equivalence says that the rule $gC \mapsto g x g^{-1}$ on left cosets of $C$ is well defined; read from left to right, that it is injective.
- **B.** Let $g, h \in G$.
- **C.** Then $g x g^{-1} = h x h^{-1}$ holds if and only if $(h^{-1} g) x (h^{-1} g)^{-1} = x$: conjugate both sides by $h^{-1}$ in one direction and by $h$ in the other.
- **D.** That equation holds if and only if $h^{-1} g$ commutes with $x$, that is $h^{-1} g \in C$.
- **E.** That condition holds if and only if $gC = hC$. So $g x g^{-1} = h x h^{-1}$ if and only if $gC = hC$.
- **F.** The rule is also surjective onto $\operatorname{Cl}_G(x)$, since every element of the class is $g x g^{-1}$ for some $g$, the image of $gC$.
- **G.** Being a bijection from the set of left cosets of $C$ onto $\operatorname{Cl}_G(x)$, it shows that the class has $[G : C]$ elements.
- **H.** Since $C$ is normal in $G$, $gC = Cg$ for every $g$.

<details>
<summary>Solution</summary>

**Answer.** B, C, D, E, A, F, G. Line H does not belong.

B introduces $g$ and $h$. Each of C, D, E starts from what the line before it reaches: C ends with an equation, D starts from "that equation", D ends with a condition, E starts from "that condition". A reads the equivalence that E states. F says "also", so it comes after A, and G needs both A and F. Line H is not needed, and it is false in general ([[grp.cosets.false-centraliser-is-normal]]).

**Techniques.** [[tech.fibres-are-cosets]], [[tech.turn-coset-equality-into-membership]].

**Where else.** The same chain, with a stabiliser in place of $C$, is the proof of [[grp.actions.orbit-stabiliser]]; with the normaliser of a subgroup in place of $C$ and conjugate subgroups in place of conjugate elements, it is [[grp.cosets.conjugates-of-subgroup-count]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** (a) Prove that for every group $G$ the index $[G : Z(G)]$ is not a prime number. (b) Deduce that if $[G : Z(G)] \le 3$ then $G$ is abelian.

<details>
<summary>Solution</summary>

(a) Suppose $[G : Z(G)] = p$ with $p$ prime. Then $Z(G) \ne G$, so $G$ is not abelian and there is an element $x \notin Z(G)$. By part 3 of [[grp.cosets.centraliser-sandwich]],

$$Z(G) \subsetneq C_G(x) \subsetneq G .$$

By [[grp.cosets.index-multiplicative]], $p = [G : Z(G)] = [G : C_G(x)]\, [C_G(x) : Z(G)]$, and both factors are finite because the product is. Each factor is at least $2$, because each inclusion is strict and a subgroup of index $1$ is the whole group. So the prime $p$ is a product of two whole numbers each at least $2$, which is impossible. Nothing was assumed about $G$ being finite.

(b) The index is a positive whole number, so it is $1$, $2$ or $3$. By (a) it is not $2$ or $3$. So it is $1$: $Z(G) = G$ and $G$ is abelian.

**Techniques.** None from the registry. The solution factors the index along the chain of subgroups given by the sandwich.

**Where else.** This is [[grp.cosets.central-quotient-not-prime]], proved in the next lesson by a different route: if $G/Z(G)$ had prime order it would be cyclic, which forces $G$ abelian ([[grp.cosets.quotient-by-centre-cyclic]]). Exercise 22 uses (a) for groups of order $p^3$, and [[grp.pgroups.order-p-squared]] uses it for groups of order $p^2$.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $H$ be a subgroup of $G$.

(a) Prove that $H \cap C_G(H) = Z(H)$.
(b) Prove that if $H$ is normal in $G$, then $C_G(H)$ is normal in $G$.
(c) Show by an example that $C_G(H)$ need not be normal when $H$ is not.

<details>
<summary>Solution</summary>

(a) An element $h$ lies in $H \cap C_G(H)$ exactly when $h \in H$ and $h$ commutes with every element of $H$, which is the definition of $h \in Z(H)$.

(b) Let $g \in G$. By [[grp.cosets.centraliser-of-conjugate]] for the subset $H$, $g\, C_G(H)\, g^{-1} = C_G(g H g^{-1})$, and $g H g^{-1} = H$ because $H$ is normal. So $g\, C_G(H)\, g^{-1} = C_G(H)$ for every $g$, which is normality ([[grp.cosets.normal-subgroup]]).

(c) $G = S_3$ and $H = \lbrace e, (1\,2) \rbrace$. Then $C_{S_3}(H) = C_{S_3}((1\,2)) = H$, which is not normal ([[grp.cosets.false-centraliser-is-normal]]).

Part (a) with $H = G$ reads $Z(G) = G \cap C_G(G)$, the definition. Part (b) with $H = G$ gives again that $Z(G)$ is normal.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]], in (b).

**Where else.** Part (b) is the case $N_G(H) = G$ of [[grp.cosets.centraliser-normal-in-normaliser]], in the next lesson but one. Part (a) is the first step of [[grp.homs.n-over-c]], and the subgroups with $C_G(H) \subseteq H$ are the self-centralising subgroups used in [[tech.take-a-self-centralising-normal-subgroup]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Let $n \ge 3$ and $D_n = \lbrace r^k, r^k s : 0 \le k < n \rbrace$, with $r$ of order $n$, $s^2 = e$ and $s r^k = r^{-k} s$.

(a) Find the centraliser of every element of $D_n$.
(b) Use (a) to find the size of every conjugacy class.
(c) Find the number of conjugacy classes, guess a formula in $n$, and prove it.
(d) Count the ordered pairs $(x, y)$ of elements of $D_n$ with $xy = yx$, and compare with (c).

<details>
<summary>Solution</summary>

(a) *Rotations.* $r^k$ commutes with every rotation. It commutes with $r^j s$ exactly when $r^k r^j s = r^j s r^k = r^{j-k} s$, that is when $r^{2k} = e$, that is when $n$ divides $2k$. So $C(r^k) = D_n$ when $n \mid 2k$ (that is $k = 0$, or $k = n/2$ with $n$ even), and otherwise $C(r^k) = R = \lbrace e, r, \dots, r^{n-1} \rbrace$.

*Reflections.* By the rotation case, $r^k s$ commutes with $r^j$ exactly when $n \mid 2j$. It commutes with $r^j s$ exactly when $r^k s r^j s = r^j s r^k s$, that is $r^{k-j} = r^{j-k}$, that is when $n \mid 2(k - j)$. For $n$ odd, $n \mid 2m$ forces $n \mid m$, so $C(r^k s) = \lbrace e, r^k s \rbrace$. For $n$ even, the solutions are $j = 0, n/2$ and $j = k, k + n/2$ (taken modulo $n$), so $C(r^k s) = \lbrace e, r^{n/2}, r^k s, r^{k + n/2} s \rbrace$.

(b) By [[grp.cosets.class-size-is-index]]: central elements have classes of size $1$; other rotations have $|C| = n$ and class size $2$ (the class of $r^k$ is $\lbrace r^k, r^{-k} \rbrace$); reflections have class size $2n/2 = n$ for $n$ odd and $2n/4 = n/2$ for $n$ even.

(c) The table of small cases: $n = 3, 4, 5, 6$ give $3, 5, 4, 6$ classes. *Conjecture:* $(n + 3)/2$ classes for $n$ odd and $(n + 6)/2$ for $n$ even. *Proof.* A conjugate of a reflection is a reflection, by the formulas $r^j (r^k s) r^{-j} = r^{k+2j} s$ and $(r^j s)(r^k s)(r^j s)^{-1} = r^{2j - k} s$, and a conjugate of a rotation is a rotation, so the classes of reflections cover the $n$ reflections and the classes of rotations cover the $n$ rotations. For $n$ odd: $\lbrace e \rbrace$, then $(n - 1)/2$ classes $\lbrace r^k, r^{-k} \rbrace$, then the $n$ reflections in classes of size $n$, which is one class: $1 + (n-1)/2 + 1 = (n+3)/2$. For $n$ even: $\lbrace e \rbrace$ and $\lbrace r^{n/2} \rbrace$, then $(n - 2)/2$ classes $\lbrace r^k, r^{-k} \rbrace$, then the $n$ reflections in classes of size $n/2$, which is two classes: $2 + (n-2)/2 + 2 = (n+6)/2$.

(d) The number of pairs is $\sum_x |C(x)|$. For $n$ odd: $2n + (n - 1) n + n \cdot 2 = n^2 + 3n = 2n \cdot \frac{n+3}{2}$. For $n$ even: $2 \cdot 2n + (n - 2) n + n \cdot 4 = n^2 + 6n = 2n \cdot \frac{n+6}{2}$. In both cases the number of commuting pairs is $|D_n|$ times the number of classes. Exercise 17 proves that this holds in every finite group.

*What else a reader might find.* For $n$ even the two classes of reflections are the reflections through two opposite vertices and those through the midpoints of two opposite sides, as for $D_4$ in [[grp.cosets.eg-classes-of-small-groups]]. The proportion of commuting pairs, $(n+3)/(4n)$ or $(n+6)/(4n)$, tends to $1/4$ as $n$ grows, and is largest, $5/8$, for $n = 4$. The script checks (a) to (d) for $3 \le n \le 20$; these are instances.

**Techniques.** [[tech.act-by-conjugation-on-elements]].

**Where else.** The conjugation formulas are those of [[grp.cosets.eg-classes-of-dn]], and [[x.grp.cosets.conjugation.02]] finds the classes directly from them, without centralisers. The value $5/8$ is the bound of [[grp.cosets.commuting-probability]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.17 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 17.** Let $G$ be a finite group with $k$ conjugacy classes. Prove that the number of ordered pairs $(x, y) \in G \times G$ with $xy = yx$ is $k\,|G|$. Use this to count the commuting pairs in $S_3$, $A_4$ and $S_4$.

<details>
<summary>Solution</summary>

Let $P = \lbrace (x, y) : xy = yx \rbrace$. For a fixed $x$, the pairs $(x, y)$ in $P$ are those with $y \in C_G(x)$, so

$$|P| = \sum_{x \in G} |C_G(x)| .$$

Group the terms by conjugacy class. If $x$ lies in the class $K$, then $|C_G(x)| = |G| / |K|$ by [[grp.cosets.class-size-is-index]]. The class $K$ has $|K|$ elements, each contributing $|G| / |K|$, so the class contributes $|G|$ in total. The classes partition $G$ ([[grp.cosets.conjugate]]), so $|P| = k\,|G|$. $\blacksquare$

*The counts.* $S_3$ has $3$ classes ([[grp.cosets.eg-classes-of-small-groups]]): $3 \cdot 6 = 18$. $A_4$ has $4$ classes (same example): $4 \cdot 12 = 48$. $S_4$ has $5$ classes, one for each cycle type $e$, $(1\,2)$, $(1\,2)(3\,4)$, $(1\,2\,3)$, $(1\,2\,3\,4)$ ([[grp.permutations.conjugacy-is-cycle-type]]): $5 \cdot 24 = 120$.

**Techniques.** [[tech.count-two-ways]].

**Where else.** The same double count for a general action is [[grp.actions.orbit-counting]]: for $G$ acting on itself by conjugation, the number of points fixed by $y$ is $|C_G(y)|$, and the number of orbits is $k$. Dividing by $|G|^2$ gives the probability that two elements commute, bounded in [[grp.cosets.commuting-probability]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.18 form=prove marking=judged level=3 check=attacked -->
**Exercise 18.** Let $p$ be a prime and $G$ a group of order $p^n$ with $n \ge 1$. Prove that $Z(G) \ne \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

The conjugacy classes partition $G$ ([[grp.cosets.conjugate]]). The size of each class is $[G : C_G(x)]$, a divisor of $p^n$ ([[grp.cosets.class-size-is-index]]), so it is a power of $p$: $1$ or a multiple of $p$. A class has size $1$ exactly when its element is central ([[grp.cosets.class-of-central-element]]). So, adding the sizes,

$$p^n = |Z(G)| + (\text{a sum of multiples of } p).$$

Hence $p$ divides $|Z(G)|$. Since $e \in Z(G)$, $|Z(G)| \ge 1$, and a positive multiple of $p$ is at least $p$. So $Z(G)$ has at least $p$ elements. $\blacksquare$

The script checks this for $D_4$, $Q_8$, the group of Exercise 3 over the fields with $2$ and $3$ elements, and $D_4 \times C_2$; these are instances.

**Techniques.** [[tech.act-by-conjugation-on-elements]], [[tech.orbit-sizes-divide-the-order]].

**Where else.** This is [[grp.pgroups.centre-nontrivial]], and the sum written above is the class equation [[grp.actions.class-equation]]. The same count with any action of a $p$-group gives [[grp.actions.fixed-point-congruence]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.19 form=prove marking=judged level=2 check=attacked -->
**Exercise 19.** Prove that $Z(S_n) = \lbrace e \rbrace$ for every $n \ge 3$. What happens for $n = 1$ and $n = 2$?

<details>
<summary>Solution</summary>

Let $\sigma \in Z(S_n)$, and let $a \ne b$ be points. The conjugate of the transposition $(a\,b)$ by $\sigma$ is the transposition $(\sigma(a)\ \sigma(b))$: it sends $\sigma(a)$ to $\sigma(b)$, since $\sigma (a\,b) \sigma^{-1} (\sigma(a)) = \sigma(b)$, sends $\sigma(b)$ to $\sigma(a)$ in the same way, and fixes every other point $\sigma(c)$, since $(a\,b)$ fixes $c$. As $\sigma$ is central, $(\sigma(a)\ \sigma(b)) = (a\,b)$, so $\sigma$ carries the set with elements $a, b$ to itself.

Now fix a point $a$. Since $n \ge 3$ there are two further points $b \ne c$, both different from $a$. Then $\sigma(a)$ lies in the set with elements $a, b$ and in the set with elements $a, c$; their only common element is $a$. So $\sigma(a) = a$ for every $a$, and $\sigma = e$. Conversely $e$ is central.

For $n = 1$ and $n = 2$ the group has one or two elements, so it is abelian and equals its centre. The proof breaks for $n = 2$ exactly where it needs the third point $c$.

**Techniques.** [[tech.conjugate-by-relabelling]].

**Where else.** This is [[grp.permutations.centre-of-sn]]. Since $S_n$ is generated by the transpositions, the same argument is an instance of testing the centre on generators; the conjugation rule is the one of [[grp.cosets.pair-square-reflection-and-relabelled-cycle]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.20 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 20.** (a) Find a group of the smallest possible order that has two maximal abelian subgroups of different orders, and say why no smaller group will do. (b) Find all maximal abelian subgroups of $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) $S_3$, of order $6$: the subgroups $\lbrace e, (1\,2) \rbrace$ (order $2$) and $A_3$ (order $3$) are both maximal abelian. (b) $\lbrace \pm 1, \pm i \rbrace$, $\lbrace \pm 1, \pm j \rbrace$ and $\lbrace \pm 1, \pm k \rbrace$, all of order $4$.

(a) $C_{S_3}((1\,2)) = \lbrace e, (1\,2) \rbrace$ and $C_{S_3}((1\,2\,3)) = A_3$ ([[grp.cosets.eg-centres-of-small-groups]]). By part 2 of [[grp.cosets.centraliser]], the centraliser of the subgroup $\langle (1\,2) \rangle$ is $C_{S_3}((1\,2)) = \langle (1\,2) \rangle$, and that of $A_3 = \langle (1\,2\,3) \rangle$ is $A_3$. Both are abelian and equal to their centralisers, so both are maximal abelian by [[grp.cosets.maximal-abelian-self-centralising]].

*No smaller group.* In an abelian group $G$ every subgroup lies in the abelian subgroup $G$, so $G$ is the only maximal abelian subgroup. Every group of order at most $5$ is abelian ([[grp.zoo.smallest-nonabelian-group]]).

(b) $C_{Q_8}(\pm u) = \lbrace \pm 1, \pm u \rbrace$ for $u = i, j, k$ ([[grp.cosets.eg-centralisers-in-s3-d4-q8]]). Each of these three subgroups is cyclic, generated by $u$, and is its own centraliser, so it is maximal abelian. There are no others: an abelian subgroup containing an element $x \ne \pm 1$ lies in $C_{Q_8}(x)$, which is one of the three, and an abelian subgroup inside $\lbrace \pm 1 \rbrace$ lies in all three.

In $S_4$ the subgroups $\langle (1\,2\,3) \rangle$ of order $3$ and $\langle (1\,2\,3\,4) \rangle$ of order $4$ are both their own centralisers, a larger example of the same thing.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** Maximal abelian subgroups of the same order are not all conjugate in general: in $D_4$, $R$ and $V_1$ have order $4$ and are not isomorphic ([[grp.cosets.eg-maximal-abelian-subgroups-of-d4]]). Over the field with $3$ elements, the three centralisers found in Exercise 5 are maximal abelian subgroups of $GL_2$ of orders $4$, $6$ and $8$; compare [[grp.linear.tori-of-gl2]].

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.21 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 21.** Find $C_{S_4}((1\,2\,3))$ and $C_{S_5}((1\,2\,3))$. Is either of them cyclic?

<details>
<summary>Solution</summary>

**Answer.** $C_{S_4}((1\,2\,3)) = \langle (1\,2\,3) \rangle$, of order $3$. $C_{S_5}((1\,2\,3)) = \langle (1\,2\,3)(4\,5) \rangle = \lbrace \sigma \tau : \sigma \in \langle (1\,2\,3) \rangle,\ \tau \in \langle (4\,5) \rangle \rbrace$, of order $6$. Both are cyclic.

By cycle type ([[grp.permutations.conjugacy-is-cycle-type]]), the class of $(1\,2\,3)$ in $S_n$ is the set of all 3-cycles. In $S_4$ there are $4 \cdot 2 = 8$: choose the fixed point, then one of two cyclic orders of the other three. In $S_5$ there are $10 \cdot 2 = 20$: choose the three points, then one of two cyclic orders. By [[grp.cosets.class-size-is-index]] the centralisers have orders $24/8 = 3$ and $120/20 = 6$.

In $S_4$, $\langle (1\,2\,3) \rangle$ lies in the centraliser and has order $3$, so it is the centraliser.

In $S_5$, $(1\,2\,3)$ and $(4\,5)$ commute because they move disjoint sets of points, so $(4\,5)$ lies in the centraliser along with the powers of $(1\,2\,3)$. The element $g = (1\,2\,3)(4\,5)$ also lies in it, and has order $6$, the least common multiple of $3$ and $2$. So $\langle g \rangle$ has order $6$ and lies in the centraliser, which has order $6$: they are equal. The six elements $\sigma \tau$ listed in the answer are the powers of $g$.

**Techniques.** [[tech.conjugate-by-relabelling]], [[tech.compare-sizes-to-force-equality]].

**Where else.** Exercise 1(a) and [[grp.cosets.false-centraliser-is-abelian]] use the same squeeze. In $A_5$ the centraliser of $(1\,2\,3)$ is $C_{S_5}((1\,2\,3)) \cap A_5 = \langle (1\,2\,3) \rangle$, since $(4\,5)$ is odd; so the class of $(1\,2\,3)$ in $A_5$ has $60/3 = 20$ elements and does not split, which is the case of [[grp.permutations.class-splitting-in-an]] that [[x.grp.cosets.index-two.17]] treats.

</details>

<!-- unit: kind=exercise id=x.grp.cosets.centre-and-centralisers.22 form=prove marking=judged level=4 check=attacked -->
**Exercise 22.** Let $p$ be a prime and let $G$ be a non-abelian group of order $p^3$.

(a) Find $|Z(G)|$.
(b) Find $|C_G(x)|$ for every $x \notin Z(G)$.
(c) Find the number of conjugacy classes of $G$, and check it against $D_4$ and $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) $p$. (b) $p^2$. (c) $p^2 + p - 1$; for $p = 2$ this is $5$, the number of classes of $D_4$ and of $Q_8$.

(a) By Exercise 18, $Z(G) \ne \lbrace e \rbrace$. Since $G$ is not abelian, $Z(G) \ne G$. By Lagrange's theorem $|Z(G)|$ divides $p^3$, so it is $p$ or $p^2$. If it were $p^2$, the index $[G : Z(G)]$ would be the prime $p$, which Exercise 14 rules out. So $|Z(G)| = p$.

(b) Let $x \notin Z(G)$. By [[grp.cosets.centraliser-sandwich]], $Z(G) \subsetneq C_G(x) \subsetneq G$, so $p < |C_G(x)| < p^3$, and $|C_G(x)|$ divides $p^3$. Hence $|C_G(x)| = p^2$.

(c) The $p$ central elements form $p$ classes of size $1$. Every other element has a class of size $p^3 / p^2 = p$ by [[grp.cosets.class-size-is-index]]. The remaining $p^3 - p$ elements therefore fall into $(p^3 - p)/p = p^2 - 1$ classes. In total, $p + p^2 - 1$ classes. For $p = 2$: $5$, matching [[grp.cosets.eg-classes-of-small-groups]] for $D_4$ and $Q_8$. For $p = 3$ the group of Exercise 3 over the field with three elements has $11$ classes, which the script confirms.

By Exercise 17, the probability that two elements of such a group commute is $(p^2 + p - 1)/p^3$, which is $5/8$ for $p = 2$.

**Techniques.** [[tech.act-by-conjugation-on-elements]].

**Where else.** The groups of order $p^3$ are classified in [[grp.pgroups.order-p-cubed]]; this exercise is the first step. The central quotient $G/Z(G)$ has order $p^2$ and is not cyclic, as [[grp.cosets.quotient-by-centre-cyclic]] requires, so it is a product of two cyclic groups of order $p$ ([[grp.pgroups.order-p-squared]]).

</details>

## Techniques in this lesson

**[[tech.check-on-generators]]: show that the elements with a property form a subgroup, then test the property on generators.** Used in Proof A of part 2 of [[grp.cosets.centraliser]] (the elements commuting with $g$ form the subgroup $C_G(g)$, so it contains $\langle S \rangle$ once it contains $S$), in both proofs of [[grp.cosets.centre-from-generators]], in the proof of [[grp.cosets.maximal-abelian-self-centralising]] (the subgroup generated by $A$ and $y$ is abelian because its generators commute), in [[grp.cosets.eg-centres-of-small-groups]] and [[grp.cosets.eg-centre-of-dn]], and in Exercise 9 (a subgroup containing $x$ contains $x^k$). Where else: [[grp.cosets.normality-on-generators]]; a homomorphism is determined by the images of generators ([[tech.pin-down-a-map-by-generator-images]]).

**[[tech.fibres-are-cosets]] and [[tech.turn-coset-equality-into-membership]]: the elements conjugating $x$ to a given element form a coset of $C_G(x)$.** Used in Proof A of [[grp.cosets.class-size-is-index]] and in Exercise 13, which puts that proof in order: $g x g^{-1} = h x h^{-1}$ is rewritten as $h^{-1} g \in C_G(x)$, which is $gC_G(x) = hC_G(x)$. Where else: [[grp.actions.orbit-stabiliser]]; [[grp.cosets.conjugates-of-subgroup-count]], with the normaliser in place of the centraliser; [[grp.homs.first-isomorphism]], with the kernel.

**[[tech.act-by-conjugation-on-elements]]: let $G$ act on itself by conjugation, with the classes as orbits and the centralisers as stabilisers.** Used in Proof B of [[grp.cosets.class-size-is-index]], and in Exercises 10(b), 16, 18 and 22, where a class size is read as the index of a centraliser and turned into information. Where else: [[grp.actions.class-equation]]; [[grp.pgroups.centre-nontrivial]]; [[x.grp.actions.orbit-stabiliser.13]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a statement across conjugation.** Used in the proof of [[grp.cosets.centraliser-of-conjugate]] (conjugation carries commuting pairs to commuting pairs), in Exercise 10(a) (it carries an element of order $2$ to one) and in Exercise 15(b) (it carries the centraliser of $H$ to the centraliser of $g H g^{-1}$). Where else: [[grp.cosets.conjugate-subgroup]]; [[grp.actions.stabilisers-conjugate]].

**[[tech.measure-the-failure-with-a-subgroup]]: define the object that records how far a property fails.** The centre measures how far $G$ is from abelian ($Z(G) = G$ exactly when $G$ is abelian, and [[grp.cosets.centraliser-sandwich]] shows how it sits inside every centraliser), and $C_G(x)$ measures how far $x$ is from central. This move is made by the definitions in the Statements section, not by any exercise solution. Where else: [[grp.cosets.normaliser]] and [[grp.cosets.core]] for normality; the derived subgroup [[grp.solvable.derived-subgroup]] for commutativity, from the other side.

**[[tech.count-two-ways]]: count one finite set in two ways.** Used in Exercise 17 (commuting pairs, by the first coordinate and then class by class). Where else: [[grp.actions.orbit-counting]]; [[grp.cosets.product-formula]].

**[[tech.orbit-sizes-divide-the-order]]: the set is a sum of divisors of $|G|$.** Used in Exercise 18 (the class sizes of a group of order $p^n$ are powers of $p$, so the number of central elements is a multiple of $p$). Where else: [[grp.actions.fixed-point-congruence]]; [[x.grp.actions.orbit-stabiliser.04]].

**[[tech.search-the-small-groups-first]]: test a statement on $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$ in turn.** Used for the witnesses of the false statements, and in Exercises 7 and 20. Where else: [[grp.cosets.false-every-subgroup-normal]]; [[grp.actions.false-same-orbit-same-stabiliser]].

**[[tech.test-against-infinite-groups]]: check whether a statement survives in an infinite group.** Used in Exercise 9(c), where $\mathbb{Z} \times S_3$ shows that the coprimality statement needs an element of finite order. Where else: [[grp.cosets.eg-affine-group-of-q]]; [[grp.zoo.counterexamples]].

**[[tech.bezout-on-exponents]]: when $k$ is coprime to the order of $x$, $x$ is a power of $x^k$.** Used in Exercises 8(d) and 9(b). Where else: [[grp.foundations.order-of-power]]; [[grp.foundations.commuting-coprime-orders]].

**[[tech.conjugate-by-relabelling]]: conjugate a cycle by applying the permutation to its entries.** Used in Exercise 2 (the conjugates of $(1\,2)(3\,4)$ in $A_4$, and the fixed point of a conjugate of a 3-cycle), in Exercise 19 (a central permutation must fix every pair of points) and in Exercise 21, through the count of a class by cycle type. Where else: [[grp.cosets.pair-square-reflection-and-relabelled-cycle]]; [[grp.permutations.conjugacy-is-cycle-type]].

**[[tech.compare-sizes-to-force-equality]]: prove an inclusion between finite sets of the same size.** Used in Exercises 1 and 21: a known subgroup inside a centraliser whose order the class size gives; in [[grp.cosets.false-centraliser-is-abelian]], where the eight listed permutations are all of $C_{S_4}((1\,2)(3\,4))$ by the same count; and in Exercise 2, where twelve distinct products fill $A_4$. Where else: [[grp.cosets.index-two-normal]]; [[grp.products.internal-direct-product]].

Exercises 3, 4, 5, 6, 11, 12 and 14 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the results use.** Only the subgroup test, the description of a generated subgroup, conjugation ([[grp.cosets.conjugate]], [[grp.cosets.conjugation-preserves-structure]]) and the basic facts about cosets and indices ([[grp.cosets.coset-equality]], [[grp.cosets.index]], [[grp.cosets.lagrange]]). The normality of the centre is part 2 of [[grp.cosets.abelian-all-normal]], restated with its proof.
- **What they specialise.** A centraliser is a stabiliser and a conjugacy class is an orbit, for the action of $G$ on itself by conjugation. So [[grp.cosets.class-size-is-index]] is [[grp.actions.orbit-stabiliser]] for that action, [[grp.cosets.centraliser-of-conjugate]] is [[grp.actions.stabilisers-conjugate]], and Proof B of the proposition on centralisers is the proof that a stabiliser is a subgroup ([[grp.actions.stabiliser]]).
- **What uses them.** The next lesson, on the quotient by the centre ([[grp.cosets.quotient-by-centre-cyclic]], [[grp.cosets.central-quotient-not-prime]], [[grp.cosets.commuting-probability]]), uses the sandwich and the class sizes throughout; Exercises 14 and 17 meet two of its results early. The lesson after that compares centralisers with normalisers ([[grp.cosets.centraliser-normal-in-normaliser]]). Beyond the cluster: the class equation ([[grp.actions.class-equation]]), the non-trivial centre of a $p$-group ([[grp.pgroups.centre-nontrivial]], Exercise 18), the embedding of $N_G(H)/C_G(H)$ in the automorphisms of $H$ ([[grp.homs.n-over-c]]) and the upper central series ([[grp.nilpotent.central-series]]).
- **Same idea.** The test on generators is the same idea as [[grp.cosets.normality-on-generators]]: show that the elements with a property form a subgroup, then check the generators.
- **Easily confused with.** A centraliser need not be normal or abelian; an abelian normal subgroup need not be central; the centre of a subgroup need not lie in the centre; the centre of a quotient can be larger than the image of the centre. Each is a false statement above with a witness. The centraliser $C_G(H)$ is also easily confused with the normaliser $N_G(H)$ of the lesson after next: $C_G(H) \subseteq N_G(H)$, with equality in general false (for $H = A_3$ in $S_3$, $C = A_3$ and $N = S_3$).
- No connection was looked for outside group theory beyond the matrix examples, which are linear algebra: the centraliser of a matrix is the set of invertible matrices commuting with it, and for a $2 \times 2$ matrix that is not scalar it consists of the invertible polynomials in that matrix ([[grp.linear.tori-of-gl2]]).

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text of the lesson, read every unit and re-derived the proofs and solutions, checking the list of $C_{S_4}((1\,2)(3\,4))$ by brute force. It found no error of mathematics and raised eleven objections: three gaps, three unclear passages and five nits. Each was re-derived before it was accepted. All eleven are fixed; none is open. Every unit is now marked `attacked`.

1. *gap*, x.grp.cosets.centre-and-centralisers.02. The solution got $|C(x)|$ from the class size by [[grp.cosets.class-size-is-index]] and then "checked" $|\operatorname{Cl}(x)| \cdot |C(x)| = 12$, which is the theorem it had used; the class sizes were taken from a cited example. **fixed:** the statement now asks for $C(x)$ and $\operatorname{Cl}(x)$ each without using the other (level raised from 1 to 2), and the solution finds both from the permutations. For a 3-cycle $x$ fixing $d$, an element commuting with $x$ must fix $d$, so $C(x) = \langle x \rangle$; the twelve products $v x^j$ ($v \in V$) fill $A_4$, so the class is $\lbrace v x v^{-1} \rbrace$, four 3-cycles with four different fixed points. For $x \in V$, $x \ne e$, a 3-cycle in $C(x)$ would put $x$ in $\langle y \rangle$, so $C(x) = V$; conjugation preserves orders, and two explicit conjugations give the class $V \setminus \lbrace e \rbrace$. The attacker's route for 3-cycles used "an abelian group of order $6$ is cyclic", which the lesson does not assume, so the fixed-point argument replaces it. The *Techniques* and *Where else* of Exercise 2, the *Where else* of Exercise 21 and the Techniques section are updated to match. The script asserts every new claim.
2. *gap*, grp.cosets.false-centraliser-is-abelian. The witness listed the eight elements of $C_{S_4}((1\,2)(3\,4))$ without showing that they commute with $x$. **fixed:** the reason for each is given (the two disjoint factors; the abelian four-group; $(1\,3\,2\,4)^2 = x$ and its inverse), and the count then gives equality. The script asserts each reason.
3. *gap*, grp.cosets.eg-maximal-abelian-subgroups-of-d4. "There are no others" did not treat an abelian subgroup inside the centre, and did not use maximality to get equality with a centraliser. **fixed:** the argument now takes a maximal abelian $M$: if $M \subseteq Z(D_4)$ it lies properly in $R$, which is impossible; otherwise $M \subseteq C(x)$ for some non-central $x$, $C(x)$ is one of $R, V_1, V_2$ and abelian, and maximality gives $M = C(x)$. The script asserts $Z(D_4) \subsetneq R$ and that each such $C(x)$ is one of the three.
4. *unclear*, grp.cosets.pair-d4-commuting-with-r-and-with-s. The body never said that permutations compose right to left, and several products depend on it. **fixed:** a sentence after the list of the eight permutations states the convention, with $rs$ worked on one point.
5. *unclear*, x.grp.cosets.centre-and-centralisers.06. The blank has several correct fillings, but the solution gave one as "the" answer. **fixed:** the solution states the rule for marking (any equation that follows from $zg = gz$ by multiplying by $z^{-1}$ and gives the next line by one more multiplication or by simplifying, with matching reasons), and gives three accepted answers, $z^{-1}(zg)z^{-1} = z^{-1}(gz)z^{-1}$, $g = z^{-1} g z$ and $z g z^{-1} = g$, each with the reasons for the two steps.
6. *unclear*, grp.cosets.centraliser. "In particular $C_G(H) = \bigcap_{h \in H} C_G(h)$" was the definition, not a consequence of part 2. **fixed:** the corollary now reads: if $H = \langle S \rangle$ then $C_G(H) = \bigcap_{s \in S} C_G(s)$, so it is enough to centralise a generating set; the last sentence of Proof A, part 2, now derives it.
7. *nit*, grp.cosets.maximal-abelian-self-centralising. Part 2 assumed $A$ abelian, which $C_G(A) = A$ already gives by part 1. **fixed:** part 2 is stated for every subgroup, with "abelian" written into the definition of a maximal abelian subgroup; the proof of the backward direction opens with part 1, the forward direction notes that a maximal abelian subgroup is abelian by definition, and *Packaging* matches.
8. *nit*, x.grp.cosets.centre-and-centralisers.09. *Where else* called the step "a subgroup containing $x$ contains its powers" part 2 of [[grp.cosets.centraliser]]; that step is closure. **fixed:** *Where else* now says that (a) is, equivalently, part 2 with $S = \lbrace x \rbrace$: $C_G(x) = C_G(\langle x \rangle) \subseteq C_G(x^k)$.
9. *nit*, grp.cosets.false-centre-of-quotient. The second witness cited [[grp.cosets.eg-quotients-by-centre-d4-q8]] (in the previous lesson), which is not in `assumes`. **fixed:** $D_4/N$ has order $4$, so it is abelian by [[grp.zoo.smallest-nonabelian-group]]; that entry's reason in `assumes` now names this use.
10. *nit*, front matter `assumes`. Several uses were not covered. **fixed:** [[grp.cosets.eg-classes-of-small-groups]] is added (Exercise 1(a), and the class counts in Exercises 17 and 22); the reason for [[grp.cosets.conjugate]] names Exercise 1; the reason for [[grp.permutations.conjugacy-is-cycle-type]] names the false statement on abelian centralisers and, after fix 1, the conjugations in Exercise 2; the reason for [[grp.cosets.conjugation-preserves-structure]] names part 1 in the proof on centralisers of conjugates, and part 4 in Exercise 2. The fact that a normal subgroup of order $2$ is central, used in the false statement on abelian normal subgroups, is now proved there in one line, with [[x.grp.cosets.normal-subgroups.03]] kept as a pointer. After fix 1, Exercise 2 no longer uses Lagrange's theorem and now uses orders of elements, and those two reasons are corrected; the reason for Lagrange's theorem also names the example of the centres of small groups, which uses it.
11. *nit*, x.grp.cosets.centre-and-centralisers.03, .04, .05. The letter $U$ named the unitriangular group in Exercise 3 and the shear in Exercises 4 and 5. **fixed:** the group of Exercise 3 is now $\mathrm{UT}_3(F)$; the shear keeps the name $U$.

Units changed in substance in round 1, for a second attack: x.grp.cosets.centre-and-centralisers.02 (statement, level and solution rewritten); grp.cosets.eg-maximal-abelian-subgroups-of-d4 (the argument that there are no others); grp.cosets.false-centraliser-is-abelian (why the eight elements commute with $x$); grp.cosets.centraliser (the corollary in part 2) and its proof grp.cosets.centraliser.proof-subgroup-test (last sentence of part 2); grp.cosets.maximal-abelian-self-centralising (part 2 restated for every subgroup) and its proof grp.cosets.maximal-abelian-self-centralising.proof-adjoin-a-commuting-element (part 2 and *Packaging*); x.grp.cosets.centre-and-centralisers.06 (the solution and the rule for marking). Changed in wording only: grp.cosets.pair-d4-commuting-with-r-and-with-s (the convention); grp.cosets.false-centre-of-quotient (a citation); grp.cosets.false-normal-abelian-is-central (a one-line proof in place of a citation); x.grp.cosets.centre-and-centralisers.03 (the name of the group); x.grp.cosets.centre-and-centralisers.09 and .21 (*Where else*); the Techniques section (the entries for conjugating by relabelling and comparing sizes); the front matter `assumes`. No new unit ids were created. No unit is disputed.

**Attack, round 2 (2026-12-05).** A second agent read the units changed in round 1, the Techniques section and the front matter `assumes`, re-derived the proofs and solutions in that scope, and recomputed every concrete claim in it by brute force. It found no error of mathematics and confirmed that the round-1 fixes hold, apart from the leftovers below. It raised twelve objections: one gap, two unclear passages and nine nits. Each was re-derived before it was accepted. All twelve are fixed; none is open; nothing is disputed.

12. *gap*, grp.cosets.eg-maximal-abelian-subgroups-of-d4. "Abelian, as the pair showed for $s$ and $r^2$" gave no reason for $V_2$, and $C(V_1) = C(s) \cap C(r^2 s)$ was asserted without saying why the other elements of $V_1$ drop out. **fixed:** each $V_i$ is shown abelian directly ($e$ and $r^2$ are central, and the two reflections in it commute, by the products $s(r^2 s) = r^2 = (r^2 s)s$ and $(rs)(r^3 s) = r^2 = (r^3 s)(rs)$). Self-centralising now goes by the squeeze the attacker offered as a simpler route: $A \subseteq C(A)$ because $A$ is abelian, and $C(A) \subseteq C(a) = A$ by part 3 of [[grp.cosets.centraliser]] for $a = r, s, rs$. The script asserts the products and the squeeze.
13. *unclear*, x.grp.cosets.centre-and-centralisers.06. The marking rule did not admit two of its own three answers (they multiply and then simplify), and it was unclear whether an equation with its sides swapped counted. **fixed:** the blank is made unambiguous. The proof now says that the missing line comes from multiplying both sides of $zg = gz$ on the left by $z^{-1}$ and simplifying, so exactly one answer, $g = z^{-1} g z$, is expected; the rule accepts it with its sides in either order and any bracketing, and the reader gives the reasons for the simplification and for the next step.
14. *unclear*, x.grp.cosets.centre-and-centralisers.09. Part (c) had the trivial answer $k = 0$, since $C_G(x^0) = G$ for every $x$. Also $C_{S_3}(c) = A_3$ had no citation. **fixed:** (c) now asks for $k \ne 0$, and the solution says why $k = 0$ is excluded; the witness $k = 3$ is unchanged; the citation of [[grp.cosets.eg-centres-of-small-groups]] is added.
15. *nit*, x.grp.cosets.centre-and-centralisers.09. *Where else* called the inclusion $C_G(\langle x \rangle) \subseteq C_G(x^k)$ part 2 of [[grp.cosets.centraliser]]; it is part 3. **fixed:** "parts 2 and 3", with each step named.
16. *nit*, x.grp.cosets.centre-and-centralisers.02. The two classes of 3-cycles were not listed, and "the four conjugates are different" needed each conjugate to fix exactly one point. **fixed:** the answer lists both classes and notes that inverses lie in different classes; the solution says that $v x v^{-1}$ has order $3$, so it is a 3-cycle with $v(d)$ as its only fixed point, and computes the three conjugates of $(1\,2\,3)$ by $V$. The script asserts both classes, the inverses and the three conjugates.
17. *nit*, x.grp.cosets.centre-and-centralisers.03. "$F$ has $p$ elements" did not say that $p$ is prime, which the *Where else* needs. **fixed:** "the field with $p$ elements, $p$ a prime".
18. *nit*, grp.cosets.false-centraliser-is-abelian. The reason "disjoint cycles commute" did not fit $(1\,2)$, which is a factor of $x$; $V$ was called abelian without a reason; the class of $x$ had no citation. **fixed:** $(1\,2)$ commutes with itself and with the disjoint $(3\,4)$, hence with $x$; the reason $V$ is abelian is given; [[grp.permutations.conjugacy-is-cycle-type]] is cited. The script asserts the products in $V$.
19. *nit*, grp.cosets.false-normal-abelian-is-central. The normality of $A_3$ had no reason, and "a smallest witness" needed that groups of order less than $6$ are abelian. **fixed:** $A_3$ is the kernel of the sign map, of index $2$ ([[grp.permutations.alternating-group]]); [[grp.zoo.smallest-nonabelian-group]] is cited.
20. *nit*, grp.cosets.false-centre-of-quotient. The false statement did not say that $N$ is normal, and the normality of $A_3$ had no reason. **fixed:** the statement now begins "if $N$ is a normal subgroup of $G$", and the witness cites [[grp.permutations.alternating-group]] for $A_3$.
21. *nit*, grp.cosets.pair-d4-commuting-with-r-and-with-s. Case 2 got $r^2 s \in C(s)$ from closure under products, which the Prompt then asks the reader to judge. **fixed:** the case checks $s(r^2 s) = r^2 = (r^2 s)s$ directly. The script asserts it.
22. *nit*, Techniques section. (i) The entry for [[tech.compare-sizes-to-force-equality]] listed a unit of this lesson under *Where else*. (ii) The entry for [[tech.act-by-conjugation-on-elements]] said "wherever", but listed only some of the places. (iii) The entry for [[tech.check-on-generators]] omitted the example on maximal abelian subgroups of $D_4$. **fixed:** (i) the false statement on abelian centralisers moves to *Used in*, and *Where else* now names [[grp.cosets.index-two-normal]] and [[grp.products.internal-direct-product]], a listed instance in the registry; (ii) "wherever" becomes "in". **answered**, (iii): after fix 12 that example no longer tests on generators (it squeezes $C(A)$ between $A$ and $C(a)$), so the entry stays as it is.
23. *nit*, front matter `assumes`. Several reasons did not match their use. **fixed:** the reason for [[grp.foundations.generated-subgroup]] names the proof on maximal abelian subgroups; the reason for [[grp.foundations.order-of-element]] now names the facts used and the main places (the pair, Exercises 1(a), 2, 8(d), 9(b), 9(c), 10, 11 and 21), without claiming to be complete; the reason for [[grp.permutations.cycle-decomposition]] names the facts that disjoint cycles commute and that the order of a product of disjoint cycles is the lcm of their lengths; the reason for [[grp.permutations.alternating-group]] names the normality of $A_3$ and moves $A_5$ to the *Where else* of Exercise 21; the reason for [[grp.permutations.conjugacy-is-cycle-type]] names the relabellings in the example of the centres of small groups and in the false statement on normal centralisers.

Units changed in substance in round 2: grp.cosets.eg-maximal-abelian-subgroups-of-d4 (why $V_1$, $V_2$ are abelian; the squeeze for self-centralising); x.grp.cosets.centre-and-centralisers.06 (statement, answer and rule for marking); x.grp.cosets.centre-and-centralisers.09 (part (c) asks for $k \ne 0$); x.grp.cosets.centre-and-centralisers.02 (both classes of 3-cycles listed; why the four conjugates differ). Changed in wording only: grp.cosets.pair-d4-commuting-with-r-and-with-s (a direct check in place of closure); grp.cosets.false-centraliser-is-abelian, grp.cosets.false-normal-abelian-is-central and grp.cosets.false-centre-of-quotient (reasons and citations; the hypothesis that $N$ is normal written out); x.grp.cosets.centre-and-centralisers.03 ($p$ prime); the *Where else* of x.grp.cosets.centre-and-centralisers.09; the Techniques section; the front matter `assumes`. No new unit ids were created. No unit is disputed.

**Script.** `checks/centre_and_centralisers.py` is plain Python. It builds every group it uses from its elements ($S_3$, $S_4$, $S_5$, $A_4$, $D_4$ in the labelling of the pair, $D_n$ for $3 \le n \le 20$, $Q_8$, $GL_2$ and $SL_2$ over small prime fields, the unitriangular groups over the fields with $2$, $3$ and $5$ elements, and direct products), computes centralisers, centres and classes by brute force, and composes permutations right to left as the lesson does. It asserts every concrete claim of the units marked `script`: the pair (the eight permutations, both centralisers, both classes, the cosets, the intersection), the centres and centralisers in $S_3$, $D_4$ and $Q_8$, the maximal abelian subgroups of $D_4$, the witnesses of all six false statements (including every product of permutations written in them, and the reasons why the eight listed permutations commute with $(1\,2)(3\,4)$), the case analysis showing that $D_4$ has no other maximal abelian subgroups and the products and squeeze showing that $R$, $V_1$, $V_2$ are abelian and self-centralising, the direct check that $r^2 s$ commutes with $s$ in the pair, and the answers to Exercises 1, 2 (with the fixed points, the twelve products $v x^j$, the conjugates by $V$, the two classes of 3-cycles and their inverses, and the two conjugations of $(1\,2)(3\,4)$ used in the solution), 7, 8, 11, 12, 17, 20 and 21.

It also asserts instances only, which do not earn the mark `script`: the general statements on centralisers, the test on generators, class sizes, centralisers of conjugates, the sandwich and maximal abelian subgroups, each in several of the groups above; the centre of $D_n$ for $3 \le n \le 12$; the centraliser of a diagonal matrix for $n = 2$ over the fields with $3$, $5$ and $7$ elements and the linear computation for $n = 3$ over the field with $5$ elements; Exercises 3, 4 and 5 over small prime fields, including the count $16$ over the field with $5$ elements; Exercise 9 in six finite groups, with the witness of part (c) modelled in $C_{12} \times S_3$; Exercise 10 in $Q_8$, $S_3$ and $C_3 \times S_3$; Exercise 16 for $3 \le n \le 20$; Exercise 18 in five groups of prime power order; Exercise 19 for $n = 3, 4, 5$; and Exercise 22 for $D_4$, $Q_8$ and the unitriangular group over the field with three elements.

**Not checked by the script.** The proofs, the solutions of Exercises 6, 13, 14 and 15, and every claim about all groups, all fields or all $n$.

**Independent mathematics review, 10 December 2026.** SageMath independently checked centralisers, conjugacy class sizes and the characterisation of maximal abelian subgroups in seven finite groups. The lesson’s computation script passed.
