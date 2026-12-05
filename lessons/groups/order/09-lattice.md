---
id: lesson.grp.order.lattice
title: Lattices, as orders and as algebras, and complete lattices
cluster: grp.order
state: draft
assumes:
  - id: grp.order.poset
    reason: A lattice is defined as a poset; the proofs of the dual halves of each statement pass to the dual order, and the induced order on a subset is used for sublattices and for the fixed points of a map.
  - id: grp.order.supremum
    reason: Every definition here is made from upper and lower bounds, suprema and infima, and the notation S <= T and S <= u; the proofs use that a subset has at most one supremum and one infimum.
  - id: grp.order.extremal-elements
    reason: The theorem on complete lattices and Exercise 3 identify the supremum of the empty set and the infimum of the whole poset with least and greatest elements.
  - id: grp.order.maximal-and-greatest
    reason: The proof of statement 3 on complete lattices and the solution of Exercise 3 use that a poset has at most one least and at most one greatest element.
  - id: grp.order.false-supremum-independent-of-ambient
    reason: Its last paragraph (a supremum taken in P that lies in a subposet Q is also the supremum in Q) is used in the proof of statement 1 on sublattices, in Proof A of the fixed-point theorem and in Exercise 2.
  - id: grp.order.false-bounded-pairs-have-suprema
    reason: The examples on finite divisor sets and on N with two elements on top compare their failures with its four-element poset, and the solution of Exercise 16(a) uses that in this poset two elements have two minimal upper bounds and no supremum.
  - id: grp.order.eg-two-divisor-sets
    reason: The solution of Exercise 3 quotes that 4 and 9 are both maximal in {1, 2, 3, 4, 9} under divisibility, so that this poset has no greatest element.
  - id: grp.order.chain-conditions
    reason: Case 1 of Proof B of the fixed-point theorem extends to infinite lattices with the ascending chain condition (for the least fixed point) and with the descending chain condition (for the greatest); the remark closing Proof B shows that under the ascending chain condition every order-preserving map preserves suprema of increasing sequences, and the second example after Proof B is a chain with the ascending chain condition.
  - id: grp.order.order-preserving-map
    reason: The fixed-point theorem is about order-preserving maps, and statement 2 on homomorphisms says that a meet-preserving map is one.
  - id: grp.order.order-isomorphism
    reason: The proof of statement 4 on homomorphisms uses criterion (c), that an order-preserving bijection with an order-preserving inverse is an order isomorphism.
  - id: grp.order.isomorphism-invariants
    reason: The proof of statement 4 on homomorphisms uses that an order isomorphism carries infima to infima and suprema to suprema.
  - id: grp.order.eg-number-orders
    reason: The examples on divisibility and Exercises 2 and 3 use that divisibility is a partial order on N with least element 1 and greatest element 0, and that in it the infimum and supremum of any two numbers, 0 included, are their gcd and lcm in the divisibility order.
  - id: grp.order.disjoint-and-ordinal-sum
    reason: The example of N with two elements on top is an ordinal sum, and the solution of Exercise 2 describes (N, |) as one.
  - id: grp.order.maps-induced-on-subgroups
    reason: The solution of Exercise 11 uses that the image and preimage maps of a homomorphism are order-preserving maps between subgroup posets.
  - id: grp.order.subgroups-of-cyclic-as-divisors
    reason: The solutions of Exercises 11 and 16 identify the subgroups of a cyclic group of order n with the divisors of n.
  - id: grp.order.eg-maximal-subgroups-of-z
    reason: The solution of Exercise 14(b) quotes that the maximal subgroups of Z are the pZ.
  - id: grp.foundations.subgroup
    reason: Most examples order the subgroups of a group by inclusion and use that an intersection of subgroups is a subgroup.
  - id: grp.foundations.generated-subgroup
    reason: The pair, the example on (N, |), Exercises 1, 6 and 15 and the false statements on subgroups compute joins of subgroups as generated subgroups, the smallest subgroups containing a set.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The example that (N, |) is a complete lattice and the solution of Exercise 14(b) use that every subgroup of Z is dZ for exactly one d in N.
  - id: grp.foundations.order-of-power
    reason: The solution of Exercise 14(a) uses that a cyclic group of order n has an element of order p for each prime p dividing n.
  - id: grp.cosets.lagrange
    reason: The pair and the solutions of Exercises 6(b) and 14(a) use that the order of a subgroup of a finite group divides the order of the group.
  - id: grp.cosets.product-formula
    reason: The false statement on complements and the solution of Exercise 15 count HK as |H||K|/|H cap K|.
  - id: grp.products.complement
    reason: The false statement on complements and the solution of Exercise 15 compare complements in Sub(G) with complements in the sense of groups, subgroups K with H cap K = {e} and HK = G.
  - id: grp.solvable.derived-subgroup
    reason: Exercise 12 is about the map sending a subgroup to its derived subgroup, and its solution uses that the derived subgroup of H lies in H.
  - id: grp.zoo.s3
    reason: The pair, the example on abelian subgroups, the false statement on complements and Exercises 3, 6 and 15 use the list of the six subgroups of S_3.
  - id: grp.zoo.v4
    reason: The false statement on sublattices and Exercises 6, 8, 15 and 16 use the five subgroups of V_4.
  - id: grp.zoo.d4
    reason: Exercises 1 and 6 use the list of the ten subgroups of D_4.
  - id: grp.zoo.s4
    reason: The solution of Exercise 12 uses the derived series of S_4.
  - id: grp.zoo.a5
    reason: The solution of Exercise 12 uses that A_5 is simple and the list of its proper subgroups.
  - id: grp.zoo.infinite-dihedral
    reason: The false statement on finite subgroups uses two reflections of the integers that generate the infinite dihedral group.
techniques: [tech.define-the-smallest-such-object, tech.dualise-the-statement, tech.double-inclusion, tech.iterate-until-the-chain-stabilises, tech.drop-a-hypothesis, tech.read-the-hasse-diagram, tech.choose-an-extremal-object, tech.tabulate-and-guess]
connections:
  - from: grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds
    rel: same-idea-as
    to: grp.foundations.generated-subgroup
    reason: The subgroup generated by a set S is the intersection of all subgroups containing S, that is the infimum in Sub(G) of the set of upper bounds of S; this is the construction of the proof, carried out in Sub(G).
  - from: grp.order.intersection-structure
    rel: uses
    to: grp.order.complete-lattice
    reason: A family of subsets closed under intersections of subfamilies, and containing the whole set, has every infimum (the intersection, and the whole set for the empty subfamily), so statement 1 gives every supremum.
  - from: grp.order.subgroup-lattice
    rel: uses
    to: grp.order.complete-lattice
    reason: An intersection of subgroups is a subgroup, so every set of subgroups has an infimum in Sub(G) (G itself for the empty set), and statement 1 makes Sub(G) complete with the join of a family equal to the subgroup its union generates.
  - from: grp.order.modular-lattice
    rel: uses
    to: grp.order.lattice-inequalities
    reason: One inequality of the modular law, x join (y meet z) <= (x join y) meet z for x <= z, holds in every lattice by statement 3, so to prove a lattice modular only the reverse inequality has to be shown.
  - from: grp.order.knaster-tarski
    rel: contrasts-with
    to: grp.order.bourbaki-witt
    reason: Both give fixed points of maps on posets. The fixed-point theorem here asks for an order-preserving map on a complete lattice and gives a least and a greatest fixed point; the other asks for a map with x <= f(x) on a poset whose chains have suprema and gives only that a fixed point exists. Proof B here, iterating from the bottom, is the idea of the second.
  - from: grp.order.sublattice-and-homomorphism
    rel: same-idea-as
    to: grp.foundations.subgroup
    reason: A sublattice is a subset closed under the two operations, as a subgroup is a subset closed under product, inverse and identity, and a lattice homomorphism is a map preserving the operations; the example on signatures sets lattices and groups side by side as algebras.
  - from: grp.order.false-sublattice-is-subposet-lattice
    rel: illuminates
    to: grp.order.false-supremum-independent-of-ambient
    reason: The same two subgroups of V_4 witness both; here the point is that Sub(V_4) is a lattice in the order induced from the subsets of V_4 without being closed under their union.
checks:
  scripts: [checks/lattice.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "three rounds: round 1 read the whole lesson and raised 6 (2 unclear, 4 nits); round 2 read the 5 units changed in round 1, the front matter and the Connections section, and raised 8 (1 error, 1 gap, 3 unclear, 3 nits); round 3 read the 3 units changed in round 2, the front matter and the Connections section, and raised 7 (1 unclear, 6 nits); all 21 accepted and fixed; the round-3 changes are wording only and have not been attacked again"}
---

# Lattices, as orders and as algebras, and complete lattices

In the subgroups of a group, any two subgroups $H$ and $K$ have a largest subgroup inside both, $H \cap K$, and a smallest subgroup containing both, $\langle H \cup K \rangle$. Posets with this property are called lattices. They can be described by their order or by their two operations, and each description gives the other back. This lesson sets out both descriptions, the maps and substructures that go with them, the lattices in which every set of elements, not only every pair, has a supremum and an infimum, and the fixed-point theorem for such lattices.

Throughout, $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$ and $a \mid b$ means $b = ak$ for some integer $k$. For $n \ge 1$, $D(n)$ is the set of positive divisors of $n$ ordered by divisibility. For a group $G$, $\operatorname{Sub}(G)$ is the set of subgroups of $G$ ordered by inclusion, and for a set $X$, $\mathcal{P}(X)$ is the set of subsets of $X$ ordered by inclusion. As in [[grp.order.supremum]], $x \wedge y$ and $x \vee y$ are the infimum and supremum of $\lbrace x, y \rbrace$, and for a subset $S$ the infimum and supremum are written $\bigwedge S$ and $\bigvee S$.

## Two cases first

<!-- unit: kind=pair id=grp.order.pair-gcd-lcm-and-subgroups-of-s3 check=attacked,script -->
**Two posets with two operations.**

*Case 1: the divisors of $12$.* $D(12) = \lbrace 1, 2, 3, 4, 6, 12 \rbrace$. For divisors $x, y$ of $12$, the numbers $\gcd(x, y)$ and $\operatorname{lcm}(x, y)$ are again divisors of $12$: the first divides $x$, and the second divides $12$ because $12$ is a common multiple of $x$ and $y$. The greatest common divisor divides $x$ and $y$, and every common divisor of $x$ and $y$ divides it; so it is the infimum of $x$ and $y$ in $D(12)$. In the same way the least common multiple is their supremum. Three pairs are incomparable, and for them:

| Pair | Infimum, $\gcd$ | Supremum, $\operatorname{lcm}$ |
|---|---|---|
| $2, 3$ | $1$ | $6$ |
| $3, 4$ | $1$ | $12$ |
| $4, 6$ | $2$ | $12$ |

For a comparable pair $x \mid y$ the infimum is $x$ and the supremum is $y$.

*Case 2: the subgroups of $S_3$.* $S_3$ has six subgroups: $\lbrace e \rbrace$, the three subgroups of order $2$, $T_{12} = \langle (1\,2) \rangle$, $T_{13} = \langle (1\,3) \rangle$, $T_{23} = \langle (2\,3) \rangle$, the subgroup $A_3 = \langle (1\,2\,3) \rangle$ of order $3$, and $S_3$ ([[grp.zoo.s3]]). The intersection $H \cap K$ of two subgroups is a subgroup, and it is the largest subgroup inside both; the subgroup $\langle H \cup K \rangle$ they generate is the smallest subgroup containing both ([[grp.foundations.generated-subgroup]]). So these are the infimum and the supremum in $\operatorname{Sub}(S_3)$. Take two distinct subgroups $H, K$ among the four middle ones, each of prime order. Their intersection is a subgroup of $H$, so by Lagrange's theorem ([[grp.cosets.lagrange]]) it has order $1$ or $|H|$; if it were $H$, then $H \le K$, so $|H|$ divides the prime $|K|$, and $H = K$. So $H \cap K = \lbrace e \rbrace$. Let $J = \langle H \cup K \rangle$. Its order divides $6$ and is a multiple of $|H|$ and of $|K|$. If both have order $2$, $|J|$ is even and $J$ contains at least three elements, $e$ and two of order $2$, so $|J| = 6$. If one of them is $A_3$, $|J|$ is a multiple of $2$ and of $3$, so $|J| = 6$. Either way the supremum is $S_3$. So for each of the six pairs among $T_{12}, T_{13}, T_{23}, A_3$:

$$H \wedge K = H \cap K = \lbrace e \rbrace , \qquad H \vee K = \langle H \cup K \rangle = S_3 .$$

The union $T_{12} \cup T_{13} = \lbrace e, (1\,2), (1\,3) \rbrace$ is not a subgroup: $(1\,2)(1\,3) = (1\,3\,2)$ is not in it.

**Prompt.** In both cases, any two elements have an infimum and a supremum, and a rule computes them. Check in each case that $x \le y$ holds exactly when the infimum of $x$ and $y$ is $x$. What laws do the two rules obey in both cases? In which case is the supremum not made from the two elements alone?

<details>
<summary>What the two cases share</summary>

In both, the infimum and supremum of any two elements exist, so they are two operations on the set: $\gcd$ and $\operatorname{lcm}$ on $D(12)$, $\cap$ and $\langle\ \cup\ \rangle$ on $\operatorname{Sub}(S_3)$. Each operation is commutative and associative, and the two are tied together: $\gcd(x, \operatorname{lcm}(x, y)) = x$, and $H \cap \langle H \cup K \rangle = H$. The order can be read back from either operation: $x \mid y$ exactly when $\gcd(x, y) = x$, exactly when $\operatorname{lcm}(x, y) = y$; and $H \le K$ exactly when $H \cap K = H$, exactly when $\langle H \cup K \rangle = K$. So a lattice can be given by its order or by its two operations, and [[grp.order.lattice]] says the two descriptions carry the same information.

The difference is in the supremum of subgroups. In $D(12)$ the supremum of $2$ and $3$ is $6$, the same as in all of $\mathbb{N}$. In $\operatorname{Sub}(S_3)$ the supremum of $T_{12}$ and $T_{13}$ is $S_3$, with six elements, while their supremum among all subsets of $S_3$, the union, has three. The subgroups are a lattice in the order induced from the subsets of $S_3$, but they are not closed under the union, which is the supremum of the larger lattice. That is the difference between a lattice inside another and a *sublattice* ([[grp.order.sublattice-and-homomorphism]]).

</details>

## Statements

<!-- unit: kind=theorem id=grp.order.lattice check=attacked -->
**Definition and theorem (lattice, as an order and as an algebra).**

*As an order.* A *lattice* is a poset $L$ in which every two elements $x, y$ have an infimum $x \wedge y$ (their *meet*) and a supremum $x \vee y$ (their *join*). The set may be empty.

*As an algebra.* A *lattice* is a set $L$ with two binary operations $\wedge$ and $\vee$ such that for all $x, y, z \in L$:

- (L1) commutativity: $x \wedge y = y \wedge x$ and $x \vee y = y \vee x$;
- (L2) associativity: $(x \wedge y) \wedge z = x \wedge (y \wedge z)$ and $(x \vee y) \vee z = x \vee (y \vee z)$;
- (L3) absorption: $x \wedge (x \vee y) = x$ and $x \vee (x \wedge y) = x$.

**Theorem.**

1. If $(L, \le)$ is a lattice as an order, its meet and join satisfy (L1), (L2) and (L3), and for all $x, y$: $x \le y \iff x \wedge y = x \iff x \vee y = y$.
2. If $(L, \wedge, \vee)$ is a lattice as an algebra, then $x \wedge x = x$ and $x \vee x = x$ for all $x$ (idempotence), and $x \wedge y = x \iff x \vee y = y$. The relation defined by $x \le y \iff x \wedge y = x$ is a partial order on $L$, and in it $x \wedge y$ is the infimum and $x \vee y$ the supremum of $\lbrace x, y \rbrace$. So $(L, \le)$ is a lattice as an order.
3. The two passages are inverse to each other. Starting from a lattice order, passing to its meet and join, and then to the order defined by statement 2, gives the order started from. Starting from two operations satisfying (L1) to (L3), passing to the order of statement 2, and then to its meet and join, gives the operations started from.

If $L$ is a lattice, so is its dual $L^{\mathrm{op}}$ ([[grp.order.poset]]), with the same elements: an infimum in $L^{\mathrm{op}}$ is a supremum in $L$, so meet and join exchange places. Each statement about lattices therefore has a dual, obtained by exchanging $\le$ with $\ge$ and $\wedge$ with $\vee$, which holds as well.

<!-- unit: kind=theorem id=grp.order.lattice-inequalities check=attacked -->
**Proposition (inequalities that hold in every lattice).** Let $L$ be a lattice and $x, y, z, x', y' \in L$.

1. *Monotonicity.* If $x \le y$ then $x \wedge z \le y \wedge z$ and $x \vee z \le y \vee z$. Consequently, if $x \le x'$ and $y \le y'$ then $x \wedge y \le x' \wedge y'$ and $x \vee y \le x' \vee y'$.
2. *The distributive inequalities.* $(x \wedge y) \vee (x \wedge z) \le x \wedge (y \vee z)$, and dually $x \vee (y \wedge z) \le (x \vee y) \wedge (x \vee z)$.
3. *The modular inequality.* If $x \le z$ then $x \vee (y \wedge z) \le (x \vee y) \wedge z$.

The reverse inequalities can fail (Exercise 6). The lattices in which the reverse of 2 always holds are the *distributive* lattices, and those in which the reverse of 3 holds whenever $x \le z$ are the *modular* lattices; they are the subject of [[grp.order.distributive-lattice]] and [[grp.order.modular-lattice]].

<!-- unit: kind=theorem id=grp.order.sublattice-and-homomorphism check=attacked -->
**Definition and theorem (sublattices and lattice homomorphisms).** Let $L$ and $M$ be lattices.

- A *sublattice* of $L$ is a subset $K \subseteq L$ such that $x \wedge y \in K$ and $x \vee y \in K$ whenever $x, y \in K$, the meet and join being those of $L$.
- A *lattice homomorphism* is a map $f \colon L \to M$ with $f(x \wedge y) = f(x) \wedge f(y)$ and $f(x \vee y) = f(x) \vee f(y)$ for all $x, y \in L$. A *lattice isomorphism* is a bijective lattice homomorphism.

1. A sublattice $K$ of $L$, with the order induced from $L$, is a lattice, and its meet and join are those of $L$ applied to elements of $K$.
2. A map $f \colon L \to M$ that preserves meets is order-preserving. So is a map that preserves joins.
3. The inverse of a lattice isomorphism is a lattice homomorphism.
4. A bijection $f \colon L \to M$ is a lattice isomorphism if and only if it is an order isomorphism.

A subset of $L$ that is a lattice in the induced order need not be a sublattice ([[grp.order.false-sublattice-is-subposet-lattice]]), and an order-preserving map between lattices, even a bijective one, need not be a lattice homomorphism ([[grp.order.false-monotone-is-homomorphism]]).

<!-- unit: kind=theorem id=grp.order.complete-lattice check=attacked -->
**Definition and theorem (complete lattices).** Let $P$ be a poset. For $t \in P$ and $S \subseteq P$ write $t \le S$ when $t \le s$ for every $s \in S$, that is, when $t$ is a lower bound of $S$. This is the other side of the notation $S \le u$ of [[grp.order.supremum]]. In this notation the infimum of $S$ is the element $m$ with $m \le S$ such that $t \le S$ implies $t \le m$.

$P$ is a *complete lattice* if every subset $S \subseteq P$, the empty subset and infinite subsets included, has a supremum $\bigvee S$ and an infimum $\bigwedge S$.

1. If every subset of $P$ has an infimum, then $P$ is a complete lattice, and for every $S \subseteq P$
$$\bigvee S = \bigwedge U(S), \qquad U(S) = \lbrace u \in P : S \le u \rbrace ,$$
the infimum of the set of upper bounds of $S$.
2. Dually, if every subset of $P$ has a supremum, then $P$ is a complete lattice, and $\bigwedge S$ is the supremum of the set of lower bounds of $S$.
3. A complete lattice is a lattice. It has a least element, $\bigvee \varnothing = \bigwedge P$, and a greatest element, $\bigwedge \varnothing = \bigvee P$. In particular it is not empty.

The empty subset cannot be left out of the hypothesis of statement 1 ([[grp.order.false-nonempty-infima-suffice]]).

<!-- unit: kind=theorem id=grp.order.finite-lattice-is-complete check=attacked -->
**Theorem (finite lattices are complete).**

1. In a poset in which every two elements have an infimum, every non-empty finite subset $\lbrace x_1, \dots, x_n \rbrace$ has an infimum, namely $(\cdots((x_1 \wedge x_2) \wedge x_3) \cdots) \wedge x_n$. Dually for suprema.
2. A finite poset that has a greatest element, and in which every two elements have an infimum, is a complete lattice. Dually, a finite poset with a least element in which every two elements have a supremum is a complete lattice.
3. A non-empty finite lattice is a complete lattice. In particular it has a least and a greatest element.

Each hypothesis is needed: without finiteness see [[grp.order.false-bounded-lattice-is-complete]], and without the greatest element in statement 2 see [[grp.order.false-meets-suffice]].

<!-- unit: kind=theorem id=grp.order.knaster-tarski check=attacked -->
**Theorem (Knaster–Tarski fixed-point theorem).** Let $L$ be a complete lattice and $f \colon L \to L$ an order-preserving map. Write

$$\mathrm{Pre}(f) = \lbrace x \in L : f(x) \le x \rbrace , \qquad \mathrm{Post}(f) = \lbrace x \in L : x \le f(x) \rbrace , \qquad \mathrm{Fix}(f) = \lbrace x \in L : f(x) = x \rbrace .$$

1. $m = \bigwedge \mathrm{Pre}(f)$ is a fixed point of $f$, and it lies below every fixed point: it is the least fixed point.
2. $M = \bigvee \mathrm{Post}(f)$ is a fixed point of $f$, and it lies above every fixed point: it is the greatest fixed point.
3. $\mathrm{Fix}(f)$, with the order induced from $L$, is a complete lattice.

$\mathrm{Fix}(f)$ need not be a sublattice of $L$ ([[grp.order.false-fixed-points-form-sublattice]]). Neither hypothesis can be dropped ([[grp.order.false-fixed-point-without-hypotheses]]).

## Proofs

<!-- unit: kind=proof id=grp.order.lattice.proof-order-to-operations-and-back of=grp.order.lattice check=attacked -->
**Proof of the theorem on the two descriptions.**

*Idea.* From the order, each law says that two expressions are infima (or suprema) of the same set. From the laws, define the order by $x \wedge y = x$ and check the axioms of a partial order and of an infimum one at a time, using only the three laws.

*Statement 1.* Let $(L, \le)$ be a lattice.

(L1): $x \wedge y$ is the infimum of the set $\lbrace x, y \rbrace$, and $\lbrace x, y \rbrace = \lbrace y, x \rbrace$. The same for $\vee$.

(L2): Let $w = (x \wedge y) \wedge z$. Then $w \le x \wedge y \le x$, $w \le x \wedge y \le y$ and $w \le z$, so $w$ is a lower bound of $\lbrace x, y, z \rbrace$. If $t$ is a lower bound of $\lbrace x, y, z \rbrace$, then $t$ is a lower bound of $\lbrace x, y \rbrace$, so $t \le x \wedge y$; with $t \le z$ this makes $t$ a lower bound of $\lbrace x \wedge y, z \rbrace$, so $t \le w$. So $w$ is the infimum of $\lbrace x, y, z \rbrace$. The same argument, with the roles of $x$ and $z$ exchanged and (L1) used to reorder, shows that $x \wedge (y \wedge z) = (z \wedge y) \wedge x$ is also the infimum of $\lbrace x, y, z \rbrace$. A set has at most one infimum ([[grp.order.supremum]]), so the two are equal. The law for $\vee$ is the same statement in the dual lattice.

The order characterisation, before (L3): if $x \le y$, then $x$ is a lower bound of $\lbrace x, y \rbrace$, and every lower bound $t$ of $\lbrace x, y \rbrace$ satisfies $t \le x$; so $x \wedge y = x$. Conversely, if $x \wedge y = x$ then $x = x \wedge y \le y$. So $x \le y \iff x \wedge y = x$, and dually $x \le y \iff x \vee y = y$.

(L3): $x \le x \vee y$, so $x \wedge (x \vee y) = x$ by the characterisation just proved. Dually, $x \wedge y \le x$ gives $x \vee (x \wedge y) = x$.

*Statement 2.* Let $(L, \wedge, \vee)$ satisfy (L1) to (L3).

Idempotence: the second absorption law with $y = x$ gives $x \vee (x \wedge x) = x$. Put this into the first absorption law with $y = x \wedge x$: $x \wedge x = x \wedge (x \vee (x \wedge x)) = x$. Exchanging $\wedge$ and $\vee$, which turns the three laws into themselves, gives $x \vee x = x$.

If $x \wedge y = x$ then $x \vee y = (x \wedge y) \vee y = y \vee (y \wedge x) = y$, by (L1) twice and absorption. If $x \vee y = y$ then $x \wedge y = x \wedge (x \vee y) = x$, by absorption.

The relation $x \le y \iff x \wedge y = x$ is a partial order. Reflexive: $x \wedge x = x$. Antisymmetric: if $x \wedge y = x$ and $y \wedge x = y$, then $x = x \wedge y = y \wedge x = y$. Transitive: if $x \wedge y = x$ and $y \wedge z = y$, then $x \wedge z = (x \wedge y) \wedge z = x \wedge (y \wedge z) = x \wedge y = x$.

$x \wedge y$ is the infimum of $\lbrace x, y \rbrace$. It is a lower bound: $(x \wedge y) \wedge x = x \wedge (x \wedge y) = (x \wedge x) \wedge y = x \wedge y$, by (L1), (L2) and idempotence, so $x \wedge y \le x$; and $(x \wedge y) \wedge y = x \wedge (y \wedge y) = x \wedge y$, so $x \wedge y \le y$. It is the greatest: if $t \le x$ and $t \le y$, then $t \wedge (x \wedge y) = (t \wedge x) \wedge y = t \wedge y = t$, so $t \le x \wedge y$.

$x \vee y$ is the supremum. By what was shown above, $u \le v \iff u \vee v = v$. Then $x \vee (x \vee y) = (x \vee x) \vee y = x \vee y$, so $x \le x \vee y$; and $y \vee (x \vee y) = (x \vee y) \vee y = x \vee (y \vee y) = x \vee y$, so $y \le x \vee y$. If $x \le t$ and $y \le t$, that is $x \vee t = t$ and $y \vee t = t$, then $(x \vee y) \vee t = x \vee (y \vee t) = x \vee t = t$, so $x \vee y \le t$.

*Statement 3.* Start from a lattice order $\le$. The order of statement 2 built from its meet is "$x \wedge y = x$", which is $x \le y$ by statement 1. Start from operations $\wedge, \vee$ satisfying the laws. By statement 2 the infimum and supremum of $\lbrace x, y \rbrace$ in the order built from them are $x \wedge y$ and $x \vee y$, so the meet and join of that order are the operations started from. $\blacksquare$

*Uses.* [[grp.order.poset]] (the dual order), [[grp.order.supremum]] (uniqueness of the infimum).
*Packaging.* Direct, law by law and axiom by axiom.

<!-- unit: kind=proof id=grp.order.lattice-inequalities.proof-test-against-the-bound of=grp.order.lattice-inequalities check=attacked -->
**Proof of the inequalities.**

*Idea.* To show that a join lies below something, show that each of the two joined elements does; to show that something lies below a meet, show that it lies below each of the two elements met. Every inequality here is a few such tests.

*Statement 1.* Let $x \le y$. Then $x \wedge z \le x \le y$ and $x \wedge z \le z$, so $x \wedge z$ is a lower bound of $\lbrace y, z \rbrace$, and therefore $x \wedge z \le y \wedge z$. The statement for joins is the dual. For the consequence, apply the first part twice, with (L1) to reorder: $x \wedge y \le x' \wedge y \le x' \wedge y'$, and the same for joins.

*Statement 2.* $x \wedge y \le x$, and $x \wedge y \le y \le y \vee z$; so $x \wedge y$ lies below both $x$ and $y \vee z$, and hence below their meet $x \wedge (y \vee z)$. The same argument with $y$ and $z$ exchanged gives $x \wedge z \le x \wedge (y \vee z)$. So $x \wedge (y \vee z)$ is an upper bound of $x \wedge y$ and $x \wedge z$, and lies above their join. The second inequality is the first in the dual lattice $L^{\mathrm{op}}$, where $\le$ is reversed and $\wedge$ and $\vee$ exchange places.

*Statement 3.* Let $x \le z$. Then $x \le x \vee y$ and $x \le z$, so $x \le (x \vee y) \wedge z$. Also $y \wedge z \le y \le x \vee y$ and $y \wedge z \le z$, so $y \wedge z \le (x \vee y) \wedge z$. So $(x \vee y) \wedge z$ is an upper bound of $x$ and $y \wedge z$, and lies above their join $x \vee (y \wedge z)$. (Statement 3 also follows from the second inequality of statement 2: $x \le z$ gives $x \vee z = z$ by [[grp.order.lattice]], so the right side $(x \vee y) \wedge (x \vee z)$ is $(x \vee y) \wedge z$.) $\blacksquare$

*Uses.* [[grp.order.lattice]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.order.sublattice-and-homomorphism.proof-order-is-encoded-by-meet of=grp.order.sublattice-and-homomorphism check=attacked -->
**Proof of the statements on sublattices and homomorphisms.**

*Idea.* $x \le y$ is the equation $x \wedge y = x$, so a map that preserves meets preserves this equation; and an order isomorphism preserves meets because meets are defined from the order.

*Statement 1.* Let $x, y \in K$. The infimum $x \wedge y$ in $L$ lies in $K$, because $K$ is a sublattice. An infimum in $L$ that lies in a subset $K$ is also the infimum in $K$ with the induced order: it is a lower bound of $x$ and $y$ in $K$, and every lower bound in $K$ is a lower bound in $L$, so lies below it ([[grp.order.false-supremum-independent-of-ambient]], whose last paragraph gives this for suprema; the dual argument gives it for infima). The same holds for joins. So every two elements of $K$ have a meet and a join in $K$, and these are the meet and join of $L$.

*Statement 2.* Let $f$ preserve meets and let $x \le y$. By [[grp.order.lattice]], $x = x \wedge y$, so $f(x) = f(x \wedge y) = f(x) \wedge f(y)$, which says $f(x) \le f(y)$. For a map preserving joins use $x \le y \iff x \vee y = y$ in the same way.

*Statement 3.* Let $f$ be a lattice isomorphism with inverse $g$, and let $u, v \in M$. Then $f(g(u) \wedge g(v)) = f(g(u)) \wedge f(g(v)) = u \wedge v$. Applying $g$ to both sides gives $g(u) \wedge g(v) = g(u \wedge v)$. The same for joins.

*Statement 4.* Let $f$ be a lattice isomorphism. By statement 2, $f$ is order-preserving; by statement 3, $g = f^{-1}$ is a lattice homomorphism, so by statement 2 again $g$ is order-preserving. By criterion (c) of [[grp.order.order-isomorphism]], $f$ is an order isomorphism. Conversely, let $f$ be an order isomorphism. By statement 1 of [[grp.order.isomorphism-invariants]], $f$ carries the infimum of $\lbrace x, y \rbrace$ to the infimum of $\lbrace f(x), f(y) \rbrace$, that is, $f(x \wedge y) = f(x) \wedge f(y)$; and the same for suprema. So $f$ is a lattice homomorphism, and it is bijective. $\blacksquare$

*Uses.* [[grp.order.lattice]], [[grp.order.false-supremum-independent-of-ambient]], [[grp.order.order-isomorphism]], [[grp.order.isomorphism-invariants]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds of=grp.order.complete-lattice check=attacked -->
**Proof of the theorem on complete lattices.**

*Idea.* The least upper bound of $S$ is wanted; the infimum of all the upper bounds is a candidate. It lies below every upper bound by definition, and it is itself an upper bound because each element of $S$ is a lower bound of the set of upper bounds.

*Statement 1.* Suppose every subset of $P$ has an infimum. Let $S \subseteq P$, let $U = U(S)$ be the set of its upper bounds, and let $s = \bigwedge U$, which exists by hypothesis. Let $x \in S$. Every $u \in U$ satisfies $x \le u$, by the definition of an upper bound; so $x \le U$, that is, $x$ is a lower bound of $U$. Since $s$ is the greatest lower bound of $U$, $x \le s$. This holds for each $x \in S$, so $s$ is an upper bound of $S$: $s \in U$. And $s$ is a lower bound of $U$, so $s \le u$ for every $u \in U$. So $s$ is the least element of $U$, which is the supremum of $S$ by definition ([[grp.order.supremum]]). Every subset now has an infimum, by hypothesis, and a supremum, by this argument; so $P$ is a complete lattice.

*Statement 2.* This is statement 1 for the dual poset $P^{\mathrm{op}}$, in which suprema and infima exchange places and upper and lower bounds exchange places.

*Statement 3.* Let $P$ be a complete lattice. Every pair has an infimum and a supremum, so $P$ is a lattice. Every element of $P$ is an upper bound of $\varnothing$, since the condition "$s \le u$ for every $s \in \varnothing$" has no case to check; so $U(\varnothing) = P$, and $\bigvee \varnothing$, the least element of $U(\varnothing)$, is the least element of $P$. Also $\bigwedge P$ is a lower bound of $P$ lying in $P$, so it is the least element of $P$; the two agree because a poset has at most one least element ([[grp.order.maximal-and-greatest]]). Dually $\bigwedge \varnothing = \bigvee P$ is the greatest element. Since $\bigvee \varnothing$ is an element of $P$, $P$ is not empty. $\blacksquare$

*Uses.* [[grp.order.supremum]], [[grp.order.maximal-and-greatest]], [[grp.order.poset]] (the dual).
*Packaging.* Direct: the supremum is constructed.

<!-- unit: kind=proof id=grp.order.finite-lattice-is-complete.proof-induct-on-the-number-of-elements-joined of=grp.order.finite-lattice-is-complete check=attacked -->
**Proof that finite lattices are complete.**

*Idea.* The infimum of $n + 1$ elements is the meet of the infimum of the first $n$ with the last. That reaches every non-empty finite subset; the empty subset is handled by the greatest element.

*Statement 1.* Induction on $n \ge 1$. For $n = 1$, $x_1$ is the infimum of $\lbrace x_1 \rbrace$: it is a lower bound, and every lower bound lies below $x_1$. Suppose $m = \bigwedge \lbrace x_1, \dots, x_n \rbrace$ exists, and let $m' = m \wedge x_{n+1}$, which exists by hypothesis. Then $m' \le m \le x_i$ for $i \le n$ and $m' \le x_{n+1}$, so $m'$ is a lower bound of $\lbrace x_1, \dots, x_{n+1} \rbrace$. If $t$ is a lower bound of this set, then $t$ is a lower bound of the first $n$, so $t \le m$; and $t \le x_{n+1}$; so $t \le m \wedge x_{n+1} = m'$. So $m'$ is the infimum. The statement for suprema is the dual.

*Statement 2.* Let $P$ be finite with greatest element $1$, and let every two elements have an infimum. Every non-empty subset of $P$ is finite, so it has an infimum by statement 1. The empty subset has infimum $1$: every element is a lower bound of $\varnothing$, and $1$ is the greatest element. So every subset has an infimum, and statement 1 of [[grp.order.complete-lattice]] makes $P$ a complete lattice. The second sentence is the dual.

*Statement 3.* Let $L$ be a non-empty finite lattice. By statement 1 for suprema, $L$ itself has a supremum $\bigvee L$. It is an upper bound of $L$ and an element of $L$, so it is the greatest element of $L$. Now statement 2 applies. $\blacksquare$

*Uses.* [[grp.order.complete-lattice]].
*Packaging.* Induction on the number of elements of the subset.

<!-- unit: kind=proof id=grp.order.knaster-tarski.proof-meet-of-the-pre-fixed-points of=grp.order.knaster-tarski check=attacked -->
**Proof A of the fixed-point theorem: the meet of the pre-fixed points.**

*Idea.* Every fixed point is pre-fixed, so the least fixed point, if any, is the least pre-fixed point. The pre-fixed points are closed under infima, so their infimum is pre-fixed, and applying $f$ to it gives another pre-fixed point, below which it must lie.

*Statement 1.* $\mathrm{Pre}(f)$ is a subset of the complete lattice $L$, so $m = \bigwedge \mathrm{Pre}(f)$ exists. Let $x \in \mathrm{Pre}(f)$. Then $m \le x$, and $f$ is order-preserving, so $f(m) \le f(x) \le x$. So $f(m)$ is a lower bound of $\mathrm{Pre}(f)$, and therefore $f(m) \le m$. Applying $f$ gives $f(f(m)) \le f(m)$, which says $f(m) \in \mathrm{Pre}(f)$; since $m$ is a lower bound of $\mathrm{Pre}(f)$, $m \le f(m)$. With $f(m) \le m$, antisymmetry gives $f(m) = m$. Every fixed point $q$ satisfies $f(q) \le q$, so lies in $\mathrm{Pre}(f)$, and therefore $m \le q$.

*Statement 2.* The dual lattice $L^{\mathrm{op}}$ is complete, since suprema and infima exchange places, and $f$ is order-preserving on it, since $x \ge y$ implies $f(x) \ge f(y)$. The pre-fixed points of $f$ in $L^{\mathrm{op}}$ are the $x$ with $f(x) \ge x$, the post-fixed points in $L$, and the infimum in $L^{\mathrm{op}}$ is the supremum in $L$. So statement 1 for $L^{\mathrm{op}}$ is statement 2 for $L$.

*Statement 3.* Let $S \subseteq \mathrm{Fix}(f)$ and $s = \bigvee S$ in $L$. For $x \in S$, $x \le s$ gives $x = f(x) \le f(s)$; so $f(s)$ is an upper bound of $S$, and $s \le f(s)$.

Let $I = \lbrace y \in L : s \le y \rbrace$, with the order induced from $L$. Then $f$ maps $I$ into itself: if $s \le y$ then $s \le f(s) \le f(y)$. And $I$ is a complete lattice. By statement 1 of [[grp.order.complete-lattice]] it is enough that every subset $T$ of $I$ has an infimum in $I$. If $T = \varnothing$, the greatest element $\bigwedge \varnothing$ of $L$ lies in $I$ and is greatest in $I$. If $T \ne \varnothing$, then $s$ is a lower bound of $T$, so $s \le \bigwedge T$ (infimum in $L$), and $\bigwedge T \in I$; an infimum in $L$ that lies in $I$ is the infimum in $I$ ([[grp.order.false-supremum-independent-of-ambient]], dualised).

Apply statement 1 to $f$ restricted to $I$, an order-preserving map of the complete lattice $I$ to itself. It has a least fixed point $p$. Then $p \in \mathrm{Fix}(f)$ and $s \le p$, so $p$ is an upper bound of $S$ in $\mathrm{Fix}(f)$. If $q \in \mathrm{Fix}(f)$ is an upper bound of $S$, then $s \le q$, because $s$ is the least upper bound of $S$ in $L$; so $q$ is a fixed point of $f$ in $I$, and $p \le q$. So $p$ is the supremum of $S$ in $\mathrm{Fix}(f)$.

Every subset of $\mathrm{Fix}(f)$ therefore has a supremum in $\mathrm{Fix}(f)$, and by statement 2 of [[grp.order.complete-lattice]], $\mathrm{Fix}(f)$ is a complete lattice. $\blacksquare$

*Uses.* [[grp.order.complete-lattice]], [[grp.order.order-preserving-map]], [[grp.order.false-supremum-independent-of-ambient]].
*Packaging.* Direct; the fixed point is defined as an infimum and then shown to be fixed.

<!-- unit: kind=proof id=grp.order.knaster-tarski.proof-iterate-from-the-bottom of=grp.order.knaster-tarski check=attacked -->
**Proof B of statement 1 (and dually of statement 2), for a finite lattice, a lattice with the ascending chain condition, or a map that preserves suprema of increasing sequences (dually: the descending chain condition, or a map that preserves infima of decreasing sequences): iterate from the bottom.**

*Idea.* Start at the least element $0$ and apply $f$ again and again. The values climb, and where they stop climbing they have reached a fixed point, which lies below every other fixed point because the climb never passes one.

Let $0$ and $1$ be the least and greatest elements of $L$ ([[grp.order.complete-lattice]], statement 3), and write $c_n = f^n(0)$, so $c_0 = 0$ and $c_{n+1} = f(c_n)$.

*The values climb and stay below every fixed point.* $c_0 = 0 \le c_1$ because $0$ is least. If $c_n \le c_{n+1}$ then $c_{n+1} = f(c_n) \le f(c_{n+1}) = c_{n+2}$, since $f$ is order-preserving. So by induction on $n$, $c_0 \le c_1 \le c_2 \le \cdots$. Let $q$ be a fixed point. Then $c_0 = 0 \le q$, and if $c_n \le q$ then $c_{n+1} = f(c_n) \le f(q) = q$. So by induction $c_n \le q$ for every $n$.

*Case 1: $L$ finite.* The $c_n$ lie in a finite set, so $c_i = c_j$ for some $i < j$. Then $c_i \le c_{i+1} \le c_j = c_i$, so $c_{i+1} = c_i$ by antisymmetry: $p = c_i$ is a fixed point. It lies below every fixed point, so it is the least fixed point. Starting from $1$ and going down gives the greatest fixed point, by the same argument in $L^{\mathrm{op}}$. When $L$ is infinite, the two halves need different hypotheses. With the ascending chain condition ([[grp.order.chain-conditions]]) the increasing sequence $c_n$ is eventually constant, and the same argument gives the least fixed point. Dually, with the descending chain condition the decreasing sequence $f^n(1)$ is eventually constant and gives the greatest fixed point. The ascending chain condition alone does not make the descent from the top stop: the chain $\lbrace -\infty \rbrace \cup \lbrace \dots, -2, -1, 0 \rbrace$, with $-\infty$ below every integer, is complete and has the ascending chain condition, the map $f(n) = n - 1$, $f(-\infty) = -\infty$ is order-preserving, its only fixed point is $-\infty$, and the iterates of $f$ from the top element, the integers $0, -1, -2, \dots$, never become constant. (Here the infimum of the descent, $-\infty$, is still the greatest fixed point; the second example after the proof (the chain $\bot' < \bot < \cdots < 0$) is a chain with the ascending chain condition in which it is not.)

*Case 2: $f$ preserves suprema of increasing sequences*, that is, $f(\bigvee_n a_n) = \bigvee_n f(a_n)$ whenever $a_0 \le a_1 \le \cdots$. Let $p = \bigvee_n c_n$. Then $f(p) = \bigvee_n f(c_n) = \bigvee_n c_{n+1}$. The set $\lbrace c_{n+1} : n \ge 0 \rbrace$ has the same upper bounds as $\lbrace c_n : n \ge 0 \rbrace$, because the only element missing is $c_0 = 0$, which lies below everything; so the two suprema are equal and $f(p) = p$. Every fixed point $q$ is an upper bound of all the $c_n$, so $p \le q$. Dually, if $f$ preserves infima of decreasing sequences, the infimum of the $f^n(1)$ is the greatest fixed point.

Case 1 for the ascending chain condition is a special case of Case 2. Under that condition every order-preserving $f$ preserves suprema of increasing sequences: an increasing sequence $a_0 \le a_1 \le \cdots$ is constant from some $a_N$ on, so its supremum is $a_N$, and $f(a_0) \le f(a_1) \le \cdots$ is constant equal to $f(a_N)$ from the same point, so its supremum is $f(a_N)$. A finite lattice has both chain conditions. $\blacksquare$

When none of these hypotheses holds, the supremum of the climb need not be a fixed point. Let $L$ be the chain $0 < 1 < 2 < \cdots < \omega < \omega'$, the natural numbers with two elements put on top, and let $f(n) = n + 1$, $f(\omega) = \omega'$, $f(\omega') = \omega'$. $L$ is complete. A subset $S$ has supremum $\omega'$ if it contains $\omega'$; otherwise $\omega$ if it contains $\omega$ or infinitely many natural numbers; otherwise it is a finite set of natural numbers, with supremum its largest element, or $0$ if it is empty. A non-empty subset has a least element, which is its infimum, and $\bigwedge \varnothing = \omega'$. And $f$ is order-preserving. The climb from $0$ gives $c_n = n$, with supremum $\omega$, and $f(\omega) = \omega' \ne \omega$. The least fixed point is $\omega'$, reached only by continuing the climb past $\omega$. Here no hypothesis of Proof B holds: $L$ is infinite, the strictly increasing sequence $0 < 1 < 2 < \cdots$ shows that it lacks the ascending chain condition, and $f$ does not preserve the supremum of that sequence, since $f(\omega) = \omega'$ while the supremum of $1, 2, 3, \dots$ is $\omega$.

The same example in the dual order shows that preserving suprema of increasing sequences gives statement 1 only. Let $L$ be the chain $\bot' < \bot < \cdots < -2 < -1 < 0$, the non-positive integers with two elements put below, and let $f(n) = n - 1$, $f(\bot) = \bot'$, $f(\bot') = \bot'$. This is the previous chain and map with the order reversed, so $L$ is complete and $f$ is order-preserving. $L$ has the ascending chain condition: in an increasing sequence, once a term is an integer $a_k$, the later terms lie among the finitely many integers from $a_k$ to $0$, and before that they lie in $\lbrace \bot', \bot \rbrace$; so an increasing sequence takes finitely many values and is eventually constant. So $f$ preserves suprema of increasing sequences, by the remark at the end of the proof. But the descent from the top is $0, -1, -2, \dots$, its infimum is $\bot$, and $f(\bot) = \bot' \ne \bot$. The greatest fixed point is $\bot'$, the only one.

*Uses.* [[grp.order.complete-lattice]] (least and greatest elements), [[grp.order.order-preserving-map]], [[grp.order.chain-conditions]] (for infinite $L$).
*Packaging.* Induction on $n$, then the pigeonhole principle (Case 1) or a limit (Case 2).

**Comparing the two proofs.** Proof A defines the least fixed point in one step, as the infimum of a set, and needs nothing but completeness and monotonicity; it also gives statement 3. It does not say how to find the fixed point. Proof B finds it by computation, the way one finds the subgroup generated by a set by multiplying generators until nothing new appears, but it needs finiteness or a continuity condition, and the first example above shows that without them the supremum of the $f^n(0)$ can lie strictly below the least fixed point and fail to be fixed. Proof A is the one that generalises: its move, taking the infimum of everything that satisfies a condition preserved by infima, is the move that defines generated subgroups ([[grp.foundations.generated-subgroup]]) and the closure of a set in [[grp.order.intersection-structure]]. Proof B is the idea behind [[grp.order.bourbaki-witt]], where an iteration continued through limits is the whole argument. The two have different ideas: A works from above, with the pre-fixed points; B from below, with the iterates.

## Examples and false neighbours

<!-- unit: kind=example id=grp.order.eg-power-set-lattice check=attacked,script -->
**Example (the subsets of a set).** Let $X$ be a set. In $\mathcal{P}(X)$ the supremum of a family of subsets is its union and the infimum is its intersection: the union contains each member and lies inside every set that contains each member, and dually. For the empty family the union is $\varnothing$ and the intersection is taken to be $X$, the set of elements of $X$ lying in every member of the family. So every family has a supremum and an infimum, and $\mathcal{P}(X)$ is a complete lattice, with least element $\varnothing$ and greatest element $X$.

In $\mathcal{P}(\lbrace 1, 2, 3, 4 \rbrace)$ take the three subsets $\varnothing$, $\lbrace 1, 2 \rbrace$ and $\lbrace 2, 3 \rbrace$. A subset is an upper bound of the three exactly when it contains $1$, $2$ and $3$; so the upper bounds are $\lbrace 1, 2, 3 \rbrace$ and $\lbrace 1, 2, 3, 4 \rbrace$, and the least of them is the union $\lbrace 1, 2, 3 \rbrace$. The only lower bound is $\varnothing$, which is the intersection.

$\mathcal{P}(X)$ has more structure than a lattice. It satisfies the *distributive law* $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$: an element lies in the left side when it lies in $A$ and in $B$ or $C$, and in the right side when it lies in $A$ and $B$, or in $A$ and $C$, which is the same condition. Each subset $A$ has a *complement* $X \setminus A$, with $A \cap (X \setminus A) = \varnothing$ and $A \cup (X \setminus A) = X$. A *Boolean algebra* is a lattice with a least element $0$ and a greatest element $1$ that satisfies the distributive law $x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z)$ and in which every $x$ has a complement $x'$, with $x \wedge x' = 0$ and $x \vee x' = 1$. As an algebra it has the operations $\wedge$, $\vee$, $'$, $0$ and $1$. So $\mathcal{P}(X)$, with $\cap$, $\cup$, $A \mapsto X \setminus A$, $\varnothing$ and $X$, is a Boolean algebra. Distributive lattices are studied in [[grp.order.distributive-lattice]]; the subgroup lattice of $V_4$ is not one (Exercise 8).

<!-- unit: kind=example id=grp.order.eg-divisibility-complete check=attacked -->
**Example ($(\mathbb{N}, \mid)$ is a complete lattice).** By [[grp.order.eg-number-orders]], in $(\mathbb{N}, \mid)$ two numbers have infimum $\gcd$ and supremum $\operatorname{lcm}$, and $0$ is the greatest element. More is true: every subset has an infimum.

Let $S \subseteq \mathbb{N}$. The subgroup $\langle S \rangle$ of $\mathbb{Z}$ generated by $S$ is $d\mathbb{Z}$ for exactly one $d \in \mathbb{N}$ ([[grp.foundations.subgroups-of-cyclic]]). For $c \in \mathbb{N}$:

$$c \le S \iff S \subseteq c\mathbb{Z} \iff \langle S \rangle \subseteq c\mathbb{Z} \iff d\mathbb{Z} \subseteq c\mathbb{Z} \iff c \mid d .$$

The first step is the definition of divisibility; the second holds because $c\mathbb{Z}$ is a subgroup and $\langle S \rangle$ is the smallest subgroup containing $S$ ([[grp.foundations.generated-subgroup]]); the last holds because $d\mathbb{Z} \subseteq c\mathbb{Z}$ exactly when $d \in c\mathbb{Z}$. Taking $c = d$ shows that $d$ is a lower bound of $S$, and the chain shows that every lower bound divides $d$. So $\bigwedge S = d$. For instance $\bigwedge \lbrace 4, 6 \rbrace = 2$, the infimum of the even numbers is $2$, $\bigwedge \lbrace 0 \rbrace = 0$, and $\bigwedge \varnothing = 0$, since $\langle \varnothing \rangle = \lbrace 0 \rbrace$.

By statement 1 of [[grp.order.complete-lattice]], $(\mathbb{N}, \mid)$ is a complete lattice, and $\bigvee S = \bigwedge U(S)$, the infimum of the set $U(S)$ of common multiples of $S$ in $\mathbb{N}$. There are three cases.

- $S = \varnothing$. Every number is a common multiple of the empty set, so $U(\varnothing) = \mathbb{N}$. The subgroup of $\mathbb{Z}$ generated by $\mathbb{N}$ contains $1$, so it is $\mathbb{Z} = 1\mathbb{Z}$, and by the computation above $\bigvee \varnothing = \bigwedge \mathbb{N} = 1$.
- $S = \lbrace s_1, \dots, s_n \rbrace$, a non-empty finite set of positive integers. By statement 1 of [[grp.order.finite-lattice-is-complete]], in its form for suprema, $\bigvee S = (\cdots((s_1 \vee s_2) \vee s_3) \cdots) \vee s_n$. The join of two positive integers is their least common multiple ([[grp.order.eg-number-orders]]), which is again positive; so $\bigvee S$ is the least common multiple of $s_1, \dots, s_n$, taken two at a time.
- $S$ contains $0$, or is infinite. Then the only common multiple is $0$, so $U(S) = \lbrace 0 \rbrace$ and $\bigvee S = 0$. Every $s$ divides $0$, so $0$ is a common multiple. If $0 \in S$, a common multiple $u$ satisfies $0 \mid u$, that is $u = 0 \cdot k$ for some integer $k$, so $u = 0$. If $S$ is infinite, suppose that $u > 0$ were a common multiple. Each positive $s \in S$ divides $u$, and a positive multiple of $s$ is at least $s$, so $s \le u$ in the usual order of numbers. Only finitely many positive integers are at most $u$ in that order, while an infinite $S$ has infinitely many positive elements. So no positive common multiple exists. For instance the supremum of the set of primes is $0$.

Read through $n \mapsto n\mathbb{Z}$, which reverses the order, this is a statement about the subgroups of $\mathbb{Z}$: the infimum of $S$ corresponds to the subgroup generated by the $s\mathbb{Z}$, and the supremum to their intersection. The positive integers alone are a lattice but not a complete one (Exercise 2).

<!-- unit: kind=example id=grp.order.eg-finite-divisor-sets check=attacked,script -->
**Example (finite sets of numbers under divisibility).** Each set below is ordered by divisibility; an upper bound of a set of numbers is a common multiple lying in the set.

- $P_1 = \lbrace 1, 2, 3, 4, 12 \rbrace$ is a lattice. Its incomparable pairs are $2, 3$ and $3, 4$; each has $12$ as its only upper bound and $1$ as its only lower bound, so $12$ is the join and $1$ the meet. Comparable pairs have the smaller as meet and the larger as join. But $P_1$ is not a sublattice of $D(12)$: in $D(12)$ the join of $2$ and $3$ is $6$, which is not in $P_1$.
- $P_2 = \lbrace 1, 2, 3, 4, 9 \rbrace$ is not a lattice: $4$ and $9$ have no upper bound in $P_2$, since a common multiple of $4$ and $9$ is a multiple of $36$. Neither do $2$ and $3$.
- In $P_3 = \lbrace 1, 2, 3, 4, 12, 24, 36 \rbrace$ the upper bounds of $\lbrace 2, 3 \rbrace$ are the multiples of $6$ in $P_3$, namely $12$, $24$ and $36$; and $12$ divides the other two, so $2 \vee 3 = 12$. But $24$ and $36$ have no upper bound, since a common multiple is a multiple of $72$. So $P_3$ is not a lattice.
- In $P_4 = \lbrace 1, 2, 3, 30, 42 \rbrace$ the upper bounds of $\lbrace 2, 3 \rbrace$ are $30$ and $42$, and neither divides the other, so $\lbrace 2, 3 \rbrace$ has two upper bounds and no join. Dually, the lower bounds of $\lbrace 30, 42 \rbrace$ are $1$, $2$ and $3$, and $\lbrace 30, 42 \rbrace$ has no meet. Its Hasse diagram:

```
   30      42
    | \    / |
    |  \  /  |
    |   \/   |
    |   /\   |
    |  /  \  |
    | /    \ |
    2        3
     \      /
      \    /
        1
```

$P_4$ is the four-element poset of [[grp.order.false-bounded-pairs-have-suprema]] with $1$ added at the bottom.

<!-- unit: kind=example id=grp.order.eg-empty-join check=attacked -->
**Example (the join and the meet of the empty set).** Let $P$ be a poset. Every element of $P$ is an upper bound of $\varnothing$, since there is no element of $\varnothing$ to test. So the set of upper bounds of $\varnothing$ is $P$ itself, and $\bigvee \varnothing$ is the least element of $P$. If $P$ has a least element, that is $\bigvee \varnothing$; if not, $\varnothing$ has no supremum. Dually, $\bigwedge \varnothing$ is the greatest element of $P$ if there is one, and does not exist otherwise.

- In $D(12)$: $\bigvee \varnothing = 1$ and $\bigwedge \varnothing = 12$.
- In $(\mathbb{N}, \mid)$: $\bigvee \varnothing = 1$ and $\bigwedge \varnothing = 0$, as in [[grp.order.eg-divisibility-complete]].
- In $\operatorname{Sub}(G)$: $\bigvee \varnothing = \lbrace e \rbrace$, the subgroup generated by the empty set, and $\bigwedge \varnothing = G$.
- In $\mathcal{P}(X)$: $\bigvee \varnothing = \varnothing$ and $\bigwedge \varnothing = X$. The intersection of no subsets depends on the ambient set $X$; that is why it is taken inside $\mathcal{P}(X)$.
- In $(\mathbb{N}, \le)$: $\bigvee \varnothing = 0$, and $\bigwedge \varnothing$ does not exist. In $(\mathbb{Z}, \le)$ neither exists.

The empty set is a subset like any other, and a complete lattice must supply its join and meet; that is why a complete lattice has a least and a greatest element ([[grp.order.complete-lattice]], statement 3).

<!-- unit: kind=example id=grp.order.eg-two-tops-over-n check=attacked -->
**Example (infinitely many lower bounds and no meet).** Let $P$ be $\mathbb{N}$ in its usual order with two new elements $a$ and $b$ placed above every natural number and incomparable with each other: the ordinal sum $\mathbb{N} \oplus \lbrace a, b \rbrace$ of $\mathbb{N}$ and a two-element antichain ([[grp.order.disjoint-and-ordinal-sum]]). The lower bounds of $\lbrace a, b \rbrace$ are the natural numbers: each lies below both, $a \not\le b$ and $b \not\le a$. There are infinitely many, and $\mathbb{N}$ has no greatest element, so $\lbrace a, b \rbrace$ has no meet. It has no join either, since nothing lies above $a$ but $a$. Every other pair has both: two natural numbers have their minimum and maximum, and $n \wedge a = n$, $n \vee a = a$.

If $\mathbb{N}$ is replaced by a finite chain $\lbrace 0, 1, \dots, k \rbrace$, then $k$ is the meet of $a$ and $b$. In this example the meet fails for want of a greatest lower bound among infinitely many, not for want of lower bounds; in [[grp.order.false-bounded-pairs-have-suprema]] the join fails between two incomparable minimal upper bounds.

<!-- unit: kind=example id=grp.order.eg-abelian-subgroups-of-s3 check=attacked,script -->
**Non-example (the abelian subgroups of $S_3$).** The abelian subgroups of $S_3$ are $\lbrace e \rbrace$, $T_{12}$, $T_{13}$, $T_{23}$ and $A_3$: each of the last four is cyclic of prime order, and $S_3$ is not abelian, since $(1\,2)(1\,3) = (1\,3\,2)$ while $(1\,3)(1\,2) = (1\,2\,3)$. Ordered by inclusion they do not form a lattice: $T_{12}$ and $T_{13}$ have no upper bound among them, because the only subgroup of $S_3$ containing both is $S_3$, as in the pair. So a family of subgroups closed under intersection need not be a lattice; what fails is the join.

<!-- unit: kind=example id=grp.order.eg-signatures check=attacked -->
**Example (lattices among algebraic structures).** As an algebra a lattice is a set with operations, like a group, and it can be placed beside the other structures of algebra by its *signature*: how many operations of each number of arguments it has. A nullary operation is a chosen element, such as an identity.

| Structure | Binary | Unary | Nullary |
|---|---|---|---|
| Monoid | 1: product | none | 1: identity |
| Group | 1: product | 1: inverse | 1: identity |
| Ring (with identity) | 2: sum, product | 1: negative | 2: zero, one |
| Field | as a ring | as a ring, and an inverse defined only on non-zero elements | as a ring |
| Lattice | 2: meet, join | none | none |
| Lattice with least and greatest element | 2: meet, join | none | 2: least, greatest |
| Boolean algebra | 2: meet, join | 1: complement | 2: least, greatest |
| Module over a ring $R$, vector space over a field $K$ | 1: sum | the negative, and one unary operation $v \mapsto rv$ for each scalar $r$ | 1: zero |

In each row except the field the axioms are equations that hold for all elements: associativity, the identity and inverse laws, distributivity, and for lattices (L1) to (L3). A field is the exception, because $x \mapsto x^{-1}$ is not defined at $0$, so it is not an algebra of this kind. For every row with operations defined everywhere, the words *substructure* (a subset closed under the operations) and *homomorphism* (a map preserving them) mean the same thing: a subgroup and a group homomorphism, a sublattice and a lattice homomorphism ([[grp.order.sublattice-and-homomorphism]]). The signature decides what must be preserved. A lattice homomorphism between lattices with least elements need not send the least element to the least element; a homomorphism of lattices with least and greatest elements, in the sense of the sixth row, must. For instance the inclusion of the sublattice $\lbrace 2, 4 \rbrace$ into $D(12)$ is a lattice homomorphism that does not send the least element $2$ of $\lbrace 2, 4 \rbrace$ to $1$.

The order of a lattice is not in its signature, but by [[grp.order.lattice]] it is recovered from either operation.

<!-- unit: kind=false-statement id=grp.order.false-sublattice-is-subposet-lattice check=attacked,script -->
**False: "a subset of a lattice that is a lattice in the induced order is a sublattice."**

*Why it is tempting.* A subset of a group that is a group under the induced operation is a subgroup. And in the induced order, the meet and join of the subset are some elements below and above the two given ones, so it seems they must be the ones from the larger lattice.

*Witness.* $\operatorname{Sub}(V_4)$ inside $\mathcal{P}(V_4)$, where $V_4 = \lbrace e, a, b, ab \rbrace$ ([[grp.zoo.v4]]). With the induced order, inclusion, $\operatorname{Sub}(V_4)$ is a lattice: its five subgroups are $\lbrace e \rbrace$, $\langle a \rangle$, $\langle b \rangle$, $\langle ab \rangle$ and $V_4$, any two of the three middle ones meet in $\lbrace e \rbrace$ and generate $V_4$, and comparable pairs have the smaller as meet and the larger as join. But the join of $\langle a \rangle$ and $\langle b \rangle$ in $\mathcal{P}(V_4)$ is their union $\lbrace e, a, b \rbrace$, which is not a subgroup. So $\operatorname{Sub}(V_4)$ is not a sublattice of $\mathcal{P}(V_4)$. The same happens with numbers: $P_1 = \lbrace 1, 2, 3, 4, 12 \rbrace$ is a lattice and not a sublattice of $D(12)$ ([[grp.order.eg-finite-divisor-sets]]).

The smallest ambient lattice with such a subset has five elements. Let $Q \subseteq L$ be a lattice in the induced order, and let $x, y \in Q$ have join $j$ in $L$ and join $j_Q$ in $Q$ with $j \ne j_Q$. Then $x$ and $y$ are incomparable, since otherwise both joins are the larger of the two; $j_Q$ is an upper bound in $L$, so $j < j_Q$; and $j \notin Q$, since an element of $Q$ that is the least upper bound in $L$ is also the least in $Q$. The meet $m_Q$ of $x$ and $y$ in $Q$ lies strictly below both. So $m_Q, x, y, j_Q$ are four distinct elements of $Q$ and $j$ is a fifth element of $L$. A difference between meets is handled in the dual. The lattice $0 < a, b < c < 1$, with $a$ and $b$ incomparable, and its subset $\lbrace 0, a, b, 1 \rbrace$, has exactly five.

*Where the argument fails.* The meet of $x$ and $y$ in $Q$ is greatest among the lower bounds that lie in $Q$. A lower bound in $L$ that lies outside $Q$ is not a candidate, so the meet in $Q$ can be strictly smaller than the meet in $L$; dually the join in $Q$ can be strictly larger. For groups the corresponding step does hold, because the product of two elements of a subset closed under the product is in the subset by assumption.

<!-- unit: kind=false-statement id=grp.order.false-monotone-is-homomorphism check=attacked,script -->
**False: "an order-preserving map between lattices is a lattice homomorphism."**

*Why it is tempting.* By statement 2 of [[grp.order.sublattice-and-homomorphism]], every lattice homomorphism is order-preserving, and by statement 4 an order isomorphism is a lattice isomorphism. The converse sounds like the same fact.

*Witness.* Let $M = \lbrace 0, a, b, 1 \rbrace$ with $0 < a < 1$, $0 < b < 1$ and $a, b$ incomparable, and let $C = \lbrace 0, 1 \rbrace$ be the chain with $0 < 1$. Define $f(0) = 0$ and $f(a) = f(b) = f(1) = 1$. If $x \le y$ in $M$ then $f(x) \le f(y)$, because the only element with value $0$ is $0$, which lies below everything. But $f(a \wedge b) = f(0) = 0$, while $f(a) \wedge f(b) = 1$. ($f$ does preserve joins.) Even a bijection can fail: $g(0) = 0$, $g(a) = 1$, $g(b) = 2$, $g(1) = 3$, from $M$ to the chain $0 < 1 < 2 < 3$, is order-preserving and bijective, and $g(a \wedge b) = 0 \ne 1 = g(a) \wedge g(b)$. It is not an order isomorphism: $g(a) \le g(b)$ but $a \not\le b$.

*Where the argument fails.* An order-preserving map gives only half of each equation: $x \wedge y \le x$ and $x \wedge y \le y$ give $f(x \wedge y) \le f(x)$ and $f(x \wedge y) \le f(y)$, so $f(x \wedge y) \le f(x) \wedge f(y)$; dually $f(x) \vee f(y) \le f(x \vee y)$. The reverse inequalities need more. Statement 4 gets them from the inverse being order-preserving as well.

<!-- unit: kind=false-statement id=grp.order.false-bounded-lattice-is-complete check=attacked -->
**False: "a lattice with a least and a greatest element is complete."**

*Why it is tempting.* For a finite lattice it is true ([[grp.order.finite-lattice-is-complete]]), and a least and a greatest element are the join and meet of the empty set, which seem to be the only extra joins and meets a complete lattice needs.

*Witness.* Let $L$ be the set of subsets of $\mathbb{N}$ that are finite or have finite complement, ordered by inclusion. The union and the intersection of two such sets are again such sets: if both are finite, so are the union and the intersection; if one has finite complement, so does the union, and the intersection of a finite set with anything is finite; if both have finite complement, the complement of the intersection is the union of the two complements, which is finite. So $L$ is a lattice, a sublattice of $\mathcal{P}(\mathbb{N})$, with least element $\varnothing$ and greatest element $\mathbb{N}$. Let $S$ be the family of the sets $\lbrace 2k \rbrace$, for $k \in \mathbb{N}$. An upper bound of $S$ in $L$ contains every even number, so it is infinite, so it has finite complement, and it contains all but finitely many odd numbers. Removing one odd number from it gives a smaller upper bound, still with finite complement. So no upper bound is least, and $S$ has no supremum in $L$.

A second witness: the rationals $q$ with $0 \le q \le 1$ in their usual order. Let $S$ be the set of those $q$ with $q^2 < 1/2$. A rational upper bound $u$ of $S$ satisfies $u \ge 1/\sqrt{2}$, for otherwise a rational strictly between $u$ and $1/\sqrt{2}$ would lie in $S$ above $u$; and $u \ne 1/\sqrt{2}$, which is irrational. So $u > 1/\sqrt{2}$. A rational $v$ strictly between $1/\sqrt{2}$ and $u$ is a smaller upper bound: for $q \in S$, $q^2 < 1/2 < v^2$ with $q, v \ge 0$, so $q < v$. So $S$ has no supremum.

*Where the argument fails.* The proof for finite lattices reaches a subset by joining its elements one at a time, which reaches only finite subsets. An infinite subset needs a supremum of its own, and nothing in the lattice laws supplies one.

<!-- unit: kind=false-statement id=grp.order.false-nonempty-infima-suffice check=attacked -->
**False: "a poset in which every non-empty subset has an infimum is a complete lattice."**

*Why it is tempting.* Statement 1 of [[grp.order.complete-lattice]] asks for infima of all subsets, and the empty subset looks like a degenerate case that cannot matter.

*Witness.* $\mathbb{N}$ in its usual order. Every non-empty subset has a least element, which is its infimum. But $\mathbb{N}$ itself has no upper bound, so no supremum.

*Where the argument fails.* The proof writes $\bigvee S$ as the infimum of the set of upper bounds of $S$. For $S = \mathbb{N}$ that set is empty, and its infimum would be $\bigwedge \varnothing$, a greatest element ([[grp.order.eg-empty-join]]), which $\mathbb{N}$ does not have.

<!-- unit: kind=false-statement id=grp.order.false-meets-suffice check=attacked,script -->
**False: "a finite poset in which every two elements have a meet is a lattice."**

*Why it is tempting.* It is the first half of statement 2 of [[grp.order.finite-lattice-is-complete]] without its other hypothesis, and in a finite poset the meets seem to determine everything.

*Witness.* $\lbrace 0, a, b \rbrace$ with $0 < a$, $0 < b$, and $a, b$ incomparable. Every pair has a meet ($a \wedge b = 0$, and comparable pairs have the smaller), but $a$ and $b$ have no upper bound.

*Where the argument fails.* The proof needs $\bigwedge \varnothing$, which is the greatest element, and this poset has none. With it, the statement holds; and a non-empty finite lattice has a greatest element, so for non-empty finite posets with pairwise meets, being a lattice and having a greatest element are the same.

<!-- unit: kind=false-statement id=grp.order.false-fixed-points-form-sublattice check=attacked,script -->
**False: "the fixed points of an order-preserving map of a complete lattice form a sublattice."**

*Why it is tempting.* By [[grp.order.knaster-tarski]] they form a complete lattice in the induced order, and the least and greatest fixed points are given by infima and suprema of the ambient lattice.

*Witness.* Let $L = \lbrace 0, a, b, c, 1 \rbrace$ with $0 < a < c < 1$, $0 < b < c$, and $a$, $b$ incomparable. It is a finite lattice, so complete. Let $f$ fix $0$, $a$, $b$ and $1$, and send $c$ to $1$. It is order-preserving: the only pairs to check are those involving $c$, and $a \le c$, $b \le c$, $0 \le c$, $c \le 1$ go to $a \le 1$, $b \le 1$, $0 \le 1$, $1 \le 1$. The fixed points are $0, a, b, 1$. In $L$, $a \vee b = c$, which is not fixed; in $\mathrm{Fix}(f)$ the join of $a$ and $b$ is $1$.

*Where the argument fails.* In Proof A of [[grp.order.knaster-tarski]], the supremum of a set $S$ of fixed points is found as the least fixed point above $s = \bigvee S$. Nothing makes $s$ itself fixed: only $s \le f(s)$ is known, and here $c < f(c) = 1$.

<!-- unit: kind=false-statement id=grp.order.false-fixed-point-without-hypotheses check=attacked -->
**False: "every order-preserving map of a lattice to itself has a fixed point", and "every map of a complete lattice to itself has a fixed point".**

*Why it is tempting.* These are [[grp.order.knaster-tarski]] with one hypothesis dropped, and the proof looks as though it uses only the infimum of one set.

*Witnesses.* (i) Completeness dropped: $\mathbb{N}$ in its usual order is a lattice, and $n \mapsto n + 1$ is order-preserving with no fixed point. (ii) Order-preservation dropped: the chain $0 < 1$ is a complete lattice, and the map exchanging $0$ and $1$ has no fixed point.

*Where the argument fails.* (i) The set $\mathrm{Pre}(f)$ of $n$ with $n + 1 \le n$ is empty, and its infimum would be a greatest element of $\mathbb{N}$, which does not exist. (ii) $\mathrm{Pre}(f) = \lbrace 1 \rbrace$ and $m = 1$, with $f(m) = 0 \le m$. The next step, from $f(m) \le m$ to $f(f(m)) \le f(m)$, applies $f$ to an inequality, which needs $f$ to be order-preserving; here $f(f(m)) = 1 \not\le 0 = f(m)$.

<!-- unit: kind=false-statement id=grp.order.false-finitely-generated-subgroups-lattice check=attacked -->
**False: "the finite subgroups of a group form a sublattice of its subgroup lattice", and "so do the finitely generated subgroups".**

*Why it is tempting.* The intersection of two finite subgroups is finite, and two finite subgroups of a finite group generate a finite subgroup. In an abelian group, $H$ and $K$ finite give $\langle H \cup K \rangle = HK$, which is finite.

*Witness for finite subgroups.* Let $s$ and $t$ be the bijections of $\mathbb{Z}$ given by $s(x) = -x$ and $t(x) = 1 - x$; they generate the infinite dihedral group ([[grp.zoo.infinite-dihedral]]). Each has order $2$, since $s(s(x)) = x$ and $t(t(x)) = 1 - (1 - x) = x$. So $\langle s \rangle$ and $\langle t \rangle$ are finite, of order $2$. But $(s t)(x) = s(1 - x) = x - 1$, so $(st)^n(x) = x - n$, and $st$ has infinite order. Any subgroup containing $s$ and $t$ contains $st$, so is infinite. So the finite subgroups $\langle s \rangle$ and $\langle t \rangle$ have no upper bound among the finite subgroups: they do not even form a lattice in the induced order.

*Witness for finitely generated subgroups.* Let $\mathbb{Z}[\tfrac12]$ be the set of rationals $m/2^k$ with $m \in \mathbb{Z}$ and $k \in \mathbb{N}$, and let $A$ be the set of maps $\mathbb{Q} \to \mathbb{Q}$ of the form $x \mapsto 2^k x + q$ with $k \in \mathbb{Z}$ and $q \in \mathbb{Z}[\tfrac12]$. The composite of $x \mapsto 2^k x + q$ after $x \mapsto 2^l x + p$ is $x \mapsto 2^{k+l} x + (2^k p + q)$, and the inverse of $x \mapsto 2^k x + q$ is $x \mapsto 2^{-k} x - 2^{-k} q$; both have the same form, so $A$ is a group under composition, and $\varphi(x \mapsto 2^k x + q) = k$ is a homomorphism $A \to \mathbb{Z}$. Let $\alpha(x) = x + 1$ and $\beta(x) = 2x$. Then $\beta^{-k} \alpha \beta^{k}$ is $x \mapsto x + 2^{-k}$, its $m$-th power is $x \mapsto x + m/2^k$, and $x \mapsto 2^k x + q$ is the translation by $q$ after $\beta^k$; so $A = \langle \alpha, \beta \rangle$. In the group $A \times \mathbb{Z}$ let

$$H = A \times \lbrace 0 \rbrace = \langle (\alpha, 0), (\beta, 0) \rangle , \qquad K = \lbrace (g, \varphi(g)) : g \in A \rbrace = \langle (\alpha, 0), (\beta, 1) \rangle .$$

$K$ is the image of the homomorphism $g \mapsto (g, \varphi(g))$, so it is generated by the images of the generators $\alpha$ and $\beta$. Both $H$ and $K$ are generated by two elements. Their intersection is $\lbrace (g, 0) : \varphi(g) = 0 \rbrace$, the translations $x \mapsto x + q$ with $q \in \mathbb{Z}[\tfrac12]$, a copy of the additive group $\mathbb{Z}[\tfrac12]$. That group is not finitely generated: finitely many elements $m_i / 2^{k_i}$ all lie in the subgroup $2^{-N} \mathbb{Z}$, where $N$ is the largest $k_i$, and that subgroup does not contain $2^{-N-1}$. So the meet of two finitely generated subgroups need not be finitely generated. (Joins are fine: $H$ and $K$ generated by finite sets $X$ and $Y$ have join generated by $X \cup Y$.)

*Where the argument fails.* For finite subgroups, the join is generated by products of elements of $H$ and $K$ of any length, and nothing bounds the number of distinct products unless the group is finite or the two subgroups permute, as they do in an abelian group. For finitely generated subgroups, the intersection is defined by a condition, not by generators, and generators of $H$ and of $K$ say nothing about generators of $H \cap K$.

<!-- unit: kind=false-statement id=grp.order.false-lattice-complement-is-group-complement check=attacked,script -->
**False: "if subgroups $H$ and $K$ of $G$ satisfy $H \cap K = \lbrace e \rbrace$ and $\langle H \cup K \rangle = G$, then every element of $G$ is a product $hk$ with $h \in H$, $k \in K$."**

*Why it is tempting.* In $\operatorname{Sub}(G)$ the two conditions say that $K$ is a complement of $H$ in the lattice sense, $H \wedge K = 0$ and $H \vee K = 1$, and for abelian groups they give $G = HK$, the condition for a complement in the sense of groups ([[grp.products.complement]]).

*Witness.* $G = S_3$, $H = T_{12}$, $K = T_{13}$. Their intersection is $\lbrace e \rbrace$ and they generate $S_3$, by the pair. But $HK$ has $|H| |K| / |H \cap K| = 4$ elements ([[grp.cosets.product-formula]]), and $S_3$ has $6$.

*Where the argument fails.* The join is the set of all products $h_1 k_1 h_2 k_2 \cdots$ of any length, and $HK$ is only the products of length two. They agree when $HK = KH$. Then $HK$ is closed under products, since $(hk)(h'k') = h(kh')k'$ and $kh' \in KH = HK$ can be rewritten as $h''k''$; and under inverses, since $(hk)^{-1} = k^{-1}h^{-1} \in KH = HK$. So $HK$ is a subgroup containing $H$ and $K$, and every subgroup containing both contains every product $hk$; so $HK$ is the join. $HK = KH$ holds, for instance, when $K$ is normal: for $h \in H$ and $k \in K$, $hk = (hkh^{-1})h \in KH$ and $kh = h(h^{-1}kh) \in HK$, since $hkh^{-1}$ and $h^{-1}kh$ lie in $K$. Symmetrically it holds when $H$ is normal. The join of two subgroups is treated in full in [[grp.order.join-of-subgroups]], a later lesson. Here $T_{12} T_{13} \ne T_{13} T_{12}$: the first contains $(1\,2)(1\,3) = (1\,3\,2)$, and the second contains only $e$, $(1\,2)$, $(1\,3)$ and $(1\,3)(1\,2) = (1\,2\,3)$.

## Exercises

<!-- unit: kind=exercise id=x.grp.order.lattice.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Let $D_4 = \langle r, s \rangle$, with $r$ of order $4$, $s$ of order $2$ and $s r s = r^{-1}$. For each pair of subgroups, find their meet and their join in $\operatorname{Sub}(D_4)$.

(a) $\langle s \rangle$ and $\langle rs \rangle$. (b) $\langle s \rangle$ and $\langle r^2 s \rangle$. (c) $\langle r \rangle$ and $\langle s, r^2 \rangle$. (d) $\langle s, r^2 \rangle$ and $\langle rs, r^2 \rangle$. (e) $\langle s \rangle$ and $\langle r^2 \rangle$. (f) $\langle s \rangle$ and $\langle r \rangle$.

In (b), is the join the union of the two subgroups?

<details>
<summary>Solution</summary>

**Answer.** Write $K_1 = \langle s, r^2 \rangle = \lbrace e, r^2, s, r^2 s \rbrace$ and $K_2 = \langle rs, r^2 \rangle = \lbrace e, r^2, rs, r^3 s \rbrace$. (a) $\lbrace e \rbrace$, $D_4$. (b) $\lbrace e \rbrace$, $K_1$. (c) $\langle r^2 \rangle$, $D_4$. (d) $\langle r^2 \rangle$, $D_4$. (e) $\lbrace e \rbrace$, $K_1$. (f) $\lbrace e \rbrace$, $D_4$. In (b) the union $\lbrace e, s, r^2 s \rbrace$ has three elements and is not the join.

The ten subgroups of $D_4$ are $\lbrace e \rbrace$; the five of order $2$, generated by $r^2$, $s$, $rs$, $r^2 s$, $r^3 s$; the three of order $4$, $\langle r \rangle$, $K_1$ and $K_2$; and $D_4$ ([[grp.zoo.d4]]). The meet is the intersection and the join is the subgroup generated by the union.

(a) $\langle s \rangle = \lbrace e, s \rbrace$ and $\langle rs \rangle = \lbrace e, rs \rbrace$ meet in $\lbrace e \rbrace$. A subgroup containing $s$ and $rs$ contains $(rs) s = r s^2 = r$, and so contains $r$ and $s$, which generate $D_4$.

(b) The intersection is $\lbrace e \rbrace$. A subgroup containing $s$ and $r^2 s$ contains $(r^2 s) s = r^2$, so it contains $K_1$; and $K_1$ is a subgroup containing both. So the join contains $K_1$ and lies inside $K_1$, and equals it.

(c) $\langle r \rangle \cap K_1 = \lbrace e, r^2 \rbrace$, since $s, r^2 s \notin \langle r \rangle$. The join contains $r$ and $s$, so it is $D_4$.

(d) $K_1 \cap K_2 = \lbrace e, r^2 \rbrace$, by the lists. The join contains $s$ and $rs$, so it is $D_4$, as in (a).

(e) $\lbrace e, s \rbrace \cap \lbrace e, r^2 \rbrace = \lbrace e \rbrace$. The join contains $s$, $r^2$ and $r^2 s$, so contains $K_1$, and $K_1$ contains both; so it is $K_1$.

(f) $s \notin \langle r \rangle$, so the intersection is $\lbrace e \rbrace$, and the join contains $r$ and $s$, so it is $D_4$.

**Techniques.** [[tech.double-inclusion]]: in (b) and (e) the join is shown to equal $K_1$ by showing that it contains $K_1$ and that $K_1$ is one of the subgroups it lies in.

**Where else.** [[grp.order.pair-gcd-lcm-and-subgroups-of-s3]] makes the same computation in $S_3$; [[grp.order.join-of-subgroups]] describes the join of two subgroups in general; [[x.grp.order.lattice.06]] uses these joins.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.02 form=true-false marking=rule level=1 check=attacked -->
**Exercise 2.** True or false? Here $\mathbb{N}$ includes $0$.

(a) $(\mathbb{N}, \mid)$ is a lattice. (b) $(\mathbb{N}, \mid)$ is a complete lattice. (c) The positive integers, ordered by divisibility, form a lattice. (d) The positive integers, ordered by divisibility, form a complete lattice.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) True. (d) False.

(a) and (b): [[grp.order.eg-divisibility-complete]] shows that every subset of $\mathbb{N}$ has an infimum in $(\mathbb{N}, \mid)$, and so, by statement 1 of [[grp.order.complete-lattice]], that it is a complete lattice, in particular a lattice.

(c) For positive $a, b$, the numbers $\gcd(a, b)$ and $\operatorname{lcm}(a, b)$ are positive, and they are the infimum and supremum of $a$ and $b$ in $(\mathbb{N}, \mid)$ ([[grp.order.eg-number-orders]]). An infimum or supremum taken in $(\mathbb{N}, \mid)$ that lies in the subset of positive integers is also the infimum or supremum there ([[grp.order.false-supremum-independent-of-ambient]]). So the positive integers form a lattice; indeed a sublattice of $(\mathbb{N}, \mid)$.

(d) The set of all positive integers has no upper bound among the positive integers: an upper bound $u > 0$ would be a multiple of $u + 1$, and a positive multiple of $u + 1$ is at least $u + 1 > u$. So this set has no supremum, and the lattice is not complete. The set of primes is another subset with no supremum, for the same reason.

What is missing is $0$. In $(\mathbb{N}, \mid)$ every positive integer divides $0$ and $0$ divides only itself, so $(\mathbb{N}, \mid)$ is the ordinal sum of the positive integers and the one-element poset $\lbrace 0 \rbrace$ ([[grp.order.disjoint-and-ordinal-sum]]): adding $0$ on top supplies the supremum of every infinite set.

**Techniques.** None from the registry. Parts (a) to (c) quote examples and the definition; part (d) exhibits a subset with no upper bound.

**Where else.** [[x.grp.order.lattice.10]], part (c), uses the positive integers as a sublattice of a complete lattice that is not complete; [[grp.order.false-bounded-lattice-is-complete]] gives lattices with both a least and a greatest element that are still not complete.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Let $P$ be a poset. (a) When does $P$, as a subset of itself, have a supremum, and what is it? When does it have an infimum? (b) Find $\bigvee P$, $\bigwedge P$, $\bigvee \varnothing$ and $\bigwedge \varnothing$, or say that they do not exist, for: $D(12)$; $\operatorname{Sub}(S_3)$; $\lbrace 1, 2, 3, 4, 9 \rbrace$ under divisibility; $(\mathbb{Z}, \le)$; $(\mathbb{N}, \mid)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\bigvee P$ exists exactly when $P$ has a greatest element, and is that element; $\bigwedge P$ exists exactly when $P$ has a least element, and is that element. (b), in the order $\bigvee P$, $\bigwedge P$, $\bigvee \varnothing$, $\bigwedge \varnothing$: $D(12)$: $12, 1, 1, 12$. $\operatorname{Sub}(S_3)$: $S_3, \lbrace e \rbrace, \lbrace e \rbrace, S_3$. $\lbrace 1, 2, 3, 4, 9 \rbrace$: none, $1$, $1$, none. $(\mathbb{Z}, \le)$: none of the four. $(\mathbb{N}, \mid)$: $0, 1, 1, 0$.

(a) An upper bound of $P$ is an element $u$ with $x \le u$ for every $x \in P$, which is the definition of a greatest element. A poset has at most one greatest element ([[grp.order.maximal-and-greatest]]). If $P$ has one, it is the only upper bound of $P$, so it is the least upper bound. If $P$ has none, $P$ has no upper bound and so no supremum. The statement for $\bigwedge P$ is the same in the dual order.

(b) By (a), $\bigvee P$ and $\bigwedge P$ are the greatest and least elements, and by [[grp.order.eg-empty-join]], $\bigvee \varnothing$ and $\bigwedge \varnothing$ are the least and greatest elements. So in each case one needs only the least and greatest elements. $D(12)$: $1$ and $12$. $\operatorname{Sub}(S_3)$: $\lbrace e \rbrace$ and $S_3$. $\lbrace 1, 2, 3, 4, 9 \rbrace$: $1$ divides everything; there is no greatest element, since $4$ and $9$ are both maximal ([[grp.order.eg-two-divisor-sets]]). $(\mathbb{Z}, \le)$: neither, since $n - 1 < n < n + 1$. $(\mathbb{N}, \mid)$: $1$ and $0$ ([[grp.order.eg-number-orders]]).

So for any poset, $\bigvee P = \bigwedge \varnothing$ and $\bigwedge P = \bigvee \varnothing$, each side existing exactly when the other does.

**Techniques.** [[tech.dualise-the-statement]]: the infimum of $P$ is the supremum of $P$ in the dual order, so only one of the two needs an argument.

**Where else.** [[grp.order.complete-lattice]], statement 3; [[grp.order.extremal-elements]], where least and minimal are defined as greatest and maximal for the dual order.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.04 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 4.** Find a poset containing three pairwise incomparable elements $x, y, z$ such that none of the sets $\lbrace x, y \rbrace$, $\lbrace x, z \rbrace$, $\lbrace y, z \rbrace$ has a supremum, while $\lbrace x, y, z \rbrace$ has one. What is the least number of elements such a poset can have?

<details>
<summary>Solution</summary>

**Answer.** Seven. Take $x, y, z$, an element $T$ above all three, and for each pair an element above that pair only: $w_{xy}$ above $x$ and $y$, $w_{xz}$ above $x$ and $z$, $w_{yz}$ above $y$ and $z$, with no other relations between distinct elements.

Its covers are $x, y \lessdot w_{xy}$; $x, z \lessdot w_{xz}$; $y, z \lessdot w_{yz}$; and $x, y, z \lessdot T$: three elements at the bottom and four at the top.

*The example works.* It is a partial order: no element lies strictly above one of $w_{xy}, w_{xz}, w_{yz}, T$, so the only chains $u < v < w$ would need $v$ to be one of $x, y, z$ and $u$ below it, and nothing lies strictly below $x$, $y$ or $z$; so transitivity has no case to check. The upper bounds of $\lbrace x, y \rbrace$ are $w_{xy}$ and $T$, which are incomparable, so $\lbrace x, y \rbrace$ has no least upper bound; the same holds for the other two pairs. The only upper bound of $\lbrace x, y, z \rbrace$ is $T$, since each $w$ lies above only two of the three; so $T$ is its supremum.

*No smaller poset works.* Let $P$ be any such poset and $T$ the supremum of $\lbrace x, y, z \rbrace$. $T$ is an upper bound of $\lbrace x, y \rbrace$. If every upper bound of $\lbrace x, y \rbrace$ lay above $T$, then $T$ would be the supremum of $\lbrace x, y \rbrace$; so some upper bound $w$ of $\lbrace x, y \rbrace$ satisfies $T \not\le w$. Then $w$ is not above $z$: an upper bound of all three lies above $T$. So $w$ lies above $x$ and $y$ but not $z$; it is not $x$, $y$ or $z$, which are pairwise incomparable, and not $T$. In the same way there are an element above $x$ and $z$ but not $y$, and an element above $y$ and $z$ but not $x$. These three elements are distinct, because each is above a different pair of $x, y, z$ and not above the third. With $x$, $y$, $z$ and $T$ that makes seven distinct elements.

**Techniques.** [[tech.read-the-hasse-diagram]]: the upper bounds of each pair are read off the upward lines of the diagram. The lower bound uses no technique from the registry: it shows that each pair needs an upper bound of its own, avoiding $T$.

**Where else.** [[grp.order.false-bounded-pairs-have-suprema]] is the same failure for one pair; [[grp.order.eg-finite-divisor-sets]] shows it among divisors; [[grp.order.eg-hasse-diagrams]].

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** Find a set with two binary operations $\wedge$ and $\vee$, each commutative, associative and idempotent ($x \wedge x = x$ and $x \vee x = x$), that is not a lattice as an algebra. For your example, compare the relation "$x \wedge y = x$" with the relation "$x \vee y = y$".

<details>
<summary>Solution</summary>

**Answer.** On $\lbrace 0, 1 \rbrace$ let both operations be the minimum: $x \wedge y = x \vee y = \min(x, y)$. The relation $x \wedge y = x$ is the usual order $0 \le 1$, and the relation $x \vee y = y$ is the reverse order, $1 \le 0$.

The minimum is commutative, associative and idempotent, as on any chain. Absorption fails: $1 \wedge (1 \vee 0) = \min(1, \min(1, 0)) = 0 \ne 1$. So this is not a lattice.

$x \wedge y = x$ says $\min(x, y) = x$, that is $x \le y$ in the usual order. $x \vee y = y$ says $\min(x, y) = y$, that is $y \le x$. The two relations are partial orders, but opposite ones. In a lattice they coincide, by statement 2 of [[grp.order.lattice]], and the proof of that equality is exactly where absorption is used. So commutativity, associativity and idempotence make each operation alone give a partial order; absorption is the law that makes the two orders the same.

**Techniques.** None from the registry. The solution tries the smallest set with two elements and the simplest operation on it, and tests each law.

**Where else.** [[grp.order.lattice.proof-order-to-operations-and-back]], statement 2, where absorption turns $x \wedge y = x$ into $x \vee y = y$; [[x.grp.order.lattice.08]] is another case where one wrong law spoils the conclusion.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) In $\operatorname{Sub}(V_4)$, where $V_4 = \lbrace e, a, b, ab \rbrace$, find subgroups $x, y, z$ with $(x \wedge y) \vee (x \wedge z) \ne x \wedge (y \vee z)$, and subgroups with $x \vee (y \wedge z) \ne (x \vee y) \wedge (x \vee z)$. Do the same in $\operatorname{Sub}(S_3)$.

(b) Show that in $\operatorname{Sub}(V_4)$ and in $\operatorname{Sub}(S_3)$ there are no subgroups $x \le z$ and $y$ with $x \vee (y \wedge z) \ne (x \vee y) \wedge z$.

(c) In $\operatorname{Sub}(D_4)$, notation as in Exercise 1, find subgroups $x \le z$ and $y$ with $x \vee (y \wedge z) \ne (x \vee y) \wedge z$.

<details>
<summary>Solution</summary>

**Answer.** (a) In $V_4$: $x = \langle a \rangle$, $y = \langle b \rangle$, $z = \langle ab \rangle$, for both. In $S_3$: $x = T_{12}$, $y = T_{13}$, $z = T_{23}$, for both. (b) See below. (c) $x = \langle s \rangle$, $y = \langle rs \rangle$, $z = \langle s, r^2 \rangle$.

(a) Any two of the three subgroups of order $2$ of $V_4$ meet in $\lbrace e \rbrace$ and generate $V_4$. So with $x = \langle a \rangle$, $y = \langle b \rangle$, $z = \langle ab \rangle$:

$$(x \wedge y) \vee (x \wedge z) = \lbrace e \rbrace \vee \lbrace e \rbrace = \lbrace e \rbrace , \qquad x \wedge (y \vee z) = x \wedge V_4 = x ,$$

$$x \vee (y \wedge z) = x \vee \lbrace e \rbrace = x , \qquad (x \vee y) \wedge (x \vee z) = V_4 \wedge V_4 = V_4 .$$

In $S_3$ any two of $T_{12}, T_{13}, T_{23}$ meet in $\lbrace e \rbrace$ and generate $S_3$, by the pair, and the same four computations hold with $V_4$ replaced by $S_3$. In each case the left side lies below the right side, as [[grp.order.lattice-inequalities]] requires, and here strictly below.

(b) Let $x \le z$. If $x = z$, then $x \vee (y \wedge x) = x$ and $(x \vee y) \wedge x = x$, by absorption. If $x$ is the least element $\lbrace e \rbrace$, both sides are $y \wedge z$. If $z$ is the greatest element $G$, both sides are $x \vee y$. The remaining case is $\lbrace e \rbrace < x < z < G$, a chain of four distinct subgroups. In $V_4$ and $S_3$ there is none: every subgroup other than $\lbrace e \rbrace$ and $G$ has prime order, so it contains no subgroup other than $\lbrace e \rbrace$ and itself (Lagrange's theorem), and two such subgroups cannot satisfy $x < z$. So the two sides are always equal.

(c) $y \wedge z = \langle rs \rangle \cap \lbrace e, r^2, s, r^2 s \rbrace = \lbrace e \rbrace$, so the left side is $x \vee \lbrace e \rbrace = \langle s \rangle$. And $x \vee y = D_4$ by Exercise 1(a), so the right side is $D_4 \wedge z = z$, which has four elements.

The case analysis in (b) proves more: the modular law holds in every lattice with a least and a greatest element and no chain of four elements; the first lattice where it can fail has a chain $0 < x < z < 1$ and a fifth element $y$, as in (c).

**Techniques.** None from the registry. Parts (a) and (c) compute meets and joins; part (b) is a case split on where $x$ and $z$ sit.

**Where else.** [[grp.order.false-subgroup-lattice-modular]] is the triple of (c); [[grp.order.false-abelian-subgroup-lattice-distributive]] is the triple of (a) in $V_4$; [[grp.order.modular-lattice]].

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.07 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 7.** The lines below, put in the right order, prove: *if every subset of a poset $P$ has an infimum, then every subset $S$ of $P$ has a supremum.* Two lines do not belong. Give the order of the others.

- (A) Let $U$ be the set of upper bounds of $S$, and let $s$ be the infimum of $U$, which exists by hypothesis.
- (B) Let $x \in S$. By the definition of an upper bound, $x \le u$ for every $u \in U$; that is, $x$ is a lower bound of $U$.
- (C) Since $s$ is the greatest lower bound of $U$, $x \le s$ for this $x$, and so for every $x \in S$.
- (D) Hence $s$ is an upper bound of $S$; that is, $s \in U$.
- (E) As $s$ is the infimum of $U$, it lies below every element of $U$; being itself in $U$, it is the least element of $U$.
- (F) The least element of the set of upper bounds of $S$ is by definition the supremum of $S$; so $s = \bigvee S$.
- (G) Since $S \subseteq U$, the infimum $s$ of $U$ lies below every element of $S$.
- (H) Since $s$ is the infimum of $U$, it lies above every element of $U$.

<details>
<summary>Solution</summary>

**Answer.** A, B, C, D, E, F. Lines G and H do not belong.

Each line uses the one before: B needs the set $U$ named in A; C uses B's conclusion that $x$ is a lower bound of $U$; D collects C over all $x$; E needs D's $s \in U$; F names what E found.

G is false: $S$ need not lie in $U$. An element of $S$ is an upper bound of $S$ only if it is the greatest element of $S$; in $D(12)$ with $S = \lbrace 2, 3 \rbrace$, $U = \lbrace 6, 12 \rbrace$. H is false: an infimum lies below the elements of the set, not above; in the same example $s = 6$ does not lie above $12$. The proof needs no separate case for an empty $U$, because $U$ is never empty: by hypothesis $\varnothing$ has an infimum, which is the greatest element of $P$ ([[grp.order.eg-empty-join]]), and the greatest element is an upper bound of every subset $S$, so it lies in $U$.

**Techniques.** [[tech.define-the-smallest-such-object]]: the supremum is defined as the smallest upper bound, and it exists because the upper bounds have an infimum.

**Where else.** [[grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds]] is this proof; [[grp.foundations.generated-subgroup]], where the generated subgroup is the intersection of all subgroups containing the set; [[grp.order.intersection-structure]].

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.08 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 8.** Find the one wrong step.

*Claim.* For every group $G$, the lattice $\operatorname{Sub}(G)$ satisfies the distributive law $H \wedge (K \vee L) = (H \wedge K) \vee (H \wedge L)$.

1. $\mathcal{P}(G)$, with intersection and union, is a lattice.
2. It satisfies $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$ for all subsets $A, B, C$ of $G$.
3. The intersection of two subgroups of $G$ is a subgroup.
4. The union of two subgroups of $G$ is a subgroup. So $\operatorname{Sub}(G)$ is closed under intersection and union, and is a sublattice of $\mathcal{P}(G)$.
5. In a sublattice, meet and join are those of the ambient lattice, so an equation between meets and joins that holds for all elements of the ambient lattice holds for all elements of the sublattice.
6. By steps 2, 4 and 5, $\operatorname{Sub}(G)$ satisfies the distributive law.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

The union of two subgroups is a subgroup only when one contains the other. In $V_4 = \lbrace e, a, b, ab \rbrace$ the union $\langle a \rangle \cup \langle b \rangle = \lbrace e, a, b \rbrace$ does not contain $ab$. So $\operatorname{Sub}(G)$ is not in general a sublattice of $\mathcal{P}(G)$: its join is the generated subgroup, not the union ([[grp.order.false-sublattice-is-subposet-lattice]]).

The other steps are correct. Step 2 is checked one element at a time ([[grp.order.eg-power-set-lattice]]); step 3 is the subgroup test; step 5 is statement 1 of [[grp.order.sublattice-and-homomorphism]].

The claim is false. In $\operatorname{Sub}(V_4)$ take $H = \langle a \rangle$, $K = \langle b \rangle$, $L = \langle ab \rangle$: then $H \wedge (K \vee L) = H \cap V_4 = H$, while $(H \wedge K) \vee (H \wedge L) = \lbrace e \rbrace$, as in Exercise 6(a).

**Techniques.** None from the registry. The solution tests step 4 on the smallest group with two subgroups neither of which contains the other.

**Where else.** [[grp.order.false-abelian-subgroup-lattice-distributive]]; [[grp.order.ore-locally-cyclic]], which says exactly when $\operatorname{Sub}(G)$ is distributive.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.09 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 9.** Supply the missing step. $L$ is a complete lattice, $f \colon L \to L$ is order-preserving, $\mathrm{Pre}(f) = \lbrace x : f(x) \le x \rbrace$ and $m = \bigwedge \mathrm{Pre}(f)$.

1. For $x \in \mathrm{Pre}(f)$: $m \le x$, so $f(m) \le f(x) \le x$.
2. So $f(m)$ is a lower bound of $\mathrm{Pre}(f)$, and $f(m) \le m$.
3. ...
4. Since $m$ is a lower bound of $\mathrm{Pre}(f)$, $m \le f(m)$.
5. By antisymmetry, $f(m) = m$.

<details>
<summary>Solution</summary>

**Answer.** Step 3: *Applying the order-preserving map $f$ to $f(m) \le m$ gives $f(f(m)) \le f(m)$, so $f(m) \in \mathrm{Pre}(f)$.*

Step 4 needs $f(m)$ to be an element of $\mathrm{Pre}(f)$, and that is what step 3 provides. It is the second use of the hypothesis that $f$ is order-preserving; the first is in step 1.

**Techniques.** [[tech.double-inclusion]]: $f(m) = m$ is proved as $f(m) \le m$ and $m \le f(m)$. [[tech.define-the-smallest-such-object]]: $m$ is the least pre-fixed point, defined as an infimum.

**Where else.** [[grp.order.knaster-tarski.proof-meet-of-the-pre-fixed-points]] is this proof; [[grp.order.false-fixed-point-without-hypotheses]] shows step 3 failing for a map that is not order-preserving.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.10 form=true-false marking=rule level=2 check=attacked -->
**Exercise 10.** True or false?

(a) Every chain is a lattice. (b) Every lattice has a least element. (c) A sublattice of a complete lattice is complete. (d) The image of a lattice homomorphism $f \colon L \to M$ is a sublattice of $M$. (e) Every subset of a chain is a sublattice of it. (f) For subsets $S, T$ of a complete lattice, $S \le T$ if and only if $\bigvee S \le \bigwedge T$. (g) For subsets $S, T$ of a poset, if $S \le T$ then $S \cap T$ has at most one element.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True. (e) True. (f) True. (g) True.

(a) In a chain any two elements are comparable. If $x \le y$, then $x$ is a lower bound of $\lbrace x, y \rbrace$ and every lower bound lies below $x$, so $x$ is the infimum; dually $y$ is the supremum. So $x \wedge y = \min(x, y)$ and $x \vee y = \max(x, y)$.

(b) $(\mathbb{Z}, \le)$ is a chain, so a lattice by (a), and has no least element.

(c) The positive integers form a sublattice of $(\mathbb{N}, \mid)$, which is complete, and they are not complete ([[x.grp.order.lattice.02]]).

(d) Let $u = f(x)$ and $v = f(y)$ be in the image. Then $u \wedge v = f(x) \wedge f(y) = f(x \wedge y)$, which is in the image, and the same for joins.

(e) Let $Q$ be a subset of a chain and $x, y \in Q$. By (a), $x \wedge y$ and $x \vee y$ are $x$ and $y$ in some order, so they lie in $Q$.

(f) Suppose $S \le T$. Each $t \in T$ is then an upper bound of $S$, so $\bigvee S \le t$. So $\bigvee S \le T$, that is, $\bigvee S$ is a lower bound of $T$, and so $\bigvee S \le \bigwedge T$. Conversely, if $\bigvee S \le \bigwedge T$, then for $s \in S$ and $t \in T$, $s \le \bigvee S \le \bigwedge T \le t$. This includes the cases $S = \varnothing$ or $T = \varnothing$. Write $0$ and $1$ for the least and greatest elements of the complete lattice ([[grp.order.complete-lattice]], statement 3). If $S = \varnothing$, then $\varnothing \le T$ always holds, and so does $\bigvee \varnothing = 0 \le \bigwedge T$. If $T = \varnothing$, then $S \le \varnothing$ always holds, and so does $\bigvee S \le \bigwedge \varnothing = 1$.

(g) If $x, y \in S \cap T$, then $x \in S$ and $y \in T$ give $x \le y$, and $y \in S$ and $x \in T$ give $y \le x$. So $x = y$ by antisymmetry.

**Techniques.** None from the registry. Part (f) makes the move of testing against a bound: to show $\bigvee S \le \bigwedge T$, show that $\bigvee S$ lies below each element of $T$, and that because each element of $T$ lies above each element of $S$. This move is not yet in the registry (see Techniques in this lesson).

**Where else.** [[grp.order.lattice-inequalities.proof-test-against-the-bound]] makes the same move; part (d) is the analogue for lattices of the fact that the image of a group homomorphism is a subgroup, and [[grp.order.sublattice-and-homomorphism]] treats the other properties of homomorphisms.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Write $C_{12}$ additively as $\mathbb{Z}/12\mathbb{Z}$, and let $f(x) = 2x$. Define maps of $\operatorname{Sub}(C_{12})$ to itself by $\varphi(H) = f(H) = \lbrace 2h : h \in H \rbrace$ and $\psi(H) = f^{-1}(H) = \lbrace x : 2x \in H \rbrace$. Find all fixed points of $\varphi$ and of $\psi$, and the least and greatest fixed point of each.

<details>
<summary>Solution</summary>

**Answer.** Name each subgroup by its order: $\langle 12/d \rangle$ has order $d$. Fixed points of $\varphi$: the subgroups of orders $1$ and $3$; least $\lbrace 0 \rbrace$, greatest $\lbrace 0, 4, 8 \rbrace$. Fixed points of $\psi$: the subgroups of orders $4$ and $12$; least $\lbrace 0, 3, 6, 9 \rbrace$, greatest $C_{12}$.

$f$ is a homomorphism, so $\varphi$ and $\psi$ are order-preserving maps of $\operatorname{Sub}(C_{12})$ to itself ([[grp.order.maps-induced-on-subgroups]]), and $\operatorname{Sub}(C_{12})$ is a finite lattice, a copy of $D(12)$ ([[grp.order.subgroups-of-cyclic-as-divisors]]). So the least fixed point is reached by applying the map repeatedly from $\lbrace 0 \rbrace$, and the greatest from $C_{12}$ ([[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]).

$\varphi$ on each subgroup, by orders: $1 \mapsto 1$; $\lbrace 0, 6 \rbrace \mapsto \lbrace 0 \rbrace$, so $2 \mapsto 1$; $\lbrace 0, 4, 8 \rbrace \mapsto \lbrace 0, 8, 4 \rbrace$, so $3 \mapsto 3$; $\lbrace 0, 3, 6, 9 \rbrace \mapsto \lbrace 0, 6 \rbrace$, so $4 \mapsto 2$; the even residues go to $\lbrace 0, 4, 8 \rbrace$, so $6 \mapsto 3$; $C_{12}$ goes to the even residues, so $12 \mapsto 6$. The fixed points are the orders $1$ and $3$. Iterating from the top: $C_{12} \mapsto$ order $6 \mapsto$ order $3$, which is fixed; from the bottom, $\lbrace 0 \rbrace$ is already fixed.

$\psi$, by orders: $\lbrace x : 2x = 0 \rbrace = \lbrace 0, 6 \rbrace$, so $1 \mapsto 2$; $\lbrace x : 2x \in \lbrace 0, 6 \rbrace \rbrace = \lbrace 0, 3, 6, 9 \rbrace$, so $2 \mapsto 4$; $2x \in \lbrace 0, 4, 8 \rbrace$ means that $2x$ is a multiple of $4$ modulo $12$, that is, $x$ is even, so $\psi(\lbrace 0, 4, 8 \rbrace) = \lbrace 0, 2, 4, 6, 8, 10 \rbrace$ and $3 \mapsto 6$; $2x$ is even, and the even elements of $\lbrace 0, 3, 6, 9 \rbrace$ are $0, 6$, so $\psi(\lbrace 0, 3, 6, 9 \rbrace) = \psi(\lbrace 0, 6 \rbrace) = \lbrace 0, 3, 6, 9 \rbrace$ and $4 \mapsto 4$; the even residues contain every $2x$, so $6 \mapsto 12$; and $12 \mapsto 12$. The fixed points are the orders $4$ and $12$. Iterating from the bottom: $\lbrace 0 \rbrace \mapsto \lbrace 0, 6 \rbrace \mapsto \lbrace 0, 3, 6, 9 \rbrace$, which is fixed.

The fixed points of $\varphi$ are the subgroups on which doubling is onto, those of odd order; the greatest is the image of the powers of $f$ once they stop shrinking. The least fixed point of $\psi$ is the union of the kernels of the powers of $f$, the elements killed by some power of $2$.

**Techniques.** [[tech.iterate-until-the-chain-stabilises]]: the least and greatest fixed points are found by iterating from the bottom and from the top of a finite lattice until the values stop changing.

**Where else.** [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]; [[x.grp.order.lattice.12]]; [[grp.series.fitting-lemma]], where the kernels and images of the powers of an endomorphism are iterated until they stop changing.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.12 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 12.** For a group $G$, let $\delta(H) = [H, H]$, the derived subgroup of $H$, for $H \in \operatorname{Sub}(G)$. (a) Show that $\delta$ is an order-preserving map of $\operatorname{Sub}(G)$ to itself. (b) For $G = S_4$ and for $G = A_5$, find all fixed points of $\delta$, and its least and greatest fixed points.

<details>
<summary>Solution</summary>

**Answer.** (b) For $S_4$: the only fixed point is $\lbrace e \rbrace$, which is both least and greatest. For $A_5$: the fixed points are $\lbrace e \rbrace$, the least, and $A_5$, the greatest.

(a) $[H, H]$ is generated by the commutators $h^{-1} k^{-1} h k$ with $h, k \in H$ ([[grp.solvable.derived-subgroup]]). These lie in $H$, so $[H, H] \le H$. If $H \le K$, every generator of $[H, H]$ is a commutator of elements of $K$, so lies in $[K, K]$, and $[H, H] \le [K, K]$.

(b) Since $\delta(H) \le H$ for every $H$, every subgroup is pre-fixed, and the least fixed point is the infimum of all subgroups, $\lbrace e \rbrace$, which is fixed since $[\lbrace e \rbrace, \lbrace e \rbrace] = \lbrace e \rbrace$. The post-fixed points are the $H$ with $H \le [H, H]$; with $[H, H] \le H$ these are the subgroups with $[H, H] = H$, the *perfect* subgroups, and they are exactly the fixed points. The greatest fixed point is the join of all perfect subgroups.

*$S_4$.* Iterate from the top: $[S_4, S_4] = A_4$, $[A_4, A_4] = V$, the normal subgroup of order $4$, and $[V, V] = \lbrace e \rbrace$ because $V$ is abelian ([[grp.zoo.s4]]). The finite lattice $\operatorname{Sub}(S_4)$ is iterated from its top element until the value is fixed, which gives the greatest fixed point ([[grp.order.knaster-tarski.proof-iterate-from-the-bottom]], dualised): it is $\lbrace e \rbrace$. Since it is also the least fixed point, it is the only one. So $S_4$ has no perfect subgroup other than $\lbrace e \rbrace$.

*$A_5$.* $[A_5, A_5]$ is a normal subgroup of $A_5$, and it is not $\lbrace e \rbrace$ because $A_5$ is not abelian. $A_5$ is simple ([[grp.zoo.a5]]), so $[A_5, A_5] = A_5$: $A_5$ is perfect and is the greatest fixed point. Every proper subgroup of $A_5$ is one of: cyclic, of order $1, 2, 3$ or $5$; a copy of $V_4$; a copy of $S_3$; a dihedral group of order $10$; a copy of $A_4$ ([[grp.zoo.a5]]). The abelian ones have trivial derived subgroup. $[S_3, S_3] = A_3$ has order $3$; the derived subgroup of the dihedral group of order $10$ is its rotation subgroup of order $5$; $[A_4, A_4]$ has order $4$. In each case $[H, H] \ne H$ unless $H = \lbrace e \rbrace$. So the fixed points are $\lbrace e \rbrace$ and $A_5$.

**Techniques.** [[tech.iterate-until-the-chain-stabilises]]: the derived series $S_4 > A_4 > V > \lbrace e \rbrace$ is the iteration from the top, and it stops at the greatest fixed point.

**Where else.** [[x.grp.order.lattice.11]]; [[grp.solvable.derived-series]], where this iteration defines solubility; [[grp.order.acc-iff-maximal-condition]].

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $A$ and $B$ be sets, and let $f \colon A \to B$ and $g \colon B \to A$ be injective maps. Prove that there is a bijection from $A$ to $B$.

<details>
<summary>Solution</summary>

The idea is to split $A$ into a part $X$ on which $f$ is used and the rest, on which $g^{-1}$ is used. For the pieces to fit, the rest $A \setminus X$ must be exactly the image under $g$ of the part of $B$ that $f(X)$ misses. That condition says $X$ is a fixed point of a map on subsets.

For $X \subseteq A$ let

$$\Phi(X) = A \setminus g(B \setminus f(X)) .$$

*$\Phi$ is order-preserving on $\mathcal{P}(A)$.* If $X \subseteq Y$ then $f(X) \subseteq f(Y)$, so $B \setminus f(X) \supseteq B \setminus f(Y)$, so $g(B \setminus f(X)) \supseteq g(B \setminus f(Y))$, and taking complements in $A$ reverses the inclusion once more: $\Phi(X) \subseteq \Phi(Y)$.

$\mathcal{P}(A)$ is a complete lattice ([[grp.order.eg-power-set-lattice]]), so by [[grp.order.knaster-tarski]] $\Phi$ has a fixed point $X$:

$$X = A \setminus g(B \setminus f(X)), \qquad \text{that is,} \qquad A \setminus X = g(B \setminus f(X)) .$$

Write $Y = B \setminus f(X)$. Because $g$ is injective, $g$ restricted to $Y$ is a bijection from $Y$ onto $g(Y) = A \setminus X$; let $k \colon A \setminus X \to Y$ be its inverse. Define $h \colon A \to B$ by $h(a) = f(a)$ for $a \in X$ and $h(a) = k(a)$ for $a \in A \setminus X$.

*$h$ is injective.* On $X$ it is $f$, which is injective; on $A \setminus X$ it is $k$, a bijection onto $Y$, so injective. An element of $X$ and an element of $A \setminus X$ have images in $f(X)$ and in $Y = B \setminus f(X)$, which are disjoint, so their images differ.

*$h$ is surjective.* $h(X) = f(X)$ and $h(A \setminus X) = k(A \setminus X) = Y = B \setminus f(X)$. Together these are all of $B$.

So $h$ is a bijection. The construction makes no choices: the fixed point is given by the theorem, for instance as the least one, $\bigcap \lbrace X : \Phi(X) \subseteq X \rbrace$. $\blacksquare$

**Techniques.** None from the registry. The move is to recast the object wanted (here the set $X$) as a fixed point of an order-preserving map on a complete lattice and let the fixed-point theorem produce it; it is not yet in the registry (see Techniques in this lesson).

**Where else.** [[grp.order.knaster-tarski]]; [[x.grp.order.lattice.11]] and [[x.grp.order.lattice.12]], where the fixed points are computed instead of produced.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.14 form=prove marking=judged level=2 check=attacked -->
**Exercise 14.** In a poset with a least element $0$, an *atom* is an element that covers $0$; in a poset with a greatest element $1$, a *coatom* is an element covered by $1$.

(a) Let $G$ be a finite group. Prove that the atoms of $\operatorname{Sub}(G)$ are exactly the subgroups of prime order.
(b) Prove that $\operatorname{Sub}(\mathbb{Z})$ has no atoms, and find its coatoms.

<details>
<summary>Solution</summary>

(a) Let $H$ have prime order $p$. By Lagrange's theorem the subgroups of $H$ have order $1$ or $p$, so they are $\lbrace e \rbrace$ and $H$; and $H \ne \lbrace e \rbrace$. So nothing lies strictly between $\lbrace e \rbrace$ and $H$: $H$ is an atom.

Conversely let $H$ be an atom. Then $H \ne \lbrace e \rbrace$; choose $h \in H$ with $h \ne e$. Then $\lbrace e \rbrace < \langle h \rangle \le H$, so $\langle h \rangle = H$, because $H$ covers $\lbrace e \rbrace$. So $H$ is cyclic, of some finite order $n > 1$. Let $p$ be a prime dividing $n$. $H$ has an element of order $p$ ([[grp.foundations.order-of-power]]: $h^{n/p}$ has order $p$), which generates a subgroup $K$ with $\lbrace e \rbrace < K \le H$. Again $K = H$, so $n = p$, a prime.

(b) The subgroups of $\mathbb{Z}$ are the $n\mathbb{Z}$, $n \in \mathbb{N}$, with least element $\lbrace 0 \rbrace = 0\mathbb{Z}$. Let $n\mathbb{Z} \ne \lbrace 0 \rbrace$, so $n \ge 1$. Then $2n\mathbb{Z}$ is a subgroup with $\lbrace 0 \rbrace < 2n\mathbb{Z} < n\mathbb{Z}$: it contains $2n \ne 0$, and it does not contain $n$, since $n = 2nk$ would need $2k = 1$. So no subgroup covers $\lbrace 0 \rbrace$, and there are no atoms. The coatoms are the subgroups covered by $\mathbb{Z}$, that is, the maximal subgroups, which are the $p\mathbb{Z}$ for $p$ prime ([[grp.order.eg-maximal-subgroups-of-z]]).

**Techniques.** [[tech.choose-an-extremal-object]]: in (a), an atom is a minimal non-trivial subgroup, and minimality forces it to equal every non-trivial subgroup it contains, first $\langle h \rangle$ and then a subgroup of prime order.

**Where else.** [[grp.order.eg-minimal-subgroups-of-s3]]; [[grp.order.eg-groups-without-maximal-subgroups]], where coatoms are missing instead of atoms.

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** In a lattice with least element $0$ and greatest element $1$, a *complement* of $x$ is an element $y$ with $x \wedge y = 0$ and $x \vee y = 1$.

(a) Find all complements of $T_{12} = \langle (1\,2) \rangle$ in $\operatorname{Sub}(S_3)$. For which of them, $K$, is every element of $S_3$ a product $hk$ with $h \in T_{12}$ and $k \in K$?
(b) The same for $\langle a \rangle$ in $\operatorname{Sub}(V_4)$, $V_4 = \lbrace e, a, b, ab \rbrace$.

<details>
<summary>Solution</summary>

**Answer.** (a) $T_{13}$, $T_{23}$ and $A_3$; only for $A_3$ is $T_{12} K = S_3$. (b) $\langle b \rangle$ and $\langle ab \rangle$; for both, $\langle a \rangle K = V_4$.

(a) Three subgroups are not complements: $\lbrace e \rbrace$, whose join with $T_{12}$ is $T_{12} \ne S_3$, and $T_{12}$ and $S_3$, whose meet with $T_{12}$ is $T_{12} \ne \lbrace e \rbrace$. Each of $T_{13}$, $T_{23}$, $A_3$ meets $T_{12}$ in $\lbrace e \rbrace$ and generates $S_3$ with it, by the pair. So the complements are these three. By the product formula ([[grp.cosets.product-formula]]), $|T_{12} K| = |T_{12}| |K| / |T_{12} \cap K|$, which is $2 \cdot 2 / 1 = 4$ for $K = T_{13}, T_{23}$ and $2 \cdot 3 / 1 = 6$ for $K = A_3$. So only $A_3$ gives every element of $S_3$.

(b) The subgroups of $V_4$ other than $\lbrace e \rbrace$, $\langle a \rangle$ and $V_4$ are $\langle b \rangle$ and $\langle ab \rangle$; each meets $\langle a \rangle$ in $\lbrace e \rbrace$ and generates $V_4$ with it. The other three are not complements, as in (a). For both complements, $|\langle a \rangle K| = 2 \cdot 2 / 1 = 4 = |V_4|$.

In $V_4$ every subgroup is normal, so $\langle a \rangle K$ is a subgroup and is the join; in $S_3$, $T_{12} T_{13}$ is not a subgroup. A lattice complement is a complement in the sense of groups ([[grp.products.complement]]) only when the product is the whole group, as it is when one of the two is normal.

**Techniques.** None from the registry. The solution lists the subgroups, tests the two conditions, and counts products with the product formula.

**Where else.** [[grp.order.false-lattice-complement-is-group-complement]]; [[grp.order.false-complemented-means-squarefree-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.order.lattice.16 form=explore marking=judged level=4 check=attacked,script -->
**Exercise 16.** (a) Up to isomorphism, how many lattices have $n$ elements, for $n = 1, 2, 3, 4, 5$? Draw them. Is there a pattern, and does it continue to $n = 6$? (b) Which of them are isomorphic to $D(m)$ for some $m$, and so to the subgroup lattice of a cyclic group? (c) Which of them are isomorphic to $\operatorname{Sub}(G)$ for a group $G$ you can name?

<details>
<summary>Solution</summary>

**Answer.** (a) $1, 1, 1, 2, 5$. For $n \ge 2$ these are the numbers of posets with $n - 2$ elements; for $n = 6$ that would predict $16$, and the true number is $15$. (b) The chains with $1$ to $5$ elements and the four-element square. (c) Also the five-element lattice with three atoms, $\operatorname{Sub}(V_4)$; three of the five-element lattices are left.

(a) A non-empty finite lattice has a least element $0$ and a greatest element $1$ ([[grp.order.finite-lattice-is-complete]]), distinct when $n \ge 2$. Let $Q$ be the set of the other $n - 2$ elements, with the induced order. So $L$ is $Q$ with a new bottom and a new top. For $n = 1, 2, 3$ there is only one possibility, a chain. For $n = 4$, $Q$ has two elements, comparable (a chain of four) or not (the *square*: $0 < a, b < 1$). For $n = 5$, $Q$ is one of the five posets with three elements, and each gives a lattice:

- $Q$ a chain: the chain of five.
- $Q$ an antichain: $M_3$, with three atoms, each covered by $1$.
- $Q = \lbrace a < b \rbrace$ with $c$ incomparable to both: the *pentagon* $N_5$, $0 < a < b < 1$ and $0 < c < 1$.
- $Q$ with one element below two incomparable ones: a square with an extra element at the bottom.
- $Q$ with two incomparable elements below a third: a square with an extra element at the top.

In each case one checks that two elements of $Q$ have a least upper bound in $Q \cup \lbrace 1 \rbrace$ and a greatest lower bound in $Q \cup \lbrace 0 \rbrace$; with three elements in $Q$ two incomparable elements have at most one common upper bound in $Q$, and at most one common lower bound, and when there is none, $1$ or $0$ serves. So there are $5$. They are pairwise non-isomorphic: an isomorphism of lattices sends $0$ to $0$ and $1$ to $1$, so it restricts to an isomorphism of the posets $Q$, and the five $Q$ are pairwise non-isomorphic. The pattern "posets with $n - 2$ elements" fails at $n = 6$: the four-element poset with $a, b$ both below $c$ and $d$ gives no lattice, since $a$ and $b$ have two minimal upper bounds ([[grp.order.false-bounded-pairs-have-suprema]]); the other $15$ posets with four elements do give lattices.

(b) $D(m) \cong \operatorname{Sub}(C_m)$ ([[grp.order.subgroups-of-cyclic-as-divisors]]). If $m = p_1^{a_1} \cdots p_k^{a_k}$, then $D(m)$ has $(a_1 + 1) \cdots (a_k + 1)$ elements. At most $5$ elements leaves: $m = 1$; $m = p^a$ with $a \le 4$, a chain of $a + 1$; $m = pq$ with $p \ne q$, the square $\lbrace 1, p, q, pq \rbrace$. The five-element lattices other than the chain are not divisor lattices.

(c) $\operatorname{Sub}(V_4)$ is $M_3$. That leaves $N_5$ and the two squares with an extra element. A reader may go on to show that none of these three is the subgroup lattice of any group, by finding all groups with exactly five subgroups; this is [[grp.order.false-every-lattice-is-a-subgroup-lattice]].

**Techniques.** [[tech.tabulate-and-guess]]: the counts for $n \le 5$ suggest a rule, which is then tested at $n = 6$ and fails. [[tech.read-the-hasse-diagram]]: bounds in each candidate are read off its diagram.

**Where else.** [[x.grp.order.poset.10]], which classifies the posets with four elements; [[grp.order.false-every-lattice-is-a-subgroup-lattice]]; [[grp.order.pentagon-criterion]], where $N_5$ and $M_3$ return.

</details>

## Techniques in this lesson

**[[tech.define-the-smallest-such-object]]: define the object as the smallest one of its kind, and get its existence from closure under infima.** Used in [[grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds]] (the supremum as the infimum of the upper bounds), in [[grp.order.knaster-tarski.proof-meet-of-the-pre-fixed-points]] (the least fixed point as the infimum of the pre-fixed points), and in Exercises 7 and 9. Where else: [[grp.foundations.generated-subgroup]]; [[grp.cosets.normal-closure]]; [[grp.order.intersection-structure]].

**[[tech.dualise-the-statement]]: exchange $\le$ with $\ge$ and meet with join.** Used throughout the proofs for the second half of each statement: the join laws in [[grp.order.lattice.proof-order-to-operations-and-back]], the second distributive inequality, statement 2 of [[grp.order.complete-lattice]], the greatest fixed point in Proof A of [[grp.order.knaster-tarski]], and in Exercise 3. Where else: [[grp.order.extremal-elements]]; [[grp.order.isomorphism-invariants]].

**[[tech.double-inclusion]]: show two elements equal by showing each below the other.** Used in Proof A of [[grp.order.knaster-tarski]] ($f(m) \le m$ and $m \le f(m)$), in Exercise 1 (the join equals $K_1$) and in Exercise 9. Where else: [[grp.order.supremum.proof-two-least-upper-bounds-agree]].

**[[tech.iterate-until-the-chain-stabilises]]: apply the map repeatedly and stop where the chain stops.** Used in [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]], in Exercise 11 and in Exercise 12 (the derived series). Where else: [[grp.order.acc-iff-maximal-condition]]; [[grp.series.fitting-lemma]]; Proof B of [[grp.order.bourbaki-witt]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used in [[grp.order.false-fixed-point-without-hypotheses]] (completeness; order-preservation), [[grp.order.false-nonempty-infima-suffice]] (the empty subset), [[grp.order.false-meets-suffice]] (the greatest element) and [[grp.order.false-bounded-lattice-is-complete]] (finiteness). Where else: [[grp.order.false-unique-maximal-is-greatest]].

**[[tech.read-the-hasse-diagram]]: read bounds off the upward paths of a diagram.** Used in Exercises 4 and 16. Where else: [[grp.order.eg-hasse-diagrams]].

**[[tech.choose-an-extremal-object]].** Used in Exercise 14(a), where an atom, being minimal among non-trivial subgroups, equals each non-trivial subgroup it contains. Where else: [[grp.order.finite-poset-has-maximal]].

**[[tech.tabulate-and-guess]].** Used in Exercise 16, where the counts of small lattices suggest a rule that the next case breaks. Where else: [[x.grp.order.poset.10]].

Exercises 2, 5, 6, 8, 10, 13 and 15 use none of these; each says so in its solution, with what it does instead.

Three moves of this lesson have no entry in the registry or in this cluster's proposals. *Test against the bound*: to show that a join lies below something, show that each joinand does; to show that something lies below a meet, show that it lies below each term. It is the whole of [[grp.order.lattice-inequalities.proof-test-against-the-bound]], and it is used in [[grp.order.finite-lattice-is-complete.proof-induct-on-the-number-of-elements-joined]] and in Exercise 10(f). *The join as the meet of the upper bounds* is the instance of [[tech.define-the-smallest-such-object]] used in [[grp.order.complete-lattice]]; it may not need an entry of its own. *Produce the object as a least fixed point*: recast the object wanted as a fixed point of an order-preserving map on a complete lattice and let [[grp.order.knaster-tarski]] produce it, as in Exercise 13.

## Connections

- **What the lesson uses.** Suprema, infima and bounds ([[grp.order.supremum]]), the dual order ([[grp.order.poset]]), and what order isomorphisms carry across ([[grp.order.isomorphism-invariants]]). The group examples use subgroups, generated subgroups and Lagrange's theorem.
- **The two descriptions.** [[grp.order.lattice]] makes a lattice an algebra like a group, with two operations and equational laws; [[grp.order.eg-signatures]] places it among the other algebraic structures. Sublattices and lattice homomorphisms are then defined as for groups ([[grp.order.sublattice-and-homomorphism]]), and statement 4 says that a bijection is a lattice isomorphism exactly when it is an order isomorphism, that is, when it and its inverse are both order-preserving. An order-preserving map, even a bijective one, need not be a lattice homomorphism ([[grp.order.false-monotone-is-homomorphism]]).
- **What uses it.** The subgroup lattice ([[grp.order.subgroup-lattice]]) is complete because intersections of subgroups are subgroups ($G$ for the empty family), by statement 1 of [[grp.order.complete-lattice]]; the same theorem makes a complete lattice of every family of subsets of a set $X$ that is closed under intersections of arbitrary subfamilies, the empty subfamily included, whose intersection is taken to be $X$, so that $X$ belongs to the family ([[grp.order.intersection-structure]]). The whole set cannot be left out: $\lbrace \varnothing, \lbrace 1 \rbrace, \lbrace 2 \rbrace \rbrace$ in $\mathcal{P}(\lbrace 1, 2 \rbrace)$ is closed under intersections of non-empty subfamilies, and $\lbrace 1 \rbrace$ and $\lbrace 2 \rbrace$ have no upper bound in it. Such a family is the family of closed sets of a closure operator ([[grp.order.closure-operator]]). The modular and distributive laws ([[grp.order.modular-lattice]], [[grp.order.distributive-lattice]]) ask for equality in the inequalities of [[grp.order.lattice-inequalities]].
- **The same idea elsewhere.** The proof of statement 1 of [[grp.order.complete-lattice]] ([[grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds]]) is how the subgroup generated by a set is defined: the intersection of the subgroups containing it ([[grp.foundations.generated-subgroup]]).
- **Easily confused.** A lattice inside a lattice is not always a sublattice ([[grp.order.false-sublattice-is-subposet-lattice]]): $\operatorname{Sub}(G)$ is a lattice inside $\mathcal{P}(G)$ but need not be a sublattice, because its join need not be the union: for $V_4$ the join of two subgroups of order $2$ is not their union. (The union of two subgroups $H, K$ is a subgroup only when one contains the other: if $h \in H \setminus K$ and $k \in K \setminus H$, then $hk \notin H$, since otherwise $k = h^{-1}(hk) \in H$, and $hk \notin K$, since otherwise $h = (hk)k^{-1} \in K$; so $hk \notin H \cup K$. When one contains the other, the union is the larger of the two, which is their join. Hence $\operatorname{Sub}(G)$ is a sublattice of $\mathcal{P}(G)$ exactly when its subgroups form a chain, as for $C_{p^n}$.) A complement in $\operatorname{Sub}(G)$ is not always a complement in the sense of groups ([[grp.order.false-lattice-complement-is-group-complement]]). The fixed points of an order-preserving map of a complete lattice form a complete lattice, but they need not form a sublattice ([[grp.order.false-fixed-points-form-sublattice]]); for the identity map they do.
- **Contrast.** [[grp.order.knaster-tarski]] and [[grp.order.bourbaki-witt]] both produce fixed points: the first for order-preserving maps on complete lattices, by Proof A from above (the pre-fixed points); the second for maps with $x \le f(x)$ on posets whose chains have suprema, from below, as in Proof B here.

## Check record

**Attack, round 1.** On 5 December 2026 one attacker, given only this file, read the whole lesson, so every unit has been examined and every unit is marked `attacked`. It found no false claim, wrong step, wrong witness or wrong answer. It re-derived every proof and the witness of every false statement, among them the group $A = \langle x \mapsto x + 1, x \mapsto 2x \rangle$ and $H \cap K \cong \mathbb{Z}[\tfrac12]$ in [[grp.order.false-finitely-generated-subgroups-lattice]], and all the exercises; and it confirmed by its own scripts the counts $1, 1, 1, 2, 5$ and $15$ of small lattices, the $30$ subgroups of $S_4$ and $59$ of $A_5$ with their perfect subgroups, Exercises 1, 6(c) and 11, and that the smallest ambient lattice in [[grp.order.false-sublattice-is-subposet-lattice]] has five elements. It raised 6 objections: 2 unclear and 4 nits. The writer re-derived each before acting on it and accepted all 6. None is open and no unit is disputed.

1. **[[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]**, Case 1 (unclear). The sentence "The same argument works when $L$ is infinite but has the ascending chain condition" came straight after the sentence on the greatest fixed point, found by descending from $1$, so it read as covering both; but the ascending chain condition gives only the least fixed point, and the descent needs the descending chain condition. Witness: the complete chain $\lbrace -\infty \rbrace \cup \lbrace \dots, -2, -1, 0 \rbrace$ has the ascending chain condition, $f(n) = n - 1$ with $f(-\infty) = -\infty$ is order-preserving, the iterates $f^n(0) = -n$ from the top never become constant, and the greatest fixed point is $-\infty$. Checked and confirmed: every increasing sequence in that chain is bounded by $0$ and eventually constant, and $-\infty$ is the only fixed point. *Fixed:* Case 1 now says that for infinite $L$ the ascending chain condition makes the climb from $0$ eventually constant and gives the least fixed point, and dually the descending chain condition gives the greatest; it gives this witness to show that the ascending condition alone does not give the greatest. [[grp.order.chain-conditions]] is added to the proof's *Uses* and to `assumes`.
2. **[[x.grp.order.lattice.07]]**, solution (unclear). "The proof needs no case for $U = \varnothing$: then $s = \bigwedge \varnothing$ … and lines A to F still apply" treated an impossible case as possible; were $U$ empty, line D, $s \in U$, would be false. Checked and confirmed: $U$ is never empty, since $\bigwedge \varnothing$ exists by hypothesis, is the greatest element of $P$, and is an upper bound of every $S$. *Fixed:* the solution now says that no separate case is needed because $U$ is never empty, with that reason.
3. **[[grp.order.eg-divisibility-complete]]** (nit). "If $S$ contains $0$, or is infinite, the only common multiple is $0$" was followed by an argument covering only infinite $S$. Checked and confirmed. *Fixed:* the unit now says that $0$ is a common multiple of every set, that if $0 \in S$ a common multiple $u$ satisfies $0 \mid u$, so $u = 0$, and then gives the argument for infinite $S$.
4. **[[x.grp.order.lattice.10]]**, part (f) (nit). The solution said "This includes the cases $S = \varnothing$ or $T = \varnothing$" and then treated only $S = \varnothing$. Checked and confirmed. *Fixed:* it now names the least and greatest elements $0$ and $1$ and treats both cases: $S \le \varnothing$ always holds, and so does $\bigvee S \le \bigwedge \varnothing = 1$.
5. **Front matter**, `assumes` (nit). The reason for [[grp.cosets.lagrange]] cited the solution of Exercise 12 and the false statement on finite subgroups, neither of which uses Lagrange's theorem, and omitted Exercise 6(b), which does; the reason for [[grp.zoo.v4]] omitted Exercise 8; that for [[grp.zoo.s3]] omitted Exercise 3 and [[grp.order.false-lattice-complement-is-group-complement]]. Four ids were cited as justification without being in `assumes`: [[grp.order.eg-two-divisor-sets]] (Exercise 3), [[grp.order.chain-conditions]] (Proof B), [[grp.products.complement]] and [[grp.order.join-of-subgroups]]. Checked and confirmed, and Exercise 16(c) also uses $\operatorname{Sub}(V_4)$. *Fixed:* the three reasons are corrected (the one for [[grp.zoo.v4]] now names Exercises 6, 8, 15 and 16). [[grp.order.eg-two-divisor-sets]] (lesson 04, which says exactly that $\lbrace 1, 2, 3, 4, 9 \rbrace$ has two maximal elements and no greatest), [[grp.order.chain-conditions]] (lesson 06) and [[grp.products.complement]] (another cluster; the order cluster comes after it) are added to `assumes` with reasons. [[grp.order.join-of-subgroups]] belongs to a later lesson of this cluster, so it cannot be assumed: [[grp.order.false-lattice-complement-is-group-complement]] now proves inline what it used, that $HK$ is the join when $HK = KH$ and that $HK = KH$ when one of the two is normal, lists the elements of $T_{12}T_{13}$ and $T_{13}T_{12}$ that differ, and cites the later lesson only as a pointer. Its citation under "Where else" in Exercise 1 is a pointer and stays.
6. **Connections**, "The same idea elsewhere" (nit). It spoke of "Proof A of [[grp.order.complete-lattice]]", which has a single proof. Checked and confirmed. *Fixed:* "The proof of statement 1 of [[grp.order.complete-lattice]]", with the proof's id.

**Units whose text changed after round 1.** For the unclear points (objections 1 and 2): [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]] and [[x.grp.order.lattice.07]]. For the nits (objections 3 to 6): [[grp.order.eg-divisibility-complete]], [[x.grp.order.lattice.10]] and [[grp.order.false-lattice-complement-is-group-complement]]; also the front matter (`assumes`, `checks`), the Connections section and this record. The script gained assertions of the products in [[grp.order.false-lattice-complement-is-group-complement]]. Round 2 examined these changes.

**Attack, round 2.** On 5 December 2026 a second attacker read the five units changed after round 1 ([[grp.order.knaster-tarski.proof-iterate-from-the-bottom]], [[x.grp.order.lattice.07]], [[grp.order.eg-divisibility-complete]], [[x.grp.order.lattice.10]], [[grp.order.false-lattice-complement-is-group-complement]]), the front matter (`assumes` and `connections`) and the Connections section. It confirmed that objections 1 to 6 are resolved, and found nothing wrong in Exercises 7 and 10. It raised 8 objections: 1 error, 1 gap, 3 unclear and 3 nits. The writer re-derived each before acting on it and accepted all 8. None is open and no unit is disputed.

7. **[[grp.order.false-lattice-complement-is-group-complement]]** (gap). "$HK = KH$ holds when $K$ is normal, since $hk = (hkh^{-1})h$" proves only $HK \subseteq KH$. Checked and confirmed. *Fixed:* the unit now also gives $kh = h(h^{-1}kh) \in HK$, so both inclusions are shown.
8. **Connections**, "Easily confused" (error). "$\operatorname{Sub}(G)$ is a lattice inside $\mathcal{P}(G)$ but not a sublattice, because its join is not the union" is false whenever the subgroups of $G$ form a chain, as for $C_{p^n}$, since the union of two nested subgroups is the larger one; and "the fixed points of a map form a complete lattice, not a sublattice" is false for the identity map, whose fixed points are the whole lattice. Checked and confirmed: the union of two subgroups is a subgroup exactly when one contains the other, so $\operatorname{Sub}(G)$ is a sublattice of $\mathcal{P}(G)$ exactly when it is a chain. *Fixed:* "need not be a sublattice", with $V_4$ as the instance and the chain case named; and "need not form a sublattice", with the identity map named as a case where they do.
9. **Connections**, "The two descriptions" (unclear). "For bijections the algebraic and the order notions of isomorphism agree. For maps that are not bijective they do not" cited [[grp.order.false-monotone-is-homomorphism]], whose map $g$ is bijective and order-preserving and not a homomorphism; what agrees is lattice isomorphism with order isomorphism, which asks for the inverse to be order-preserving too. Checked and confirmed. *Fixed:* the item now says that a bijection is a lattice isomorphism exactly when it is an order isomorphism, that is, when it and its inverse are order-preserving, and that an order-preserving map, even a bijective one, need not be a lattice homomorphism.
10. **Connections**, "What uses it" (unclear). "Every intersection-closed family is a complete lattice" omitted that the family must contain the whole set, the intersection of the empty subfamily. Witness: $\lbrace \varnothing, \lbrace 1 \rbrace, \lbrace 2 \rbrace \rbrace$ in $\mathcal{P}(\lbrace 1, 2 \rbrace)$ is closed under intersections of non-empty subfamilies, and $\lbrace 1 \rbrace$, $\lbrace 2 \rbrace$ have no upper bound in it. Checked and confirmed; the front-matter reason for this connection already had the condition. *Fixed:* the item now asks for closure under intersections of arbitrary subfamilies, the empty one included, so that the whole set belongs to the family, and gives the witness. The script asserts the witness.
11. **[[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]**, title (unclear). "Proof B of statements 1 and 2, for a finite lattice, or a map that preserves suprema of increasing sequences" overclaimed: preserving suprema of increasing sequences gives statement 1 only, and statement 2 needs infima of decreasing sequences; and the title left out the chain conditions of Case 1. The attacker's support was the round-1 witness, $f(n) = n - 1$ on $\lbrace -\infty \rbrace \cup \lbrace \dots, -1, 0 \rbrace$, which preserves suprema of increasing sequences while the descent from the top never stops. Re-derived: the objection to the title stands, but that witness shows less than claimed, since there $f$ also preserves infima of decreasing sequences and the infimum $-\infty$ of the descent is the greatest fixed point. A witness for the claim is the example after the proof with its order reversed: the chain $\bot' < \bot < \cdots < -1 < 0$ with $f(n) = n - 1$, $f(\bot) = f(\bot') = \bot'$ has the ascending chain condition, so $f$ preserves suprema of increasing sequences, but the descent from $0$ has infimum $\bot$, which is not fixed. *Fixed:* the title now reads "Proof B of statement 1 (and dually of statement 2), for a finite lattice, a lattice with the ascending chain condition, or a map that preserves suprema of increasing sequences (dually: the descending chain condition, or a map that preserves infima of decreasing sequences)"; the id is unchanged. The proof now ends by showing that under the ascending chain condition every order-preserving map preserves suprema of increasing sequences, so that this part of Case 1 is a special case of Case 2; the reversed example is added after the proof; and Case 1 now says that the ascending chain condition does not make the descent stop, and that in its witness the infimum of the descent is still the greatest fixed point.
12. **[[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]**, the round-1 witness (nit). The proof fixes $0$ as the least element and $c_n = f^n(0)$, while the witness wrote "$f^n(0) = -n$ from the top", where $0$ is the top. Checked and confirmed. *Fixed:* "the iterates of $f$ from the top element, the integers $0, -1, -2, \dots$".
13. **[[grp.order.eg-divisibility-complete]]** (nit). "So the supremum of the set of primes is $0$, and $\bigvee \varnothing = 1$": the second does not follow from what precedes it; the claim that a finite set of positive integers has the least common multiple as supremum was asserted, not derived; and "$s \le u$" meant the usual order in a unit where $\le$ means divisibility. Checked and confirmed. *Fixed:* the paragraph is now three cases. $\bigvee \varnothing = 1$ is derived from $U(\varnothing) = \mathbb{N}$ and $\langle \mathbb{N} \rangle = \mathbb{Z} = 1\mathbb{Z}$; for a non-empty finite set of positive integers the supremum is the iterated join of statement 1 of [[grp.order.finite-lattice-is-complete]], each join of two positive integers being their least common multiple by [[grp.order.eg-number-orders]]; and the argument for infinite sets says "in the usual order of numbers". The script's instances gain $\bigvee \varnothing = 1$, $\bigwedge \varnothing = 0$ and the supremum of a three-element set.
14. **Front matter**, `assumes` (nit). (a) The reason for [[grp.order.eg-number-orders]] omitted Exercise 3 and spoke of two positive integers, though [[grp.order.eg-divisibility-complete]] quotes it for any two numbers; (b) the reason for [[grp.foundations.subgroups-of-cyclic]] omitted Exercise 14(b); (c) [[grp.order.false-bounded-pairs-have-suprema]] is cited in [[grp.order.eg-finite-divisor-sets]], [[grp.order.eg-two-tops-over-n]], Exercise 4 and, as a reason, Exercise 16(a), but was not in `assumes`. Checked and confirmed; [[grp.order.eg-number-orders]] does treat any two numbers, $0$ included. *Fixed:* reasons (a) and (b) are amended, and [[grp.order.false-bounded-pairs-have-suprema]] (lesson 04) is added to `assumes` with its reason.

**Units whose text changed after round 2.** [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]] (objections 11 and 12), [[grp.order.eg-divisibility-complete]] (objection 13) and [[grp.order.false-lattice-complement-is-group-complement]] (objection 7); also the front matter (`assumes`, `checks`), the Connections section (objections 8, 9 and 10) and this record. The script gained the witness of objection 10 and the new instances of objection 13. Round 3 examined these changes.

**Attack, round 3.** On 5 December 2026 a third attacker read the three units changed after round 2 ([[grp.order.knaster-tarski.proof-iterate-from-the-bottom]], with its title, its cases, its closing remark, the two examples after it and the paragraph comparing the proofs; [[grp.order.eg-divisibility-complete]]; [[grp.order.false-lattice-complement-is-group-complement]]), the front matter (`assumes` and `connections`) and the Connections section. It found no error and no gap. It confirmed the new witness, the chain $\bot' < \bot < \cdots < -1 < 0$ with $f(n) = n - 1$ and $f(\bot) = f(\bot') = \bot'$, in every respect; the three cases of [[grp.order.eg-divisibility-complete]]; the statement on complements; the claims of the Connections section; and that objections 7 to 14 are resolved. It raised 7 objections: 1 unclear and 6 nits. The writer re-derived each before acting on it and accepted all 7. None is open and no unit is disputed.

15. **[[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]**, the reversed example (nit). It said the chain has the ascending chain condition because "an increasing sequence that reaches the integers is bounded by $0$", but boundedness is not the reason: $0 < 1 < 2 < \cdots$ is bounded in the other example and never constant. Checked and confirmed. *Fixed:* once a term is an integer $a_k$, the later terms lie among the finitely many integers from $a_k$ to $0$, and before that they lie in $\lbrace \bot', \bot \rbrace$; so an increasing sequence takes finitely many values and is eventually constant.
16. **[[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]**, the first example after the proof and the comparison paragraph (unclear). "Without one of the two cases the climb can stop short" read as if dropping either hypothesis were enough; in the example none holds, and the climb never stops, since $c_n = n$; what fails is that its supremum $\omega$ is not fixed. "The sequence $f^n(0)$ can stop below the least fixed point" had the same slip. Checked and confirmed. *Fixed:* "When none of these hypotheses holds, the supremum of the climb need not be a fixed point"; the example now says that no hypothesis of Proof B holds there ($L$ is infinite, $0 < 1 < 2 < \cdots$ shows that it lacks the ascending chain condition, and $f$ does not preserve the supremum of that sequence); and the comparison paragraph says "the supremum of the $f^n(0)$ can lie strictly below the least fixed point and fail to be fixed".
17. **[[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]**, references to the examples (nit). Case 1 spoke of "the example after the proof, turned upside down", though that chain is now written out as the second example; and the comparison paragraph said "the example above" though two examples follow the proof. Checked and confirmed. *Fixed:* "the second example after the proof (the chain $\bot' < \bot < \cdots < 0$)" and "the first example above".
18. **Front matter**, the reason for [[grp.order.chain-conditions]] in `assumes` (nit). It named only Case 1 of Proof B, though the ascending chain condition is also used in the remark closing Proof B and in the second example after it. Checked and confirmed. *Fixed:* the reason names both.
19. **Connections**, "What uses it" (nit). "$\operatorname{Sub}(G)$ is complete because intersections of subgroups are subgroups" left out the empty family, which statement 1 of [[grp.order.complete-lattice]] also needs. Checked and confirmed. *Fixed:* "($G$ for the empty family)".
20. **Connections**, "Easily confused" (nit). "The union of two subgroups is a subgroup only when one contains the other" was stated without proof or citation. Checked and confirmed. *Fixed:* the proof is given inline: if $h \in H \setminus K$ and $k \in K \setminus H$, then $hk \in H$ would give $k = h^{-1}(hk) \in H$ and $hk \in K$ would give $h = (hk)k^{-1} \in K$, so $hk \notin H \cup K$; and for the converse, the union of two nested subgroups is the larger one, their join.
21. **Connections**, "Contrast" (nit). It said that the fixed-point theorem works "from above" and that of Bourbaki and Witt "from below", but Proof B of statement 1 iterates from below. Checked and confirmed. *Fixed:* the first by Proof A from above (the pre-fixed points); the second from below, as in Proof B here.

**Units whose text changed after round 3.** [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]] (objections 15, 16 and 17); also the front matter (`assumes`, `checks`), the Connections section (objections 19, 20 and 21) and this record. The changes are wording only: no claim was added except the inline proof of objection 20 and the sentence of objection 16 that no hypothesis of Proof B holds in the first example. The script is unchanged. These changes have not been attacked again. Nothing here has been read by a mathematician.

**Script.** `checks/lattice.py` asserts, by brute force, the concrete claims of the units marked `script`: the pair (the infima and suprema in $D(12)$ and in $\operatorname{Sub}(S_3)$, that they are $\gcd$, $\operatorname{lcm}$, intersection and generated subgroup, that the order is recovered from either operation, and that $T_{12} \cup T_{13}$ is not a subgroup); the examples on subsets (the bounds of $\varnothing, \lbrace 1, 2 \rbrace, \lbrace 2, 3 \rbrace$ in $\mathcal{P}(\lbrace 1, 2, 3, 4 \rbrace)$, the completeness, distributive law and complements in $\mathcal{P}(\lbrace 1, 2, 3 \rbrace)$), on finite divisor sets (each claim about $P_1$ to $P_4$) and on abelian subgroups of $S_3$; the witnesses to the false statements on sublattices (including that no lattice with at most four elements has a subset that is a lattice and not a sublattice, and that one with five has), on monotone maps (both maps), on fixed points, on pairwise meets and on complements (including the elements of $T_{12}T_{13}$ and $T_{13}T_{12}$); and the answers to Exercises 1, 3, 4 (including that no poset with at most six elements is a witness), 5, 6, 11, 12 (the $30$ subgroups of $S_4$ and $59$ of $A_5$, and their derived subgroups), 15 and 16 (the counts $1, 1, 1, 2, 5$ and $15$, the five lattices with five elements, and which are divisor or subgroup lattices). As checks of the theorems on small cases, not of concrete claims, it also confirms statement 1 of [[grp.order.lattice]] on every lattice with at most five elements, statements 2 and 3 for every pair of operations on a set with at most three elements, and the three statements of [[grp.order.knaster-tarski]] and Proof B for every order-preserving map of every lattice with at most five elements. It asserts instances only, which do not earn the mark `script`, of the infima and suprema in $(\mathbb{N}, \mid)$ and of Exercise 14(a) for four groups.
