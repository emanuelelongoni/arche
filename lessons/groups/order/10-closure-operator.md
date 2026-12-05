---
id: lesson.grp.order.closure-operator
title: Intersection-closed families, closure operators and Galois connections
cluster: grp.order
state: draft
assumes:
  - id: grp.order.complete-lattice
    reason: The proof of the theorem on intersection-closed families uses statement 1, that a poset in which every subset has an infimum is a complete lattice whose joins are the infima of the sets of upper bounds; statement 5 of the theorem on closure operators uses the same for a complete lattice in place of the subsets of a set.
  - id: grp.order.lattice
    reason: The remark after the theorem on intersection-closed families, the false statement on unions and Exercise 17 speak of the meet and join of two closed sets and compare them with intersection and union.
  - id: grp.order.supremum
    reason: Proof B of the theorem on Galois connections uses that an element u is an upper bound of a set S exactly when it lies above the supremum of S, and that a set has at most one supremum.
  - id: grp.order.poset
    reason: Interior operators and the order-preserving form of a Galois connection are defined through the dual order, and statement 6 of the theorem on Galois connections is proved by passing to it.
  - id: grp.order.order-preserving-map
    reason: Axiom (C2) of a closure operator asks for an order-preserving map, and statement 1 of the theorem on Galois connections proves that both maps reverse order.
  - id: grp.order.eg-power-set-lattice
    reason: The lesson takes the intersection of the empty family of subsets of X to be X, as that example does, and uses that in the subsets of X the infimum of a family is its intersection.
  - id: grp.order.image-and-preimage
    reason: The false statement on the closure of a union starts from the fact that the image of a union under a map is the union of the images.
  - id: grp.order.knaster-tarski
    reason: Proof B of generation from below identifies the closure of a set as the least fixed point of one round of rules, using Proof A of the fixed-point theorem for the identification and Case 2 of its Proof B for the iteration.
  - id: grp.order.chains-and-antichains
    reason: Chains are non-empty, as that lesson fixes; the theorem on algebraic closure operators and Exercises 9 and 15 rely on it.
  - id: grp.order.union-of-chain-of-subgroups
    reason: The theorem on algebraic closure operators names its statement 1 as the case of subgroups; Exercise 15 uses it.
  - id: grp.order.generated-equivalence
    reason: The equivalence relations on a set are an instance of generation from below, the union of whose stages is the set of pairs joined by zigzags in that proposition; Exercise 4 uses the zigzag description.
  - id: grp.order.maps-induced-on-subgroups
    reason: Statement 1 of that theorem, f(A) <= B iff A <= f^{-1}(B), is the first example of an order-preserving Galois connection here and the starting point of Exercise 14.
  - id: grp.foundations.subgroup
    reason: The subgroups of a group are the first intersection-closed family; generation from below describes them as the subsets closed under product, inverse and the identity.
  - id: grp.foundations.generated-subgroup
    reason: The pair finds a generated subgroup in two ways, and the theorem on generation from below recovers its description by words.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Case 1 of the pair, the solutions of Exercises 1(d) and 2 use that the subgroups of Z are the dZ with d in N and that a subgroup of a cyclic group is cyclic.
  - id: grp.cosets.coset-equality
    reason: The example on cosets uses that a left coset of H containing x is xH.
  - id: grp.cosets.lagrange
    reason: The witness to the false statement on one stage and the solutions of Exercises 2(f) and 12 use that the order of a subgroup of a finite group divides the order of the group.
  - id: grp.cosets.poincare
    reason: The false statement on subgroups of finite index uses the bound on the index of H cap K by the product of the indices of H and K to show that the family is closed under intersections of two members.
  - id: grp.cosets.normal-subgroup
    reason: Normal subgroups are the closed sets of the second instance of generation from below, and the examples on cores and adjoint pairs use them.
  - id: grp.cosets.normal-closure
    reason: Case 2 of the pair, the instance of generation from below for normal subgroups, the example on normal closures and Exercise 2 compute normal closures.
  - id: grp.cosets.core
    reason: The example on cores treats the core as an interior operator, and the example on adjoint pairs makes it the upper adjoint of the inclusion of normal subgroups.
  - id: grp.cosets.centraliser
    reason: The commuting relation gives the centraliser as a Galois map; Exercises 5, 12 and 13 use that C_G(A) is a subgroup and that it reverses inclusion.
  - id: grp.cosets.centre
    reason: The example on the commuting relation and Exercise 12 identify the least centraliser with the centre.
  - id: grp.cosets.product-is-subgroup
    reason: Exercise 5(e) uses that HN is a subgroup when N is normal.
  - id: grp.permutations.conjugation-relabels
    reason: Case 2 of the pair and the solutions of Exercise 2 compute conjugates of cycles by relabelling.
  - id: grp.homs.characteristic-subgroup
    reason: The example on families in a group and Exercise 17 use characteristic subgroups.
  - id: grp.homs.correspondence
    reason: Exercise 14 derives the correspondence of subgroups from the image and preimage maps.
  - id: grp.actions.action
    reason: The example on fixed points and stabilisers and Exercise 18 use an action and its two axioms.
  - id: grp.solvable.derived-subgroup
    reason: Exercise 17 uses derived subgroups to define perfect subgroups.
  - id: grp.solvable.derived-series
    reason: Exercise 17(c) uses the derived series of S_4.
  - id: grp.zoo.s3
    reason: The pair and Exercises 4, 5, 12, 16 and 18 use the subgroups and normal subgroups of S_3.
  - id: grp.zoo.v4
    reason: The false statement on unions uses the subgroups of V_4.
  - id: grp.zoo.d4
    reason: The example on fixed points and Exercises 2 and 12 compute in D_4.
  - id: grp.zoo.q8
    reason: Exercise 12 computes centralisers in Q_8, and Exercise 5 notes that every subgroup of Q_8 is normal.
  - id: grp.zoo.a4
    reason: Exercise 2(f) computes a normal closure in A_4.
  - id: grp.zoo.s4
    reason: The example on normal closures and Exercise 17 compute in S_4.
  - id: grp.zoo.a5
    reason: Exercise 17(c) uses that A_5 is simple and not abelian.
techniques: [tech.define-the-smallest-such-object, tech.generate-from-above-and-from-below, tech.double-inclusion, tech.finitely-many-elements-lie-in-one-member, tech.least-fixed-point, tech.dualise-the-statement, tech.iterate-until-the-chain-stabilises, tech.inverse-is-a-power, tech.enumerate-and-build, tech.build-a-set-to-act-on, tech.drop-a-hypothesis, tech.chase-one-element]
connections:
  - from: grp.order.intersection-structure
    rel: uses
    to: grp.order.complete-lattice
    reason: An intersection-closed family has every infimum, the intersection, with X for the empty subfamily; statement 1 of the theorem on complete lattices then gives every join, as the least closed set containing the union.
  - from: grp.foundations.generated-subgroup
    rel: specialises
    to: grp.order.generated-from-below
    reason: With the rules given by product, inverse and identity, the closed sets are the subgroups and the union of the stages is the set of words in the generators and their inverses.
  - from: grp.order.generated-equivalence
    rel: specialises
    to: grp.order.generated-from-below
    reason: With the rules of reflexivity, symmetry and transitivity on pairs, the closed sets are the equivalence relations and the union of the stages is the set of pairs joined by zigzags.
  - from: grp.order.union-of-chain-of-subgroups
    rel: specialises
    to: grp.order.algebraic-closure-operator
    reason: Statement 1 of the former, that a directed union of subgroups is a subgroup, is the implication from (a) to (b) of the latter for the closure operator that generates subgroups.
  - from: grp.order.generated-from-below.proof-least-fixed-point-of-one-round
    rel: uses
    to: grp.order.knaster-tarski
    reason: The closure of A is the least fixed point of B -> A cup R(B); the rules have finitely many premises, so that map preserves unions of increasing sequences and Case 2 of Proof B of the fixed-point theorem applies.
  - from: grp.order.maps-induced-on-subgroups
    rel: specialises
    to: grp.order.galois-connection
    reason: Statement 1 of the former, f(A) <= B iff A <= f^{-1}(B), says that image and preimage of subgroups are an order-preserving Galois connection.
  - from: grp.order.galois-closure
    rel: illuminates
    to: grp.homs.correspondence
    reason: Statement 6 applied to image and preimage gives an order isomorphism between the subgroups containing the kernel and the subgroups of the image (Exercise 14), which is the correspondence theorem.
  - from: grp.order.convex-sets
    rel: same-idea-as
    to: grp.foundations.generated-subgroup
    reason: The convex hull, like the generated subgroup, is the intersection of all closed sets containing the given set and also everything reached from it by finitely many applications of the defining operation.
  - from: grp.order.eg-topologies-and-sigma-algebras
    rel: contrasts-with
    to: grp.order.union-of-chain-of-subgroups
    reason: Topologies and sigma-algebras are intersection-closed families of families like subgroups, but their operations take infinitely many arguments, and a union of a chain of topologies need not be a topology, while a union of a chain of subgroups is a subgroup.
checks:
  scripts: [checks/closure_operator.py]
  attack: {date: 2026-12-05, objections: 13, open: 0, note: "two rounds: round 1 read the whole lesson and raised 8 (1 error, 1 gap, 2 unclear, 4 nits), all fixed; round 2 read the 7 units changed in round 1 and the front matter, and raised 5 (2 unclear, 3 nits), all resolved; the round-2 changes are wording only (plus one script assertion) and have not been attacked again"}
---

# Intersection-closed families, closure operators and Galois connections

The subgroup generated by a set, the normal closure, the equivalence relation generated by a relation, the convex hull of a set of points: each is the smallest object of some kind containing given data. This lesson isolates what they have in common. The objects of the kind form a family closed under intersection; the passage from the data to the smallest object is a closure operator; and the two descriptions, as an intersection from above and as a set of finite constructions from below, agree whenever the defining operations take finitely many arguments. Galois connections are the commonest source of closure operators in group theory: centralisers, pointwise stabilisers, images and preimages.

Throughout, $X$ is a set and $\mathcal{P}(X)$ is the set of its subsets, ordered by inclusion. For a family $\mathcal{G}$ of subsets of $X$, $\bigcap \mathcal{G}$ is the set of elements of $X$ that lie in every member of $\mathcal{G}$; for the empty family it is $X$, as in [[grp.order.eg-power-set-lattice]]. $\bigcup \mathcal{G}$ is the set of elements lying in some member, $\varnothing$ for the empty family. $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$. Chains are non-empty, as in [[grp.order.chains-and-antichains]]. For a group $G$, $\operatorname{Sub}(G)$ is the set of its subgroups ordered by inclusion, $\operatorname{ncl}_G(S)$ is the normal closure of a subset $S$, the smallest normal subgroup containing it ([[grp.cosets.normal-closure]]), and $\operatorname{core}_G(H)$ is the core of a subgroup $H$, the largest normal subgroup of $G$ inside $H$ ([[grp.cosets.core]]). $D_4 = \langle r, s \rangle$ with $r$ of order $4$, $s$ of order $2$ and $srs = r^{-1}$; as permutations of the corners $1, 2, 3, 4$ of a square, numbered anticlockwise, $r = (1\,2\,3\,4)$ and $s = (2\,4)$. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$.

## Two cases first

<!-- unit: kind=pair id=grp.order.pair-generated-subgroup-and-normal-closure check=attacked,script -->
**Two smallest objects, each found twice.**

*Case 1: the subgroup of $\mathbb{Z}$ generated by $4$ and $6$.*

From above. Every subgroup of $\mathbb{Z}$ is $d\mathbb{Z}$ for exactly one $d \in \mathbb{N}$ ([[grp.foundations.subgroups-of-cyclic]]). The subgroup $0\mathbb{Z} = \lbrace 0 \rbrace$ does not contain $4$, and for $d \ge 1$, $d\mathbb{Z}$ contains $4$ and $6$ exactly when $d$ divides both, that is, when $d = 1$ or $d = 2$. So the subgroups containing $4$ and $6$ are $\mathbb{Z}$ and $2\mathbb{Z}$, and their intersection is $2\mathbb{Z}$.

From below. A subgroup containing $4$ and $6$ is closed under sums and negatives, so it contains every $4a + 6b$ with $a, b \in \mathbb{Z}$. The set of these numbers is itself a subgroup: it contains $0 = 4 \cdot 0 + 6 \cdot 0$, and sums and negatives of such numbers are again of this form. Every $4a + 6b$ is even, and $2 = 4 \cdot (-1) + 6 \cdot 1$, so $2k = 4(-k) + 6k$ for every integer $k$. So the set is $2\mathbb{Z}$.

*Case 2: the normal closure of $(1\,2)$ in $S_3$.*

From above. The normal subgroups of $S_3$ are $\lbrace e \rbrace$, $A_3 = \langle (1\,2\,3) \rangle$ and $S_3$ ([[grp.zoo.s3]]). Only $S_3$ contains $(1\,2)$, so the intersection of the normal subgroups containing $(1\,2)$ is $S_3$.

From below. A normal subgroup containing $(1\,2)$ contains its conjugates. Conjugating $(1\,2)$ by $\sigma$ gives $(\sigma(1)\ \sigma(2))$ ([[grp.permutations.conjugation-relabels]]), so the conjugates are $(1\,2)$, $(1\,3)$ and $(2\,3)$. It is closed under products, and the products of two of these are

$$(1\,2)(1\,2) = e, \qquad (1\,2)(1\,3) = (1\,3\,2), \qquad (1\,3)(1\,2) = (1\,2\,3).$$

So it contains $e$, the three transpositions and the two $3$-cycles: all of $S_3$. One round is not enough: the set $\lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$ of $e$ and the conjugates is not a subgroup, since $(1\,2)(1\,3)$ is not in it.

**Prompt.** In each case one object was found in two ways. Describe the two ways in words that would fit both cases. What property of the subgroups of $\mathbb{Z}$, and of the normal subgroups of $S_3$, makes the first way produce a member of the family? What property of the operations makes the second way stop at a member of the family?

<details>
<summary>What the two cases share</summary>

*From above*: take all members of the family that contain the given set, and intersect them. This produces a member because the family is closed under intersections: an intersection of subgroups is a subgroup, and an intersection of normal subgroups is normal. Being an intersection of all members containing the set, it lies inside each of them; so it is the smallest member containing the set.

*From below*: start from the set and apply the operations of the family (sums and negatives; products, inverses and conjugation) again and again, keeping everything produced. Each operation takes finitely many arguments, so any arguments taken from the accumulated set were all present at some finite stage, and the result is present at the next. So the accumulated set is closed under the operations, and it is a member. Everything produced lies in every member containing the set, so the two ways give the same answer.

The passage from a set to the smallest member containing it is a map on subsets. It enlarges every set, it preserves inclusion, and applying it twice gives nothing new. Such maps are closure operators, and they correspond exactly to families closed under intersection ([[grp.order.closure-operator]]). The description from below is [[grp.order.generated-from-below]].

</details>

## Statements

<!-- unit: kind=theorem id=grp.order.intersection-structure check=attacked -->
**Definition and theorem (intersection-closed families).** A family $\mathcal{F}$ of subsets of $X$ is *intersection-closed* if $\bigcap \mathcal{G} \in \mathcal{F}$ for every subfamily $\mathcal{G} \subseteq \mathcal{F}$, the empty subfamily included. Since $\bigcap \varnothing = X$, this says: $X \in \mathcal{F}$, and the intersection of every non-empty subfamily of $\mathcal{F}$ lies in $\mathcal{F}$. (Such a family is also called a *closure system* or a *Moore family*.) Its members are called the *closed* sets.

Let $\mathcal{F}$ be intersection-closed, ordered by inclusion.

1. $\mathcal{F}$ is a complete lattice. The infimum of a subfamily $\mathcal{G}$ is $\bigcap \mathcal{G}$, and its supremum is
$$\bigvee \mathcal{G} = \bigcap \lbrace C \in \mathcal{F} : \textstyle\bigcup \mathcal{G} \subseteq C \rbrace ,$$
the least member of $\mathcal{F}$ containing the union.
2. Its least element is $\bigcap \mathcal{F}$ and its greatest element is $X$.
3. For every $A \subseteq X$ the set $\bigcap \lbrace C \in \mathcal{F} : A \subseteq C \rbrace$ is the least member of $\mathcal{F}$ containing $A$.

The join of two members need not be their union, so $\mathcal{F}$ is a lattice inside $\mathcal{P}(X)$ that is in general not a sublattice ([[grp.order.false-closure-of-union]]). If $\mathcal{F}$ is finite, it is enough to check that $X \in \mathcal{F}$ and that $C \cap D \in \mathcal{F}$ for any two members, since a non-empty finite intersection is reached two sets at a time. For an infinite family that is not enough ([[grp.order.false-finite-index-intersections]]).

<!-- unit: kind=theorem id=grp.order.closure-operator check=attacked -->
**Definition and theorem (closure operators).** Let $P$ be a poset. A *closure operator* on $P$ is a map $c \colon P \to P$ such that for all $x, y \in P$:

- (C1) $x \le c(x)$;
- (C2) if $x \le y$ then $c(x) \le c(y)$;
- (C3) $c(c(x)) = c(x)$.

An element $x$ is *closed* if $c(x) = x$. An *interior operator* on $P$ is a closure operator on the dual poset $P^{\mathrm{op}}$ ([[grp.order.poset]]): $i(x) \le x$, $i$ is order-preserving, and $i(i(x)) = i(x)$. A closure operator *on the set $X$* is a closure operator on $\mathcal{P}(X)$.

1. Let $c$ be a closure operator on $X$ and $\mathcal{F}_c$ the set of its closed sets. Then $\mathcal{F}_c$ is intersection-closed, and for every $A \subseteq X$
$$c(A) = \bigcap \lbrace C \in \mathcal{F}_c : A \subseteq C \rbrace ,$$
so $c(A)$ is the least closed set containing $A$.
2. Let $\mathcal{F}$ be an intersection-closed family on $X$, and put $c_{\mathcal{F}}(A) = \bigcap \lbrace C \in \mathcal{F} : A \subseteq C \rbrace$. Then $c_{\mathcal{F}}$ is a closure operator on $X$, and its closed sets are exactly the members of $\mathcal{F}$.
3. The maps $c \mapsto \mathcal{F}_c$ and $\mathcal{F} \mapsto c_{\mathcal{F}}$ are mutually inverse bijections between the closure operators on $X$ and the intersection-closed families on $X$.
4. In the complete lattice $\mathcal{F}_c$ the join of a subfamily $\mathcal{G}$ is $c\bigl(\bigcup \mathcal{G}\bigr)$.
5. The same holds with $\mathcal{P}(X)$ replaced by any complete lattice $L$: closure operators on $L$ correspond to the subsets $M \subseteq L$ that contain the infimum of each of their subsets (the empty subset included, whose infimum is the greatest element of $L$), by $c \mapsto \lbrace x : c(x) = x \rbrace$ and $M \mapsto \bigl(x \mapsto \bigwedge \lbrace m \in M : x \le m \rbrace\bigr)$. Dually, interior operators on $L$ correspond to the subsets containing the supremum of each of their subsets.

<!-- unit: kind=theorem id=grp.order.generated-from-below check=attacked -->
**Theorem (generation from below, by stages).** A *finitary rule* on $X$ is a pair $(F, x)$ with $F$ a finite subset of $X$ and $x \in X$; it reads "if every element of $F$ is present, then $x$ must be". Let $\mathcal{R}$ be a set of finitary rules on $X$. A subset $B \subseteq X$ is *$\mathcal{R}$-closed* if $x \in B$ whenever $(F, x) \in \mathcal{R}$ and $F \subseteq B$. For $B \subseteq X$ write

$$\mathcal{R}(B) = \lbrace x \in X : (F, x) \in \mathcal{R} \text{ for some } F \subseteq B \rbrace ,$$

so that $B$ is $\mathcal{R}$-closed exactly when $\mathcal{R}(B) \subseteq B$. An operation $\omega \colon X^n \to X$ with $n \ge 1$ arguments gives the rules $(\lbrace a_1, \dots, a_n \rbrace, \omega(a_1, \dots, a_n))$, one for each $(a_1, \dots, a_n) \in X^n$, and a constant $x_0$, an operation with no arguments, gives the rule $(\varnothing, x_0)$. A subset is closed under the operation exactly when it is closed under these rules.

1. The $\mathcal{R}$-closed sets form an intersection-closed family. Let $c$ be its closure operator.
2. For $A \subseteq X$ define the *stages* $A_0 = A$ and $A_{n+1} = A_n \cup \mathcal{R}(A_n)$. Then $A_0 \subseteq A_1 \subseteq A_2 \subseteq \cdots$ and
$$c(A) = \bigcup_{n \in \mathbb{N}} A_n .$$
3. Every element of $c(A)$ lies in $c(F)$ for some finite $F \subseteq A$.

Three instances.

- *Subgroups.* In a group $G$ take the product (two arguments), the inverse (one) and the identity (none). The closed sets are the subsets that contain $e$ and are closed under products and inverses, which are the subgroups ([[grp.foundations.subgroup]]). So $\langle S \rangle$ is the union of the stages of $S$; it is the set of products $x_1 x_2 \cdots x_k$ with $k \ge 0$ and each $x_i \in S$ or $x_i^{-1} \in S$, the empty product being $e$ ([[grp.foundations.generated-subgroup]]).
- *Normal subgroups.* Add, for each $g \in G$, the operation $x \mapsto g x g^{-1}$. The closed sets are the normal subgroups ([[grp.cosets.normal-subgroup]]), and $\operatorname{ncl}_G(S)$ is the set of products of conjugates of elements of $S$ and of their inverses.
- *Equivalence relations.* On $X = Y \times Y$ take the rules $(\varnothing, (y, y))$, $(\lbrace (y, z) \rbrace, (z, y))$ and $(\lbrace (x, y), (y, z) \rbrace, (x, z))$ for all $x, y, z \in Y$. The closed sets are the equivalence relations on $Y$, the closure of a relation is the equivalence relation it generates, and the pairs in the union of the stages are those joined by zigzags ([[grp.order.generated-equivalence]]). Transitivity is a rule with two premises that is not an operation defined on all pairs of pairs, which is why the theorem is stated for rules.

The descriptions of $\langle S \rangle$ and of $\operatorname{ncl}_G(S)$ by products are proved at the end of [[grp.order.generated-from-below.proof-the-union-of-the-stages-is-closed]]; the description of the generated equivalence relation by zigzags is proved in [[grp.order.generated-equivalence]].

<!-- unit: kind=theorem id=grp.order.algebraic-closure-operator check=attacked -->
**Definition and theorem (algebraic closure operators).** A closure operator $c$ on $X$ is *algebraic* (or *finitary*) if for every $A \subseteq X$

$$c(A) = \bigcup \lbrace c(F) : F \subseteq A,\ F \text{ finite} \rbrace .$$

A family $\mathcal{D}$ of subsets of $X$ is *directed* if it is non-empty and any two members lie in a common member. Every chain of subsets is directed, since of two members the larger contains both. For a closure operator $c$ on $X$ the following are equivalent:

- (a) $c$ is algebraic;
- (b) the union of every directed family of closed sets is closed;
- (c) there is a set of finitary rules whose closed sets are exactly the closed sets of $c$.

Each of them implies

- (d) the union of every chain of closed sets is closed.

For the closure operator $S \mapsto \langle S \rangle$ on a group, (b) is statement 1 of [[grp.order.union-of-chain-of-subgroups]]. Not every closure operator is algebraic ([[grp.order.false-every-closure-is-finitary]], [[grp.order.eg-topological-closure]]). The converse of the last implication, from (d) to (a), is also true, but its proof needs a transfinite argument; it is not proved or used here.

<!-- unit: kind=definition id=grp.order.galois-connection check=attacked -->
**Definition and proposition (Galois connections).** Let $P$ and $Q$ be posets. A *Galois connection* between $P$ and $Q$ is a pair of maps $f \colon P \to Q$ and $g \colon Q \to P$ such that for all $x \in P$ and $y \in Q$

$$y \le f(x) \iff x \le g(y) .$$

Both maps then reverse order ([[grp.order.galois-closure]], statement 1).

*From a relation.* Let $X$ and $Y$ be sets and $R \subseteq X \times Y$ a relation; write $x \mathrel{R} y$ for $(x, y) \in R$. For $A \subseteq X$ and $B \subseteq Y$ put

$$\rho(A) = \lbrace y \in Y : a \mathrel{R} y \text{ for every } a \in A \rbrace , \qquad \lambda(B) = \lbrace x \in X : x \mathrel{R} b \text{ for every } b \in B \rbrace .$$

Then $(\rho, \lambda)$ is a Galois connection between $\mathcal{P}(X)$ and $\mathcal{P}(Y)$: both $B \subseteq \rho(A)$ and $A \subseteq \lambda(B)$ say that $a \mathrel{R} b$ for every $a \in A$ and every $b \in B$. Note $\rho(\varnothing) = Y$ and $\lambda(\varnothing) = X$.

*The order-preserving form.* A pair of maps $f \colon P \to Q$ and $g \colon Q \to P$ with

$$f(x) \le y \iff x \le g(y) \qquad \text{for all } x \in P,\ y \in Q$$

is an *adjunction*, or an order-preserving Galois connection; $f$ is the *lower adjoint* and $g$ the *upper adjoint*. It is the same thing as a Galois connection between $P$ and the dual $Q^{\mathrm{op}}$, since $f(x) \le y$ in $Q$ says $y \le f(x)$ in $Q^{\mathrm{op}}$. For a homomorphism $f \colon G \to H$, statement 1 of [[grp.order.maps-induced-on-subgroups]] says that the image map $\operatorname{Sub}(G) \to \operatorname{Sub}(H)$ is lower adjoint to the preimage map.

<!-- unit: kind=theorem id=grp.order.galois-closure check=attacked -->
**Theorem (what a Galois connection gives).** Let $(f, g)$ be a Galois connection between posets $P$ and $Q$.

1. $x \le g(f(x))$ for every $x \in P$ and $y \le f(g(y))$ for every $y \in Q$. Both $f$ and $g$ reverse order.
2. $f \circ g \circ f = f$ and $g \circ f \circ g = g$.
3. $g \circ f$ is a closure operator on $P$, and $f \circ g$ is a closure operator on $Q$.
4. The closed elements of $g \circ f$ are exactly the elements $g(y)$, $y \in Q$, and those of $f \circ g$ are exactly the elements $f(x)$, $x \in P$. The map $f$ sends the closed elements of $P$ bijectively onto the closed elements of $Q$, with inverse $g$, and for closed $x, x'$: $x \le x' \iff f(x') \le f(x)$.
5. If a subset $S$ of $P$ has a supremum $\bigvee S$ in $P$, then $f(\bigvee S)$ is the infimum of $\lbrace f(s) : s \in S \rbrace$ in $Q$. The same holds for $g$. For a relation this reads $\rho\bigl(\bigcup_i A_i\bigr) = \bigcap_i \rho(A_i)$.
6. *Order-preserving form.* If $f(x) \le y \iff x \le g(y)$ for all $x, y$, then $g \circ f$ is a closure operator on $P$, $f \circ g$ is an interior operator on $Q$, $f \circ g \circ f = f$ and $g \circ f \circ g = g$; $f$ and $g$ restrict to mutually inverse order isomorphisms between the closed elements of $g \circ f$ and the elements fixed by $f \circ g$; $f$ preserves every supremum that exists in $P$, and $g$ every infimum that exists in $Q$.

<!-- unit: kind=theorem id=grp.order.convex-sets check=attacked,script -->
**Theorem (convex sets in the plane).** A subset $K$ of $\mathbb{R}^2$ is *convex* if for all $p, q \in K$ and every real $t$ with $0 \le t \le 1$, the point $(1 - t)p + tq$ lies in $K$: with two points it contains the segment between them.

1. The intersection of every family of convex subsets of $\mathbb{R}^2$ is convex (the empty family giving $\mathbb{R}^2$). So the convex sets form an intersection-closed family, and every $A \subseteq \mathbb{R}^2$ has a least convex superset, its *convex hull* $\operatorname{conv}(A)$.
2. The union of two convex sets need not be convex. The two coordinate axes $L_1 = \lbrace (x, 0) : x \in \mathbb{R} \rbrace$ and $L_2 = \lbrace (0, y) : y \in \mathbb{R} \rbrace$ are convex, and $L_1 \cup L_2$ is not: it contains $(1, 0)$ and $(0, 1)$ but not their midpoint $(\tfrac12, \tfrac12)$.
3. $\operatorname{conv}(A)$ is the set of *convex combinations* $t_1 p_1 + \cdots + t_n p_n$ with $n \ge 1$, $p_i \in A$, $t_i \ge 0$ and $t_1 + \cdots + t_n = 1$ (and $\operatorname{conv}(\varnothing) = \varnothing$). The convex sets are the closed sets of the finitary rules $(\lbrace p, q \rbrace, (1 - t)p + tq)$, so $\operatorname{conv}$ is an algebraic closure operator.

Nothing here uses the dimension: the same holds in $\mathbb{R}^n$.

<!-- unit: kind=definition id=grp.order.topology-and-sigma-algebra check=attacked -->
**Definition (topology, $\sigma$-algebra).** A *topology* on $X$ is a family $\mathcal{T}$ of subsets of $X$ such that $\varnothing \in \mathcal{T}$ and $X \in \mathcal{T}$, the union of every subfamily of $\mathcal{T}$ lies in $\mathcal{T}$, and the intersection of any two members of $\mathcal{T}$ lies in $\mathcal{T}$. Its members are the *open* sets. A *$\sigma$-algebra* on $X$ is a family $\Sigma$ of subsets of $X$ such that $X \in \Sigma$, $X \setminus A \in \Sigma$ whenever $A \in \Sigma$, and $\bigcup_{n \ge 1} A_n \in \Sigma$ for every sequence $A_1, A_2, \dots$ of members of $\Sigma$. A $\sigma$-algebra contains $\varnothing = X \setminus X$, and is closed under countable intersections, since $\bigcap_n A_n = X \setminus \bigcup_n (X \setminus A_n)$.

Both are families of subsets closed under operations, like the subgroups of a group; the difference is that their operations take infinitely many arguments ([[grp.order.eg-topologies-and-sigma-algebras]]).

## Proofs

<!-- unit: kind=proof id=grp.order.intersection-structure.proof-infima-are-intersections of=grp.order.intersection-structure check=attacked -->
**Proof of the theorem on intersection-closed families.**

*Idea.* In $\mathcal{F}$ the intersection of a subfamily is its greatest lower bound, the empty subfamily giving $X$. A poset in which every subset has an infimum is a complete lattice, and its joins are infima of upper bounds.

*Statement 1.* Let $\mathcal{G} \subseteq \mathcal{F}$ and $D = \bigcap \mathcal{G}$. By hypothesis $D \in \mathcal{F}$. It lies in every member of $\mathcal{G}$, so it is a lower bound of $\mathcal{G}$ in $\mathcal{F}$. If $C \in \mathcal{F}$ is a lower bound, then every element of $C$ lies in every member of $\mathcal{G}$, so $C \subseteq D$. So $D$ is the infimum of $\mathcal{G}$ in $\mathcal{F}$. For $\mathcal{G} = \varnothing$ this gives $X$, which lies in $\mathcal{F}$ and contains every member, as the infimum of the empty subfamily must be the greatest element. Every subfamily of $\mathcal{F}$ therefore has an infimum, and by statement 1 of [[grp.order.complete-lattice]], $\mathcal{F}$ is a complete lattice in which $\bigvee \mathcal{G}$ is the infimum of the set of upper bounds of $\mathcal{G}$. A member $C$ is an upper bound of $\mathcal{G}$ exactly when it contains every member of $\mathcal{G}$, that is, when $\bigcup \mathcal{G} \subseteq C$. The infimum of these is their intersection, as just shown. This is the formula of statement 1; the intersection lies in $\mathcal{F}$, contains $\bigcup \mathcal{G}$ and lies inside every member containing $\bigcup \mathcal{G}$, so it is the least such member.

*Statement 2.* The least element of a complete lattice is the infimum of the whole lattice, here $\bigcap \mathcal{F}$; the greatest is the infimum of the empty subfamily, here $X$ ([[grp.order.complete-lattice]], statement 3).

*Statement 3.* Let $\mathcal{G}_A = \lbrace C \in \mathcal{F} : A \subseteq C \rbrace$; it contains $X$. Its intersection lies in $\mathcal{F}$ by hypothesis, contains $A$ because every member does, and lies inside every member of $\mathcal{G}_A$. $\blacksquare$

*Uses.* [[grp.order.complete-lattice]], [[grp.order.eg-power-set-lattice]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.order.closure-operator.proof-closed-sets-and-back of=grp.order.closure-operator check=attacked -->
**Proof of the theorem on closure operators.**

*Idea.* Order-preservation makes the closed sets closed under intersection; the closure of $A$ is itself closed and contains $A$, and order-preservation puts it inside every closed set containing $A$. Each passage then undoes the other.

*Statement 1.* Let $\mathcal{G} \subseteq \mathcal{F}_c$ and $D = \bigcap \mathcal{G}$. For each $C \in \mathcal{G}$ we have $D \subseteq C$, so $c(D) \subseteq c(C) = C$ by (C2). Hence $c(D)$ lies in every member of $\mathcal{G}$, so $c(D) \subseteq D$; with $D \subseteq c(D)$ from (C1), $c(D) = D$. (For $\mathcal{G} = \varnothing$, $D = X$ and $c(X) \subseteq X$ holds because $c(X)$ is a subset of $X$.) So $\mathcal{F}_c$ is intersection-closed.

Now let $A \subseteq X$ and let $E$ be the intersection of the closed sets containing $A$. The set $c(A)$ is closed, by (C3), and contains $A$, by (C1); so it is one of the sets intersected, and $E \subseteq c(A)$. If $C$ is closed and $A \subseteq C$, then $c(A) \subseteq c(C) = C$ by (C2); so $c(A)$ lies in each set intersected, and $c(A) \subseteq E$. So $c(A) = E$.

*Statement 2.* By statement 3 of [[grp.order.intersection-structure]], $c_{\mathcal{F}}(A)$ is the least member of $\mathcal{F}$ containing $A$. (C1): it contains $A$. (C2): if $A \subseteq B$, then every member containing $B$ contains $A$, so the family intersected for $B$ is a subfamily of the one intersected for $A$, and the intersection of a subfamily is at least as large: $c_{\mathcal{F}}(A) \subseteq c_{\mathcal{F}}(B)$. Closed sets: if $C \in \mathcal{F}$, the least member containing $C$ is $C$ itself, so $c_{\mathcal{F}}(C) = C$; conversely, if $c_{\mathcal{F}}(A) = A$ then $A \in \mathcal{F}$, since $c_{\mathcal{F}}(A)$ is a member. (C3): $c_{\mathcal{F}}(A)$ is a member, so applying $c_{\mathcal{F}}$ to it changes nothing.

*Statement 3.* Starting from $\mathcal{F}$: the closed sets of $c_{\mathcal{F}}$ are the members of $\mathcal{F}$, by statement 2. Starting from $c$: $c_{\mathcal{F}_c}(A)$ is the intersection of the closed sets of $c$ containing $A$, which is $c(A)$ by statement 1.

*Statement 4.* By statement 1 of [[grp.order.intersection-structure]] the join of $\mathcal{G}$ in $\mathcal{F}_c$ is the least closed set containing $\bigcup \mathcal{G}$, which is $c(\bigcup \mathcal{G})$ by statement 1 above.

*Statement 5.* Replace $\subseteq$ by $\le$, intersections by infima and $X$ by the greatest element of $L$ in the arguments above; they use nothing else. The infimum of a set of elements of $M$ that all lie above $x$ again lies above $x$, which is the step "contains $A$". The statement on interior operators is the same statement for the dual lattice $L^{\mathrm{op}}$, which is complete with suprema and infima exchanged. $\blacksquare$

*Uses.* [[grp.order.intersection-structure]].
*Packaging.* Direct; statement 3 by composing the two passages each way.

<!-- unit: kind=proof id=grp.order.generated-from-below.proof-the-union-of-the-stages-is-closed of=grp.order.generated-from-below check=attacked -->
**Proof A of generation from below: the union of the stages is closed.**

*Idea.* The finitely many premises of a rule, if they lie in the union of the stages, all lie in one stage, so the conclusion lies in the next. And every closed set containing $A$ contains each stage, by induction.

*Statement 1.* Let $\mathcal{G}$ be a family of $\mathcal{R}$-closed sets and $D = \bigcap \mathcal{G}$. Let $(F, x) \in \mathcal{R}$ with $F \subseteq D$. For each $C \in \mathcal{G}$, $F \subseteq C$, so $x \in C$ because $C$ is closed. So $x \in D$, and $D$ is closed. (For $\mathcal{G} = \varnothing$, $D = X$, which contains every $x$.)

*Statement 2.* By definition $A_n \subseteq A_{n+1}$. Put $U = \bigcup_n A_n$. First, $\mathcal{R}(B) \subseteq \mathcal{R}(B')$ when $B \subseteq B'$, since a rule whose premises lie in $B$ has its premises in $B'$.

$U$ is closed. Let $(F, x) \in \mathcal{R}$ with $F \subseteq U$. Each element of the finite set $F$ lies in some stage; let $N$ be the largest of these indices, or $0$ if $F$ is empty. The stages increase, so $F \subseteq A_N$. Then $x \in \mathcal{R}(A_N) \subseteq A_{N+1} \subseteq U$.

$U$ lies in every closed set $C$ containing $A$. By induction on $n$: $A_0 = A \subseteq C$; and if $A_n \subseteq C$ then $\mathcal{R}(A_n) \subseteq \mathcal{R}(C) \subseteq C$, so $A_{n+1} \subseteq C$.

So $U$ is a closed set containing $A$ and lying in every closed set containing $A$: it is the least one, which is $c(A)$ by statement 1 of [[grp.order.closure-operator]].

*Statement 3.* Write $F_n$ for the $n$-th stage of a subset $F$. By induction on $n$, every $x \in A_n$ lies in $F_n$ for some finite $F \subseteq A$. For $n = 0$ take $F = \lbrace x \rbrace$. Let $x \in A_{n+1}$. If $x \in A_n$, use the induction hypothesis and $F_n \subseteq F_{n+1}$. Otherwise there is a rule $(F', x) \in \mathcal{R}$ with $F' \subseteq A_n$. For each of the finitely many $y \in F'$ choose a finite $F^{(y)} \subseteq A$ with $y \in F^{(y)}_n$, and let $F$ be the union of these finitely many finite sets. Stages are order-preserving in the starting set (by induction, from the monotonicity of $\mathcal{R}$), so $F' \subseteq F_n$, and $x \in \mathcal{R}(F_n) \subseteq F_{n+1}$. By statement 2, $F_{n+1} \subseteq c(F)$.

*The two descriptions in groups.* Let $W$ be the set of products $x_1 \cdots x_k$ ($k \ge 0$) with each $x_i$ in $S$ or with inverse in $S$. Every subgroup containing $S$ contains $W$, by induction on $k$. And $W$ is a subgroup: it contains the empty product $e$, the product of two such products is one, and $(x_1 \cdots x_k)^{-1} = x_k^{-1} \cdots x_1^{-1}$ is one. So $W = \langle S \rangle$. For normal closures let $W'$ be the set of products of elements $g x g^{-1}$ with $g \in G$ and $x$ in $S$ or with inverse in $S$. Every normal subgroup containing $S$ contains $W'$. And $W'$ is a normal subgroup: it contains $e$; products of such products are such products; $(g x g^{-1})^{-1} = g x^{-1} g^{-1}$; and $h (g_1 x_1 g_1^{-1}) \cdots (g_k x_k g_k^{-1}) h^{-1} = (h g_1) x_1 (h g_1)^{-1} \cdots (h g_k) x_k (h g_k)^{-1}$. So $W' = \operatorname{ncl}_G(S)$. $\blacksquare$

*Uses.* [[grp.order.closure-operator]], [[grp.foundations.subgroup]], [[grp.cosets.normal-subgroup]].
*Packaging.* Direct, with inductions on the stage.

<!-- unit: kind=proof id=grp.order.generated-from-below.proof-least-fixed-point-of-one-round of=grp.order.generated-from-below check=attacked -->
**Proof B of statement 2: the closure is the least fixed point of one round.**

*Idea.* One round of rules, applied to a set and with $A$ added, is an order-preserving map of $\mathcal{P}(X)$. Its pre-fixed points are the closed sets containing $A$, so its least fixed point is $c(A)$; and since rules have finitely many premises, the map preserves unions of increasing sequences, so the least fixed point is reached by iterating from $\varnothing$.

Define $\Phi \colon \mathcal{P}(X) \to \mathcal{P}(X)$ by $\Phi(B) = A \cup \mathcal{R}(B)$. It is order-preserving, because $\mathcal{R}$ is. A set $B$ satisfies $\Phi(B) \subseteq B$ exactly when $A \subseteq B$ and $\mathcal{R}(B) \subseteq B$, that is, when $B$ is a closed set containing $A$. $\mathcal{P}(X)$ is a complete lattice, so by Proof A of [[grp.order.knaster-tarski]] the least fixed point of $\Phi$ is the intersection of its pre-fixed points, which is $c(A)$ by [[grp.order.closure-operator]].

$\Phi$ preserves unions of increasing sequences. Let $B_0 \subseteq B_1 \subseteq \cdots$. The inclusion $\bigcup_n \Phi(B_n) \subseteq \Phi(\bigcup_n B_n)$ holds because $\Phi$ is order-preserving. Conversely, if $x \in \mathcal{R}(\bigcup_n B_n)$, take a rule $(F, x)$ with $F \subseteq \bigcup_n B_n$; the finite set $F$ lies in some $B_N$, so $x \in \mathcal{R}(B_N) \subseteq \Phi(B_N)$. By Case 2 of Proof B of [[grp.order.knaster-tarski]], the least fixed point is $\bigcup_n \Phi^n(\varnothing)$.

It remains to compare the iterates with the stages: $A_n \subseteq \Phi^{n+1}(\varnothing) \subseteq A_{n+1}$ for all $n$. For $n = 0$: $\Phi(\varnothing) = A \cup \mathcal{R}(\varnothing)$ contains $A = A_0$ and lies in $A_0 \cup \mathcal{R}(A_0) = A_1$. Suppose it holds for $n$. The iterates increase (Proof B of the fixed-point theorem), so $A_n \subseteq \Phi^{n+1}(\varnothing) \subseteq \Phi^{n+2}(\varnothing)$, and $\mathcal{R}(A_n) \subseteq \mathcal{R}(\Phi^{n+1}(\varnothing)) \subseteq \Phi^{n+2}(\varnothing)$; so $A_{n+1} \subseteq \Phi^{n+2}(\varnothing)$. And $\Phi^{n+2}(\varnothing) = A \cup \mathcal{R}(\Phi^{n+1}(\varnothing)) \subseteq A \cup \mathcal{R}(A_{n+1}) \subseteq A_{n+2}$. So the two increasing sequences have the same union, and $c(A) = \bigcup_n A_n$. $\blacksquare$

*Uses.* [[grp.order.knaster-tarski]], [[grp.order.closure-operator]].
*Packaging.* Direct; the closure is recognised as a least fixed point, then the iterates are compared with the stages by induction on $n$.

**Comparing the two proofs.** Proof A works by hand: it shows the union of the stages is closed and lies in every closed set containing $A$, the pattern of the pair. Proof B puts the theorem inside [[grp.order.knaster-tarski]]: the closure of $A$ is a least fixed point, and the stages are the climb from the bottom. Both use the finiteness of premises at one point, Proof A to put the premises of a rule in a single stage, Proof B to make $\Phi$ preserve increasing unions, and these are the same step. Proof B shows what happens without it: for rules with infinitely many premises the climb $\Phi^n(\varnothing)$ can stop below the least fixed point, as in the example after Proof B of the fixed-point theorem, and the stages have to be continued past $\omega$. The two proofs have one idea, closure under one round of rules plus induction, in two packagings.

<!-- unit: kind=proof id=grp.order.algebraic-closure-operator.proof-finite-subsets-form-a-directed-family of=grp.order.algebraic-closure-operator check=attacked -->
**Proof of the theorem on algebraic closure operators.**

*Idea.* The closures of the finite subsets of $A$ form a directed family whose union contains $A$; conversely, a finite subset of a directed union lies in one member.

*(a) implies (b).* Let $\mathcal{D}$ be a directed family of closed sets and $U = \bigcup \mathcal{D}$. Let $x \in c(U)$. By (a) there is a finite $F \subseteq U$ with $x \in c(F)$. Each of the finitely many elements of $F$ lies in a member of $\mathcal{D}$, and by directedness, applied once for each further element, all of them lie in one member $D$ (if $F$ is empty, any member will do, since $\mathcal{D}$ is not empty). Then $c(F) \subseteq c(D) = D \subseteq U$ by (C2), so $x \in U$. So $c(U) \subseteq U$, and $U$ is closed by (C1).

*(b) implies (a).* Let $A \subseteq X$ and $\mathcal{D} = \lbrace c(F) : F \subseteq A \text{ finite} \rbrace$. It is not empty ($F = \varnothing$) and it is directed: $c(F_1)$ and $c(F_2)$ both lie in $c(F_1 \cup F_2)$, by (C2), and $F_1 \cup F_2$ is a finite subset of $A$. Its members are closed, by (C3), so by (b) its union $V$ is closed. Each $a \in A$ lies in $c(\lbrace a \rbrace) \subseteq V$, so $A \subseteq V$ and $c(A) \subseteq c(V) = V$. And $V \subseteq c(A)$, since $c(F) \subseteq c(A)$ for $F \subseteq A$. So $c(A) = V$.

*(a) implies (c).* Let $\mathcal{R}$ be the set of rules $(F, x)$ with $F$ finite and $x \in c(F)$. A set $B$ is $\mathcal{R}$-closed exactly when $c(F) \subseteq B$ for every finite $F \subseteq B$, that is, when $\bigcup \lbrace c(F) : F \subseteq B \text{ finite} \rbrace \subseteq B$, which by (a) says $c(B) \subseteq B$, that is, $B$ is closed.

*(c) implies (a).* If the closed sets of $c$ are those of a set of finitary rules, then $c$ is the closure operator of those rules, by statement 3 of [[grp.order.closure-operator]], and statement 3 of [[grp.order.generated-from-below]] gives $c(A) \subseteq \bigcup c(F)$ over finite $F \subseteq A$. The reverse inclusion holds by (C2).

*(b) implies (d).* A chain is a directed family. $\blacksquare$

*Uses.* [[grp.order.closure-operator]], [[grp.order.generated-from-below]].
*Packaging.* A cycle of implications, each direct.

<!-- unit: kind=proof id=grp.order.galois-closure.proof-apply-the-maps-three-times of=grp.order.galois-closure check=attacked -->
**Proof A of statements 1 to 4 and the first half of 6: apply the maps three times.**

*Idea.* Putting $y = f(x)$ into the defining equivalence gives $x \le g(f(x))$. Applying the order-reversing $f$ to this, and comparing with the same inequality for the element $f(x)$ of $Q$, gives $f(g(f(x))) = f(x)$. Everything else follows.

*Statement 1.* For $x \in P$, put $y = f(x)$: since $f(x) \le f(x)$, the equivalence gives $x \le g(f(x))$. The definition is symmetric in the two posets (exchange $P$ with $Q$ and $f$ with $g$), so also $y \le f(g(y))$. Let $x \le x'$ in $P$. Then $x \le x' \le g(f(x'))$, and the equivalence with $y = f(x')$ turns $x \le g(f(x'))$ into $f(x') \le f(x)$. So $f$ reverses order, and by symmetry so does $g$.

*Statement 2.* By statement 1, $x \le g(f(x))$; applying $f$, which reverses order, gives $f(g(f(x))) \le f(x)$. By statement 1 for the element $f(x)$ of $Q$, $f(x) \le f(g(f(x)))$. By antisymmetry $f \circ g \circ f = f$. By symmetry $g \circ f \circ g = g$.

*Statement 3.* $c = g \circ f$ satisfies (C1) by statement 1, (C2) because it is the composite of two order-reversing maps, and (C3) because $g f g f = g (f g f) = g f$ by statement 2. The same for $f \circ g$.

*Statement 4.* If $g(f(x)) = x$ then $x = g(y)$ with $y = f(x)$. Conversely $g(f(g(y))) = g(y)$ by statement 2. So the closed elements of $P$ are the $g(y)$; likewise the closed elements of $Q$ are the $f(x)$. If $x$ is closed, $f(x)$ is closed in $Q$, and $g(f(x)) = x$; if $y$ is closed in $Q$, $g(y)$ is closed in $P$ and $f(g(y)) = y$. So $f$ and $g$ restrict to mutually inverse bijections between the closed elements. For closed $x, x'$: if $x \le x'$ then $f(x') \le f(x)$ by statement 1; if $f(x') \le f(x)$ then $g(f(x)) \le g(f(x'))$, that is, $x \le x'$.

*Statement 6, first half.* An adjunction between $P$ and $Q$ is a Galois connection between $P$ and $Q^{\mathrm{op}}$. Statements 2 to 4 for that connection give $fgf = f$, $gfg = g$, that $g \circ f$ is a closure operator on $P$, that $f \circ g$ is a closure operator on $Q^{\mathrm{op}}$, that is, an interior operator on $Q$, and that $f$ and $g$ are mutually inverse bijections between the closed elements of $g \circ f$ and those of $f \circ g$ in $Q^{\mathrm{op}}$, which are the elements fixed by $f \circ g$. For closed $x, x'$, statement 4 gives $x \le x'$ exactly when $f(x') \le f(x)$ in $Q^{\mathrm{op}}$, that is, when $f(x) \le f(x')$ in $Q$; so these restrictions are order isomorphisms. $\blacksquare$

*Uses.* [[grp.order.galois-connection]], [[grp.order.closure-operator]], [[grp.order.poset]] (the dual).
*Packaging.* Direct; antisymmetry for statement 2.

<!-- unit: kind=proof id=grp.order.galois-closure.proof-compare-the-upper-bounds of=grp.order.galois-closure check=attacked -->
**Proof B of statement 5 and the second half of 6: compare the bounds.**

*Idea.* In the order-preserving form, $f(\bigvee S) \le y$ holds exactly when $\bigvee S \le g(y)$, exactly when each $s \le g(y)$, exactly when each $f(s) \le y$. So $f(\bigvee S)$ and the set of the $f(s)$ have the same upper bounds, and $f(\bigvee S)$ is the least of them.

*Statement 6, second half.* Let $f(x) \le y \iff x \le g(y)$, let $S \subseteq P$ have a supremum $s^\ast = \bigvee S$, and let $y \in Q$. An element lies above $s^\ast$ exactly when it is an upper bound of $S$ (an upper bound lies above the least one, and anything above $s^\ast$ lies above each element of $S$) ([[grp.order.supremum]]). So

$$f(s^\ast) \le y \iff s^\ast \le g(y) \iff s \le g(y) \text{ for all } s \in S \iff f(s) \le y \text{ for all } s \in S .$$

Taking $y = f(s^\ast)$, the left side holds, so $f(s^\ast)$ is an upper bound of $f(S) = \lbrace f(s) : s \in S \rbrace$; and if $y$ is any upper bound of $f(S)$, the right side holds, so $f(s^\ast) \le y$. So $f(s^\ast)$ is the supremum of $f(S)$ in $Q$. The statement for $g$ is the same argument in the dual posets: $g$ is the lower adjoint of $f$ for the orders of $Q^{\mathrm{op}}$ and $P^{\mathrm{op}}$, since $g(y) \ge x \iff y \ge f(x)$; so $g$ carries suprema in $Q^{\mathrm{op}}$ to suprema in $P^{\mathrm{op}}$, that is, infima to infima.

*Statement 5.* A Galois connection between $P$ and $Q$ is an adjunction between $P$ and $Q^{\mathrm{op}}$, so by the above $f$ carries a supremum in $P$ to a supremum in $Q^{\mathrm{op}}$, an infimum in $Q$. For $g$, exchange the roles of $P$ and $Q$. For a relation, the supremum of a family of subsets is its union and the infimum its intersection. $\blacksquare$

*Uses.* [[grp.order.supremum]], [[grp.order.poset]].
*Packaging.* Direct, by a chain of equivalences.

**Comparing the two proofs.** They prove different parts of the theorem and use different features of the definition. Proof A uses the equivalence only with the special arguments $y = f(x)$ and $x = g(y)$, which give the two inequalities $x \le gf(x)$ and $y \le fg(y)$; everything in statements 1 to 4 follows from these and the reversal of order. Conversely, two order-reversing maps with these two inequalities form a Galois connection: if $y \le f(x)$ then $x \le g(f(x)) \le g(y)$, and symmetrically. Proof B uses the equivalence for every $y$ at once: it says that $f(s^\ast)$ has the same upper bounds as $f(S)$, and an element is determined by its set of upper bounds. Proof A's move generalises to any setting where a map and a "dual" map stand in the two inequalities; Proof B's move, comparing sets of upper bounds, is the one that shows a lower adjoint preserves every join that exists, and so recognises that image of subgroups commutes with joins while preimage commutes with intersections (Exercise 14).

<!-- unit: kind=proof id=grp.order.convex-sets.proof-segments-and-combinations of=grp.order.convex-sets check=attacked -->
**Proof of the theorem on convex sets.**

*Idea.* Each condition for convexity mentions two points of the set, so it survives intersection and fails for unions of two sets that see each other only across a gap. The hull is found from above as an intersection and from below as the convex combinations, which form a convex set and are forced into every convex superset by induction on the number of points.

*Statement 1.* Let $\mathcal{K}$ be a family of convex sets and $D = \bigcap \mathcal{K}$ ($\mathbb{R}^2$ if $\mathcal{K}$ is empty, which is convex since it contains every point). Let $p, q \in D$ and $0 \le t \le 1$. For each $K \in \mathcal{K}$, $p, q \in K$, so $(1 - t)p + tq \in K$. So it lies in $D$. The rest follows from [[grp.order.intersection-structure]].

*Statement 2.* For points $(x, 0)$ and $(x', 0)$ of $L_1$, $(1 - t)(x, 0) + t(x', 0) = ((1 - t)x + tx', 0) \in L_1$, so $L_1$ is convex, and so is $L_2$ in the same way. $(1, 0) \in L_1$ and $(0, 1) \in L_2$, and with $t = \tfrac12$ their combination is $(\tfrac12, \tfrac12)$, which has both coordinates non-zero, so lies on neither axis.

*Statement 3.* Let $W$ be the set of convex combinations of points of $A$. If $A$ is empty, both $W$ and $\operatorname{conv}(A)$ are empty ($\varnothing$ is convex). Let $A$ be non-empty.

$\operatorname{conv}(A) \subseteq W$. $W$ contains $A$ (take $n = 1$). $W$ is convex: let $x = \sum_i s_i p_i$ and $y = \sum_j u_j q_j$ be convex combinations and $0 \le t \le 1$. Then $(1 - t)x + ty = \sum_i (1 - t)s_i\, p_i + \sum_j t u_j\, q_j$, whose coefficients are non-negative with sum $(1 - t) + t = 1$; so it lies in $W$. Since $\operatorname{conv}(A)$ is the least convex set containing $A$, it lies in $W$.

$W \subseteq K$ for every convex $K \supseteq A$, by induction on the number $n$ of points. For $n = 1$, $x = p_1 \in A \subseteq K$. Let $x = t_1 p_1 + \cdots + t_{n+1} p_{n+1}$. If $t_{n+1} = 1$, the other coefficients are $0$ and $x = p_{n+1} \in K$. Otherwise $\sigma = 1 - t_{n+1} = t_1 + \cdots + t_n > 0$, and $y = \sum_{i \le n} (t_i / \sigma)\, p_i$ is a convex combination of $n$ points, so $y \in K$ by the induction hypothesis. Then $x = (1 - t_{n+1}) y + t_{n+1} p_{n+1}$, which lies in $K$ by convexity. Taking $K = \operatorname{conv}(A)$ gives $W \subseteq \operatorname{conv}(A)$.

By definition, $K$ is convex exactly when it is closed under the rules $(\lbrace p, q \rbrace, (1 - t)p + tq)$, for $p, q \in \mathbb{R}^2$ and $0 \le t \le 1$, each with at most two premises. So $\operatorname{conv}$ is algebraic, by [[grp.order.algebraic-closure-operator]]; directly, a convex combination uses finitely many points of $A$. $\blacksquare$

*Uses.* [[grp.order.intersection-structure]], [[grp.order.algebraic-closure-operator]].
*Packaging.* Direct; induction on the number of points.

## Examples and false neighbours

<!-- unit: kind=example id=grp.order.eg-closed-families-in-a-group check=attacked -->
**Example (intersection-closed families in a group).** Let $G$ be a group. Each family below contains $G$ and contains the intersection of every non-empty subfamily, so it is intersection-closed, with the closure operator named.

- *Subgroups*; the closure of $S$ is $\langle S \rangle$. An element of every member of a family of subgroups lies in each, so products and inverses of such elements do too.
- *Normal subgroups*; closure $\operatorname{ncl}_G(S)$. If each $N_i$ is normal and $x \in \bigcap N_i$, then $g x g^{-1} \in N_i$ for each $i$.
- *Characteristic subgroups* ([[grp.homs.characteristic-subgroup]]); closure: the smallest characteristic subgroup containing $S$. An automorphism $\alpha$ is a bijection, so $\alpha(\bigcap K_i) = \bigcap \alpha(K_i) = \bigcap K_i$.
- *Subgroups containing a fixed subset $T$*: an intersection of subgroups each containing $T$ contains $T$. The closure of $S$ is $\langle S \cup T \rangle$.
- *Subsets invariant under an action* of $G$ on a set $Y$ (subsets $B$ with $g \cdot b \in B$ for all $g, b$; [[grp.actions.action]]). The closure of $B$ is $G \cdot B = \lbrace g \cdot b : g \in G, b \in B \rbrace$, the union of the orbits meeting $B$: it is invariant, since $h \cdot (g \cdot b) = (hg) \cdot b$, and it contains $B$ since $e \cdot b = b$; every invariant set containing $B$ contains it. This family is also closed under unions, unlike the others.

The abelian subgroups, the cyclic subgroups and the finite subgroups are closed under intersections of non-empty subfamilies, but the family need not contain $G$ (Exercise 1). For a family of subgroups to be intersection-closed, $G$ must belong to it.

<!-- unit: kind=example id=grp.order.eg-cosets-with-the-empty-set check=attacked,script -->
**Example (cosets, with the empty set).** Let $\mathcal{F}$ be the family of all left cosets $gH$ of all subgroups $H \le G$, together with $\varnothing$. (Every left coset is also a right coset, of a conjugate subgroup: $gH = (gHg^{-1})g$. So the left and right versions give the same family.)

*It is intersection-closed.* $G = eG$ is in $\mathcal{F}$. Let $\mathcal{G}$ be a non-empty subfamily. If its intersection is empty, it is in $\mathcal{F}$. Otherwise take $x$ in the intersection; every member is then a non-empty coset $g_i H_i$ containing $x$, and a left coset of $H_i$ containing $x$ equals $x H_i$ ([[grp.cosets.coset-equality]]). Left multiplication by $x$ is a bijection of $G$, so it carries intersections to intersections: $\bigcap_i x H_i = x \bigcap_i H_i$, a coset of the subgroup $\bigcap_i H_i$.

*The closure.* Let $A$ be non-empty and $g \in A$. The least member containing $A$ is a non-empty coset containing $g$, so it has the form $gH$. And $A \subseteq gH$ exactly when $g^{-1}A \subseteq H$, where $g^{-1}A = \lbrace g^{-1}a : a \in A \rbrace$, exactly when $\langle g^{-1}A \rangle \le H$. So the least member containing $A$ is

$$g \langle g^{-1}A \rangle , \qquad \text{for any } g \in A ,$$

and the closure of $\varnothing$ is $\varnothing$. In $\mathbb{Z}$, the least coset containing $\lbrace 3, 7, 15 \rbrace$ is $3 + \langle 4, 12 \rangle = 3 + 4\mathbb{Z}$. The script checks the formula for every subset of $S_3$ and of $D_4$.

<!-- unit: kind=example id=grp.order.eg-normal-closures check=attacked,script -->
**Example (normal closures in $S_4$).** By [[grp.order.generated-from-below]], $\operatorname{ncl}_G(S)$ is the set of products of conjugates of elements of $S$ and their inverses.

- $S = \lbrace (1\,2)(3\,4) \rbrace$. Conjugation relabels the cycles ([[grp.permutations.conjugation-relabels]]), so the conjugates of $(1\,2)(3\,4)$ are the products of two disjoint transpositions: $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$. Each is its own inverse, and the product of two different ones is the third; for instance $(1\,2)(3\,4) \cdot (1\,3)(2\,4) = (1\,4)(2\,3)$. So these three with $e$ form a subgroup, $V_4$, which is a union of conjugacy classes and so normal. Hence $\operatorname{ncl}_{S_4}((1\,2)(3\,4)) = V_4$.
- $S = \lbrace (1\,2) \rbrace$. The conjugates are all six transpositions, and every permutation is a product of transpositions. So $\operatorname{ncl}_{S_4}((1\,2)) = S_4$.

In $S_3$ the normal closure of $(1\,2)$ is $S_3$, by the pair.

<!-- unit: kind=example id=grp.order.eg-core-as-interior check=attacked,script -->
**Example (the core, an interior operator).** On $\operatorname{Sub}(G)$ the map $H \mapsto \operatorname{core}_G(H)$ is an interior operator: $\operatorname{core}_G(H) \le H$; if $H \le K$ then every normal subgroup inside $H$ lies inside $K$, so $\operatorname{core}_G(H) \le \operatorname{core}_G(K)$; and $\operatorname{core}_G(H)$ is normal, so it is its own core. Its fixed elements are the normal subgroups. By the dual of statement 5 of [[grp.order.closure-operator]], this matches the fact that the normal subgroups contain the join of each of their subsets: the subgroup generated by a union of normal subgroups is generated by a set closed under conjugation, so it is normal by the description of normal closures in [[grp.order.generated-from-below]]. For instance $\operatorname{core}_{S_3}(\langle (1\,2) \rangle) = \lbrace e \rbrace$, $\operatorname{core}_{S_3}(A_3) = A_3$, $\operatorname{core}_{D_4}(\langle s \rangle) = \lbrace e \rbrace$ and $\operatorname{core}_{D_4}(\langle s, r^2 \rangle) = \langle s, r^2 \rangle$, a subgroup of index $2$.

<!-- unit: kind=example id=grp.order.eg-adjoint-pairs-of-subgroups check=attacked,script -->
**Example (adjoint pairs among subgroups).** Let $\operatorname{Norm}(G)$ be the poset of normal subgroups and $\iota \colon \operatorname{Norm}(G) \to \operatorname{Sub}(G)$ the inclusion. For $H \le G$ and $M$ normal:

$$\operatorname{ncl}_G(H) \le M \iff H \le M , \qquad M \le H \iff M \le \operatorname{core}_G(H) .$$

The first holds because $\operatorname{ncl}_G(H)$ is the least normal subgroup containing $H$, the second because $\operatorname{core}_G(H)$ is the greatest normal subgroup inside $H$. So $\operatorname{ncl}_G$ is lower adjoint to $\iota$, and $\iota$ is lower adjoint to $\operatorname{core}_G$. By statement 6 of [[grp.order.galois-closure]], $\operatorname{ncl}_G$ preserves joins and $\operatorname{core}_G$ preserves meets:

$$\operatorname{ncl}_G(\langle H \cup K \rangle) = \langle \operatorname{ncl}_G(H) \cup \operatorname{ncl}_G(K) \rangle , \qquad \operatorname{core}_G(H \cap K) = \operatorname{core}_G(H) \cap \operatorname{core}_G(K) ,$$

the joins being taken in $\operatorname{Norm}(G)$, where they agree with those in $\operatorname{Sub}(G)$ by [[grp.order.eg-core-as-interior]]. For a homomorphism $f \colon G \to H$, image is lower adjoint to preimage ([[grp.order.maps-induced-on-subgroups]]); Exercise 14 draws the consequences. The script checks the two equivalences and both identities for all subgroups of $S_3$, $D_4$ and $S_4$.

<!-- unit: kind=example id=grp.order.eg-commuting-relation check=attacked,script -->
**Example (the commuting relation).** On a group $G$ let $x \mathrel{R} y$ mean $xy = yx$. The relation is symmetric, so $\rho = \lambda$, and both are $A \mapsto C_G(A)$, the centraliser ([[grp.cosets.centraliser]]). By [[grp.order.galois-closure]], $A \mapsto C_G(C_G(A))$ is a closure operator on $G$, $C_G(C_G(C_G(A))) = C_G(A)$, and the closed sets are exactly the centralisers $C_G(B)$ of subsets $B$. They are all subgroups. The greatest closed set is $C_G(\varnothing) = G$ and the least is $C_G(G) = Z(G)$, the centre ([[grp.cosets.centre]]). The centraliser reverses inclusion and is a bijection from the closed sets to themselves that reverses order ([[grp.order.eg-centraliser-reverses-order]]). In $S_3$ every subgroup is a centraliser; in $D_4$ and $Q_8$ only five of the ten and six subgroups are (Exercise 12).

<!-- unit: kind=example id=grp.order.eg-fixed-points-and-stabilisers check=attacked,script -->
**Example (fixed points and pointwise stabilisers).** Let $G$ act on a set $Y$ and let $g \mathrel{R} y$ mean $g \cdot y = y$. For $A \subseteq G$, $\rho(A) = \operatorname{Fix}(A)$ is the set of points fixed by every element of $A$; for $B \subseteq Y$, $\lambda(B) = G_B$ is the *pointwise stabiliser* of $B$, the set of elements fixing every point of $B$, which is the intersection of the stabilisers $G_y$, $y \in B$, and so a subgroup. The closed subsets of $G$ are the pointwise stabilisers, and the closed subsets of $Y$ are the sets of the form $\operatorname{Fix}(A)$.

- $S_3$ on $\lbrace 1, 2, 3 \rbrace$. The closed subgroups are $G_\varnothing = S_3$, $G_{\lbrace 1 \rbrace} = \langle (2\,3) \rangle$, $G_{\lbrace 2 \rbrace} = \langle (1\,3) \rangle$, $G_{\lbrace 3 \rbrace} = \langle (1\,2) \rangle$ and $G_{\lbrace 1, 2 \rbrace} = \lbrace e \rbrace$. The subgroup $A_3$ is not closed: its non-identity elements fix no point, so $\operatorname{Fix}(A_3) = \varnothing$, and $G_\varnothing = S_3$. The closed subsets of $\lbrace 1, 2, 3 \rbrace$ are $\varnothing$, the three singletons and the whole set, matching the five closed subgroups as in statement 4 of [[grp.order.galois-closure]].
- $D_4$ on the corners $\lbrace 1, 2, 3, 4 \rbrace$. The stabiliser of corner $1$ is $\langle s \rangle = \lbrace e, (2\,4) \rbrace$, which also fixes corner $3$; the stabiliser of corner $2$ is $\langle r^2 s \rangle = \lbrace e, (1\,3) \rbrace$. The closed subgroups are $D_4$, $\langle s \rangle$, $\langle r^2 s \rangle$ and $\lbrace e \rbrace$, and the closed sets of corners are $\varnothing$, $\lbrace 1, 3 \rbrace$, $\lbrace 2, 4 \rbrace$ and all four. The closure of $\lbrace 1 \rbrace$ is $\operatorname{Fix}(G_{\lbrace 1 \rbrace}) = \lbrace 1, 3 \rbrace$: any symmetry fixing one corner fixes the opposite one.

<!-- unit: kind=example id=grp.order.eg-topologies-and-sigma-algebras check=attacked,script -->
**Example (topologies and $\sigma$-algebras, families of families).** Let $\operatorname{Top}(X) \subseteq \mathcal{P}(\mathcal{P}(X))$ be the set of topologies on $X$ ([[grp.order.topology-and-sigma-algebra]]).

*It is intersection-closed in $\mathcal{P}(\mathcal{P}(X))$.* The intersection of the empty subfamily is $\mathcal{P}(X)$, which is a topology. Let $(\mathcal{T}_i)_{i \in I}$ be a non-empty family of topologies and $\mathcal{T} = \bigcap_i \mathcal{T}_i$. It contains $\varnothing$ and $X$, which lie in every $\mathcal{T}_i$. A subfamily $\mathcal{S} \subseteq \mathcal{T}$ is a subfamily of each $\mathcal{T}_i$, so $\bigcup \mathcal{S} \in \mathcal{T}_i$ for each $i$, and $\bigcup \mathcal{S} \in \mathcal{T}$; in the same way the intersection of two members of $\mathcal{T}$ is in $\mathcal{T}$. This is the argument that an intersection of subgroups is a subgroup, one level up. So for every family $\mathcal{S}$ of subsets of $X$ there is a least topology containing it, the *topology generated* by $\mathcal{S}$, the intersection of all topologies containing $\mathcal{S}$ ([[grp.order.intersection-structure]]). The same argument shows that the $\sigma$-algebras on $X$ form an intersection-closed family, with $\mathcal{P}(X)$ as the empty intersection, so every family generates a $\sigma$-algebra.

*From below.* The generated topology can be described in two stages: let $\mathcal{B}$ be the set of intersections of finitely many members of $\mathcal{S}$ ($X$ being the intersection of none), and $\mathcal{T}$ the set of unions of subfamilies of $\mathcal{B}$ ($\varnothing$ being the union of none). Then $\mathcal{T}$ contains $\mathcal{S}$; a union of unions of members of $\mathcal{B}$ is one; and $\bigl(\bigcup_i B_i\bigr) \cap \bigl(\bigcup_j B'_j\bigr) = \bigcup_{i, j} (B_i \cap B'_j)$ with each $B_i \cap B'_j \in \mathcal{B}$; so $\mathcal{T}$ is a topology, and every topology containing $\mathcal{S}$ contains $\mathcal{B}$ and then $\mathcal{T}$. The second stage takes unions of arbitrarily many sets, a rule with infinitely many premises.

*The union of two need not be one.* On $X = \lbrace 1, 2, 3 \rbrace$, $\mathcal{T}_1 = \lbrace \varnothing, \lbrace 1 \rbrace, X \rbrace$ and $\mathcal{T}_2 = \lbrace \varnothing, \lbrace 2 \rbrace, X \rbrace$ are topologies, and $\mathcal{T}_1 \cup \mathcal{T}_2$ is not, since it lacks $\lbrace 1 \rbrace \cup \lbrace 2 \rbrace$. Likewise $\Sigma_1 = \lbrace \varnothing, \lbrace 1 \rbrace, \lbrace 2, 3 \rbrace, X \rbrace$ and $\Sigma_2 = \lbrace \varnothing, \lbrace 2 \rbrace, \lbrace 1, 3 \rbrace, X \rbrace$ are $\sigma$-algebras whose union lacks $\lbrace 1, 2 \rbrace$. The same happens for two subgroups ([[grp.order.false-closure-of-union]]). Unlike subgroups, even the union of a chain of topologies can fail to be one ([[grp.order.false-every-closure-is-finitary]]).

<!-- unit: kind=example id=grp.order.eg-topological-closure check=attacked -->
**Non-example (topological closure on $\mathbb{R}$ is not algebraic).** For $A \subseteq \mathbb{R}$ let $\operatorname{cl}(A)$ be the set of $x \in \mathbb{R}$ such that every open interval containing $x$ meets $A$. It is a closure operator. (C1): an interval containing $a \in A$ meets $A$. (C2): an interval meeting $A$ meets every superset of $A$. (C3): let $x \in \operatorname{cl}(\operatorname{cl}(A))$ and let $I$ be an open interval containing $x$; then $I$ contains some $y \in \operatorname{cl}(A)$, and $I$ is an open interval containing $y$, so it meets $A$; so $x \in \operatorname{cl}(A)$. Every finite set $F$ is closed: a point outside $F$ has an open interval around it that misses the finitely many points of $F$. So $\bigcup \lbrace \operatorname{cl}(F) : F \subseteq A \text{ finite} \rbrace = A$ for every $A$. But $\operatorname{cl}((0, 1))$ contains $0$, since every open interval containing $0$ contains small positive numbers; so $\operatorname{cl}$ is not algebraic. Accordingly, the closed sets $[1/n, 1]$, $n \ge 1$, form a chain whose union $(0, 1]$ is not closed.

<!-- unit: kind=false-statement id=grp.order.false-closure-of-union check=attacked,script -->
**False: "$c(A \cup B) = c(A) \cup c(B)$ for every closure operator $c$."**

*Why it is tempting.* An image under a map commutes with unions ([[grp.order.image-and-preimage]]), and $c$ preserves inclusion, which gives one half: $c(A) \cup c(B) \subseteq c(A \cup B)$.

*Witness.* Generated subgroups in $V_4 = \lbrace e, a, b, ab \rbrace$ ([[grp.zoo.v4]]). With $A = \lbrace a \rbrace$ and $B = \lbrace b \rbrace$: $\langle a \rangle \cup \langle b \rangle = \lbrace e, a, b \rbrace$ has three elements, while $\langle a, b \rangle = V_4$ has four.

*Where the argument fails.* The reverse inclusion would need $c(A) \cup c(B)$ to be closed, so that it contains $c(A \cup B)$. Closed sets are closed under intersection, not union; the closure operators for which it holds are exactly those whose closed sets are also closed under unions of two, such as the invariant subsets of an action ([[grp.order.eg-closed-families-in-a-group]]).

<!-- unit: kind=false-statement id=grp.order.false-closure-of-intersection check=attacked,script -->
**False: "$c(A \cap B) = c(A) \cap c(B)$ for every closure operator $c$."**

*Why it is tempting.* The closed sets are closed under intersection, and one half holds: $A \cap B \subseteq A$ gives $c(A \cap B) \subseteq c(A)$, and likewise for $B$.

*Witness.* $C_3 = \langle g \rangle$ with $A = \lbrace g \rbrace$ and $B = \lbrace g^2 \rbrace$. Then $A \cap B = \varnothing$ generates $\lbrace e \rbrace$, while $\langle g \rangle = \langle g^2 \rangle = C_3$, so $\langle A \rangle \cap \langle B \rangle = C_3$. No group of order $1$ or $2$ gives a witness: the script checks every pair of subsets.

*Where the argument fails.* An element of $c(A) \cap c(B)$ can be reached from $A$ and from $B$ by different routes, with no route starting inside $A \cap B$: here $g^2 = g \cdot g$ is reached from $A$, and $g = g^2 \cdot g^2$ from $B$.

<!-- unit: kind=false-statement id=grp.order.false-one-stage-is-enough check=attacked,script -->
**False: "$A \mapsto A \cup A^{-1} \cup AA$ is a closure operator on the subsets of a group." Two relatives, also false: "$HK$ is the join of subgroups $H$ and $K$", and "the union of the conjugates of $H$ is its normal closure".** Here $A^{-1} = \lbrace a^{-1} : a \in A \rbrace$ and $AA = \lbrace ab : a, b \in A \rbrace$.

*Why it is tempting.* It is one stage of [[grp.order.generated-from-below]] for subgroups, without the identity, and in small examples one stage often suffices; for instance one stage with the identity reaches $\langle 8 \rangle$ in $\mathbb{Z}/12$ (Exercise 3).

*Witness.* In $C_3 = \langle g \rangle$ the map sends $\lbrace g \rbrace$ to $\lbrace g, g^2 \rbrace$, and that to $\lbrace g, g^2, e \rbrace = C_3$. So it is not idempotent. In $S_3$, the product $\langle (1\,2) \rangle \langle (1\,3) \rangle = \lbrace e, (1\,2), (1\,3), (1\,2)(1\,3) \rbrace$ has four elements, and the union of the conjugates of $\langle (1\,2) \rangle$ is $\lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$, also four; a subgroup of $S_3$ has order dividing $6$ ([[grp.cosets.lagrange]]), so neither is a subgroup.

*Where the argument fails.* One stage produces products of two elements; the closure needs products of any length. The stages stop only when a stage adds nothing, which may take several steps or infinitely many (Exercise 3).

<!-- unit: kind=false-statement id=grp.order.false-every-closure-is-finitary check=attacked -->
**False: "for every closure operator, the union of a chain of closed sets is closed."**

*Why it is tempting.* For subgroups it holds ([[grp.order.union-of-chain-of-subgroups]]), and so for every closure given by finitary rules ([[grp.order.algebraic-closure-operator]]); and the closed sets form a complete lattice, so the chain has a join, which seems as if it should be the union.

*Witness.* On $\mathbb{N}$ let the closed sets be the finite subsets and $\mathbb{N}$ itself. This family is intersection-closed: a non-empty subfamily with a finite member has finite intersection, one without has intersection $\mathbb{N}$, and the empty subfamily gives $\mathbb{N}$. The closure of a finite set is itself and of an infinite set is $\mathbb{N}$. The sets $\lbrace 0 \rbrace \subseteq \lbrace 0, 2 \rbrace \subseteq \lbrace 0, 2, 4 \rbrace \subseteq \cdots$ are closed and form a chain whose union, the set of even numbers, is infinite and not $\mathbb{N}$, so not closed. Its join in the lattice of closed sets is $\mathbb{N}$.

*A second witness, with topologies.* For $n \ge 1$ let $\mathcal{T}_n$ be the family of subsets of $\lbrace 0, 1, \dots, n - 1 \rbrace$ together with $\mathbb{N}$. Each $\mathcal{T}_n$ is a topology on $\mathbb{N}$: it contains $\varnothing$ and $\mathbb{N}$; a union of members is $\mathbb{N}$ if one of them is $\mathbb{N}$ and a subset of $\lbrace 0, \dots, n - 1 \rbrace$ otherwise; and the intersection of two members is a subset of $\lbrace 0, \dots, n - 1 \rbrace$ unless both are $\mathbb{N}$. They form a chain, $\mathcal{T}_n \subseteq \mathcal{T}_{n+1}$, whose union is the family above, the finite sets and $\mathbb{N}$. That union is not a topology: it contains each $\lbrace 2k \rbrace$ but not their union. So the topologies on $\mathbb{N}$ are not closed under unions of chains, and the closure operator "topology generated by" is not algebraic.

*Where the argument fails.* The proof that a union of a chain of subgroups is a subgroup puts the finitely many arguments of an operation into one member. Here the closure is forced by a rule with infinitely many premises ("if infinitely many numbers are present, all are"; "the union of any family of open sets is open"), and no single member of the chain holds infinitely many of the premises.

<!-- unit: kind=false-statement id=grp.order.false-double-centraliser check=attacked,script -->
**False: "$C_G(C_G(H)) = H$ for every subgroup $H$ of $G$."**

*Why it is tempting.* By [[grp.order.galois-closure]], $C_G \circ C_G$ is a closure operator and $C_G$ is a bijection between its closed sets that reverses order. In $S_3$ the equality holds for every subgroup, as the script checks.

*Witness.* $G = C_2$ and $H = \lbrace e \rbrace$: $C_G(H) = C_2$ and $C_G(C_2) = C_2 \ne H$.

*Where the argument fails.* The bijection is between the *closed* sets only. $H$ is closed exactly when it is a centraliser; in an abelian group the only centraliser is $G$ itself, since $C_G(A) = G$ for every $A$. What holds for every $H$ is $H \le C_G(C_G(H))$ and $C_G(C_G(C_G(H))) = C_G(H)$.

<!-- unit: kind=false-statement id=grp.order.false-finite-index-intersections check=attacked -->
**False: "the subgroups of finite index in a group form an intersection-closed family."**

*Why it is tempting.* The family contains $G$, and it is closed under intersections of two members, since $[G : H \cap K] \le [G : H][G : K]$ ([[grp.cosets.poincare]]); so it is closed under every finite intersection.

*Witness.* In $\mathbb{Z}$ each $p\mathbb{Z}$, $p$ prime, has index $p$. An integer $n \ne 0$ is not divisible by any prime $p > |n|$, so $\bigcap_p p\mathbb{Z} = \lbrace 0 \rbrace$, which has infinite index. This is also [[grp.cosets.false-infinite-intersection-finite-index]].

*Where the argument fails.* Closure under intersections of two members gives every non-empty finite intersection, by induction, and nothing about infinite subfamilies. For a finite family the two notions agree ([[grp.order.intersection-structure]]).

<!-- unit: kind=false-statement id=grp.order.false-composite-of-closures check=attacked,script -->
**False: "the composite of two closure operators on $X$ is a closure operator."**

*Why it is tempting.* A composite of two order-preserving maps that enlarge every set is order-preserving and enlarges every set, so (C1) and (C2) hold for it. And the normal closure is a composite: "close under conjugation, then generate a subgroup".

*Witness.* On the subsets of $S_3$ let $c_1(A) = \langle A \rangle$ and let $c_2(A) = \bigcup_{g} g A g^{-1}$, the union of the conjugates of $A$. Both are closure operators (for $c_2$: $e A e^{-1} = A$; it preserves inclusion; and a conjugate of a conjugate is a conjugate, by $h(gag^{-1})h^{-1} = (hg)a(hg)^{-1}$). The composite $c_1 \circ c_2$ is the normal closure, a closure operator. But $c_2 \circ c_1$ sends $\lbrace (1\,2) \rbrace$ to $c_2(\langle (1\,2) \rangle) = \lbrace e, (1\,2), (1\,3), (2\,3) \rbrace$, and applying $c_2 \circ c_1$ again gives $c_2(S_3) = S_3$. So $c_2 \circ c_1$ is not idempotent.

*Where the argument fails.* (C3) for $c_2 \circ c_1$ holds exactly when $c_2$ leaves $c_1$-closed sets $c_1$-closed, that is, when $c_1(c_2(c_1(A))) = c_2(c_1(A))$ for every $A$ (the sets $c_1(A)$ are the $c_1$-closed sets). If this holds, $c_1$ does nothing to $c_2(c_1(A))$, so $c_2 c_1 c_2 c_1(A) = c_2 c_2 c_1(A) = c_2 c_1(A)$ by (C3) for $c_2$. Conversely, if $c_2 \circ c_1$ satisfies (C3), then (C1) for $c_1$ and for $c_2$ gives $c_2 c_1(A) \subseteq c_1 c_2 c_1(A) \subseteq c_2 c_1 c_2 c_1(A) = c_2 c_1(A)$, so equality holds throughout. With the roles exchanged, $c_1 \circ c_2$ works because generating a subgroup from a set closed under conjugation gives a set closed under conjugation. But $c_2 \circ c_1$ fails because taking the conjugates of a subgroup need not give a subgroup: $c_2(\langle (1\,2) \rangle)$ above has four elements. Note that here $c_1$ does leave $c_2$-closed sets $c_2$-closed, so that condition is not the one that decides $c_2 \circ c_1$.

## Exercises

<!-- unit: kind=exercise id=x.grp.order.closure-operator.01 form=true-false marking=rule level=2 check=attacked -->
**Exercise 1.** For each family, say whether it is intersection-closed in the sense of this lesson (the intersection of the empty subfamily being the whole set).

(a) The subgroups of a group $G$. (b) The normal subgroups of $G$. (c) The abelian subgroups of $S_3$. (d) The cyclic subgroups of $V_4$. (e) The finite subgroups of an infinite group $G$. (f) The subgroups of finite index in $\mathbb{Z}$. (g) The subsemigroups of a group $G$: the subsets $B$, the empty set included, with $bb' \in B$ for all $b, b' \in B$. (h) The transitive relations on a set $Y$, as subsets of $Y \times Y$. (i) The partial orders on $Y = \lbrace 1, 2 \rbrace$. (j) The down-sets of a poset $P$.

<details>
<summary>Solution</summary>

**Answer.** Intersection-closed: (a), (b), (g), (h), (j). Not: (c), (d), (e), (f), (i).

(a) and (b): [[grp.order.eg-closed-families-in-a-group]].

(c) The empty subfamily has intersection $S_3$, which is not abelian, since $(1\,2)(1\,3) \ne (1\,3)(1\,2)$ (the pair). Every non-empty subfamily is fine: its intersection is a subgroup of an abelian subgroup, so abelian.

(d) Again the empty subfamily fails: $V_4$ is not cyclic, as each of its elements has order at most $2$. A non-empty intersection of cyclic subgroups is a subgroup of a cyclic group, so cyclic ([[grp.foundations.subgroups-of-cyclic]]).

(e) $G$ itself is infinite, so the empty subfamily fails. Non-empty intersections of finite subgroups are finite subgroups.

(f) The family contains $\mathbb{Z}$ and is closed under intersections of two members, but $\bigcap_p p\mathbb{Z} = \lbrace 0 \rbrace$ has infinite index ([[grp.order.false-finite-index-intersections]]).

(g) $G$ is a subsemigroup. If $b, b'$ lie in every member of a non-empty family, so does $bb'$. The empty set is a subsemigroup, so intersections that come out empty cause no trouble.

(h) $Y \times Y$ is transitive. If $(x, y)$ and $(y, z)$ lie in every member of a non-empty family of transitive relations, so does $(x, z)$.

(i) The empty subfamily gives $Y \times Y$, which contains $(1, 2)$ and $(2, 1)$ with $1 \ne 2$, so it is not antisymmetric. (A non-empty intersection of partial orders is one: it contains every $(y, y)$, and antisymmetry and transitivity pass to subsets of pairs and to intersections respectively.)

(j) $P$ is a down-set, and if $y$ lies in every member of a non-empty family of down-sets and $x \le y$, then $x$ lies in each member.

The failures in (c), (d), (e) and (i) are only at the empty subfamily: adding the whole set to each of those families makes it intersection-closed.

**Techniques.** None from the registry. Each family is tested against the definition, and the empty subfamily is checked on its own.

**Where else.** [[grp.order.eg-abelian-subgroups-of-s3]], where the same family fails to be a lattice; [[grp.order.false-finite-index-intersections]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Compute:

(a) the subgroup of $\mathbb{Z}$ generated by $12$, $18$ and $27$; (b) the subgroup of $\mathbb{Q}$ generated by $\tfrac12$ and $\tfrac13$; (c) the subgroup of $\mathbb{Z}/12$ generated by $8$ and $6$; (d) $\operatorname{ncl}_{S_4}((1\,2)(3\,4))$; (e) $\operatorname{ncl}_{D_4}(s)$; (f) $\operatorname{ncl}_{A_4}((1\,2\,3))$.

<details>
<summary>Solution</summary>

**Answer.** (a) $3\mathbb{Z}$. (b) $\tfrac16\mathbb{Z}$. (c) $\lbrace 0, 2, 4, 6, 8, 10 \rbrace$. (d) $V_4$. (e) $\lbrace e, r^2, s, r^2 s \rbrace$. (f) $A_4$.

(a) From above: $d\mathbb{Z}$ contains $12$, $18$, $27$ exactly when $d$ divides all three, so the intersection of these subgroups is $3\mathbb{Z}$, since $\gcd(12, 18, 27) = 3$ and every common divisor divides $3$. From below: $27 - 2 \cdot 12 = 3$ lies in the subgroup.

(b) The subgroup is $\lbrace a/2 + b/3 : a, b \in \mathbb{Z} \rbrace = \lbrace (3a + 2b)/6 \rbrace$, and $3a + 2b$ takes every integer value, since $3 \cdot 1 + 2 \cdot (-1) = 1$. So it is $\tfrac16 \mathbb{Z}$.

(c) The subgroup is $\lbrace 8a + 6b \bmod 12 \rbrace$. Every such residue is even, and $8 + 6 = 14 \equiv 2$, so every even residue occurs.

(d) [[grp.order.eg-normal-closures]].

(e) The conjugates of $s$: $r s r^{-1} = r \cdot r s = r^2 s$, using $s r^{-1} = r s$; and $r^2 s r^{-2} = s$, as $r^2$ commutes with $s$. Every element of $D_4$ is $r^k$ or $r^k s$, and conjugating by $r^k s$ is conjugating by $s$ (which fixes $s$) and then by $r^k$. So the conjugates are $s$ and $r^2 s$. Their product is $s \cdot r^2 s = r^{-2} = r^2$, and $\lbrace e, r^2, s, r^2 s \rbrace$ is closed under products and inverses (each element has order at most $2$ and the product of two distinct non-identity elements is the third). It is generated by conjugates of $s$, so it is the normal closure by [[grp.order.generated-from-below]].

(f) Conjugating $(1\,2\,3)$ by the three non-identity elements of $V_4 \le A_4$ relabels it into $(2\,1\,4) = (1\,4\,2)$, $(3\,4\,1) = (1\,3\,4)$ and $(4\,3\,2) = (2\,4\,3)$. With $(1\,2\,3)$ these are four $3$-cycles; their inverses are four more, and with $e$ the normal closure has at least $9$ elements. Its order divides $12$ ([[grp.cosets.lagrange]]), so it is $12$: the normal closure is $A_4$.

**Techniques.** [[tech.generate-from-above-and-from-below]]: (a) is found as an intersection from above and checked by an explicit combination from below; (e) and (f) build the closure from conjugates.

**Where else.** The pair of this lesson; [[grp.order.generated-equivalence]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Use the rules for subgroups (product, inverse, identity) and compute the stages $A_0, A_1, \dots$ of [[grp.order.generated-from-below]] until they stop, for: (a) $A = \lbrace 8 \rbrace$ in $\mathbb{Z}/12$; (b) $A = \lbrace 1 \rbrace$ in $\mathbb{Z}/12$; (c) $A = \lbrace (1\,2), (1\,2\,3) \rbrace$ in $S_3$. (d) For $A = \lbrace 1 \rbrace$ in $\mathbb{Z}$, show that no stage is the whole closure.

<details>
<summary>Solution</summary>

**Answer.** (a) $A_1 = \lbrace 0, 4, 8 \rbrace$, after one stage. (b) $A_1 = \lbrace 0, 1, 2, 11 \rbrace$, $A_2 = \lbrace 0, 1, 2, 3, 4, 10, 11 \rbrace$, $A_3 = \mathbb{Z}/12$: three stages. (c) $A_1 = S_3$: one stage. (d) $A_n$ lies in the interval $[-2^n, 2^n]$.

In $\mathbb{Z}/12$ the operations are $+$, $x \mapsto -x$ and $0$.

(a) $A_1 = \lbrace 8 \rbrace \cup \lbrace 0, -8, 8 + 8 \rbrace = \lbrace 0, 4, 8 \rbrace$. This is closed: sums of elements of $\lbrace 0, 4, 8 \rbrace$ and their negatives stay in it. So $A_2 = A_1$.

(b) $A_1 = \lbrace 1 \rbrace \cup \lbrace 0, 11, 2 \rbrace$. For $A_2$, the negatives of $A_1$ are $0, 11, 1, 10$ and the sums of two elements of $A_1$ are $0, 1, 2, 3, 4, 10, 11$ (for instance $2 + 2 = 4$, $1 + 2 = 3$, $11 + 11 = 10$). So $A_2 = \lbrace 0, 1, 2, 3, 4, 10, 11 \rbrace$, which lacks $5, 6, 7, 8, 9$. In $A_3$: $5 = 1 + 4$, $6 = 2 + 4$, $7 = 3 + 4$, $8 = 4 + 4$, $9 = -3$. So $A_3 = \mathbb{Z}/12$.

(c) $A_1$ contains $(1\,2)$, $(1\,2\,3)$, $e$, the inverse $(1\,3\,2)$, and the products $(1\,2)(1\,2\,3) = (2\,3)$ and $(1\,2\,3)(1\,2) = (1\,3)$. That is all six elements.

(d) $A_0 = \lbrace 1 \rbrace \subseteq [-1, 1]$. If $A_n \subseteq [-2^n, 2^n]$, then $0$, negatives of elements of $A_n$ and sums of two of them lie in $[-2^{n+1}, 2^{n+1}]$, so $A_{n+1}$ does. So every stage is finite and is not $\mathbb{Z}$, the closure. The stages still reach every integer: $2^n \in A_n$ by induction ($2^{n} = 2^{n-1} + 2^{n-1}$), and their union is a subgroup containing $1$ by [[grp.order.generated-from-below]], so it is $\mathbb{Z}$.

**Techniques.** [[tech.iterate-until-the-chain-stabilises]]: one stage at a time, stopping when a stage adds nothing; (d) shows the chain need not stop.

**Where else.** [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]; [[grp.order.false-one-stage-is-enough]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.04 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 4.** (a) Find the smallest left coset of a subgroup of $S_3$ that contains $(1\,2)$ and $(1\,3)$. (b) Find the smallest coset of a subgroup of $\mathbb{Z}$ that contains $3$, $7$ and $15$. (c) Find the classes of the equivalence relation on $\lbrace 1, \dots, 6 \rbrace$ generated by the pairs $(1, 2)$, $(2, 3)$, $(4, 5)$, and the number of pairs in it. (d) Find the smallest transitive relation on $\lbrace 1, 2, 3 \rbrace$ containing $(1, 2)$, $(2, 3)$ and $(3, 1)$, and the smallest one containing $(1, 2)$ and $(2, 3)$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace (1\,2), (1\,3), (2\,3) \rbrace = (1\,2) A_3$. (b) $3 + 4\mathbb{Z}$. (c) $\lbrace 1, 2, 3 \rbrace$, $\lbrace 4, 5 \rbrace$, $\lbrace 6 \rbrace$; $14$ pairs. (d) All nine pairs; and $\lbrace (1, 2), (2, 3), (1, 3) \rbrace$.

(a) By [[grp.order.eg-cosets-with-the-empty-set]], with $g = (1\,2)$ the answer is $g \langle g^{-1} A \rangle$. Here $g^{-1}A = \lbrace e, (1\,2)(1\,3) \rbrace = \lbrace e, (1\,3\,2) \rbrace$, which generates $A_3$. So the answer is $(1\,2)A_3 = \lbrace (1\,2), (1\,2)(1\,2\,3), (1\,2)(1\,3\,2) \rbrace = \lbrace (1\,2), (2\,3), (1\,3) \rbrace$.

(b) With $g = 3$: $\langle 0, 4, 12 \rangle = 4\mathbb{Z}$, so the answer is $3 + 4\mathbb{Z}$.

(c) Two elements are related exactly when a zigzag of given pairs joins them ([[grp.order.generated-equivalence]]). $1, 2, 3$ are joined by $1$–$2$–$3$, and $4, 5$ by one step; $6$ meets no pair. The relation has $3^2 + 2^2 + 1^2 = 14$ pairs.

(d) The transitive relations are the closed sets of the rules $(\lbrace (x, y), (y, z) \rbrace, (x, z))$. For the first relation, the first stage adds $(1, 3)$ from $(1, 2), (2, 3)$, then $(2, 1)$ and $(3, 2)$ in the same way; the second stage adds $(1, 1)$ from $(1, 2), (2, 1)$, and $(2, 2)$ and $(3, 3)$ likewise. All nine pairs are present, and the set of all pairs is transitive. For the second, the first stage adds only $(1, 3)$, and $\lbrace (1, 2), (2, 3), (1, 3) \rbrace$ is transitive: the only chained pairs are $(1, 2), (2, 3)$. Note the transitive closure need not be reflexive; in the first relation it is, because $1$ leads back to itself.

**Techniques.** [[tech.define-the-smallest-such-object]]: (a) and (b) find the least coset by asking which subgroups $H$ make $gH$ contain the set. [[tech.generate-from-above-and-from-below]]: (c) and (d) build the closure from the given pairs.

**Where else.** [[grp.order.generated-equivalence.proof-zigzags-from-below]]; [[grp.order.eg-normal-closures]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** Which of these maps are closure operators for every group $G$ (and, in (e), every normal subgroup $N$ of $G$)? For each that is not, say which of (C1), (C2), (C3) fails, with a witness.

(a) On the subsets of a group $G$: $A \mapsto AA = \lbrace ab : a, b \in A \rbrace$. (b) $A \mapsto \bigcup_{g \in G} g A g^{-1}$. (c) $A \mapsto C_G(A)$. (d) $A \mapsto C_G(C_G(A))$. (e) On $\operatorname{Sub}(G)$, for a fixed normal subgroup $N$: $H \mapsto HN$. (f) On $\operatorname{Sub}(G)$: $H \mapsto \operatorname{core}_G(H)$.

<details>
<summary>Solution</summary>

**Answer.** Closure operators: (b), (d), (e). Not: (a), where (C1) and (C3) fail; (c), where all three fail; (f), where (C1) fails. Each of these three is still a closure operator for some groups: (a) only on the trivial group, (c) exactly when $G$ is abelian, and (f) exactly when every subgroup of $G$ is normal (see the end of this solution).

(a) Not. (C1) fails: in $C_2 = \lbrace e, g \rbrace$, $A = \lbrace g \rbrace$ gives $AA = \lbrace g^2 \rbrace = \lbrace e \rbrace$, which does not contain $g$. (C3) fails: in $C_3 = \langle g \rangle$, $A = \lbrace g \rbrace$ gives $AA = \lbrace g^2 \rbrace$ and $(AA)(AA) = \lbrace g^4 \rbrace = \lbrace g \rbrace \ne AA$. (In $C_2$, (C3) holds for this map, so $C_3$ is the smallest witness for it.) (C2) holds: if $A \subseteq B$, a product of two elements of $A$ is a product of two elements of $B$.

(b) Yes: [[grp.order.false-composite-of-closures]] checks the three axioms.

(c) Not: all three fail, in $S_3$, writing $C$ for $C_{S_3}$. (C1): $C(S_3) = Z(S_3) = \lbrace e \rbrace$ does not contain $S_3$. (C2), since the centraliser reverses inclusion: $\varnothing \subseteq S_3$ while $C(\varnothing) = S_3 \not\subseteq \lbrace e \rbrace = C(S_3)$. (C3): $C(C(S_3)) = C(\lbrace e \rbrace) = S_3 \ne \lbrace e \rbrace = C(S_3)$.

(d) Yes: it is $\rho \circ \lambda$ for the commuting relation, a closure operator by statement 3 of [[grp.order.galois-closure]] ([[grp.order.eg-commuting-relation]]).

(e) Yes. $HN$ is a subgroup because $N$ is normal ([[grp.cosets.product-is-subgroup]]). (C1): $h = he \in HN$. (C2): if $H \le K$ then $HN \subseteq KN$. (C3): $(HN)N = H(NN) = HN$, since $NN = N$. Its closed elements are the subgroups containing $N$: if $N \le H$ then $HN = H$, and $HN$ always contains $N$.

(f) Not: (C1) fails. In $S_3$, $\operatorname{core}(\langle (1\,2) \rangle) = \lbrace e \rbrace$ does not contain $\langle (1\,2) \rangle$. It satisfies (C2) and (C3) and the reverse of (C1): it is an interior operator ([[grp.order.eg-core-as-interior]]).

*Which groups.* (a) If $A \subseteq AA$ for $A = \lbrace g \rbrace$, then $g = g^2$, so $g = e$; on the trivial group the map sends $\varnothing$ to $\varnothing$ and $\lbrace e \rbrace$ to $\lbrace e \rbrace$, the identity, which is a closure operator. (c) (C1) for $A = G$ says $G \subseteq C_G(G)$, that is, $G$ is abelian; and if $G$ is abelian, $C_G(A) = G$ for every $A$, and the constant map to $G$ satisfies all three axioms. (f) (C1) says $H \le \operatorname{core}_G(H)$, so $\operatorname{core}_G(H) = H$, which holds exactly when $H$ is normal; if every subgroup is normal, the core is the identity map. In $Q_8$ every subgroup is normal, so there (f) is a closure operator.

**Techniques.** For (d), the move proposed below as *apply a Galois map three times*: $C(C(C(A))) = C(A)$ gives idempotence. Otherwise none from the registry: each axiom is tested directly, with the smallest group that breaks it.

**Where else.** [[grp.order.galois-closure.proof-apply-the-maps-three-times]]; Exercise 13.

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Prove that a map $c$ from the subsets of $X$ to the subsets of $X$ is a closure operator if and only if, for all $A, B \subseteq X$,

$$A \subseteq c(B) \iff c(A) \subseteq c(B) .$$

<details>
<summary>Solution</summary>

*Suppose $c$ is a closure operator.* If $A \subseteq c(B)$, then $c(A) \subseteq c(c(B)) = c(B)$ by (C2) and (C3). If $c(A) \subseteq c(B)$, then $A \subseteq c(A) \subseteq c(B)$ by (C1).

*Suppose the equivalence holds for all $A, B$.* (C1): take $B = A$; the right side $c(A) \subseteq c(A)$ holds, so $A \subseteq c(A)$. (C2): if $A \subseteq B$, then $A \subseteq B \subseteq c(B)$ by (C1), so $c(A) \subseteq c(B)$ by the equivalence. (C3): take the pair $(c(A), A)$; the left side $c(A) \subseteq c(A)$ holds, so $c(c(A)) \subseteq c(A)$; and $c(A) \subseteq c(c(A))$ by (C1). $\blacksquare$

The condition says that $c$, viewed as a map from $\mathcal{P}(X)$ onto the closed sets, is lower adjoint to the inclusion of the closed sets in $\mathcal{P}(X)$: $c(A) \le C$ in the closed sets exactly when $A \subseteq C$.

**Techniques.** None from the registry. The proof feeds special values into the equivalence, $B = A$ and $A$ replaced by $c(A)$, to extract each axiom.

**Where else.** [[grp.order.galois-closure.proof-apply-the-maps-three-times]], which feeds $y = f(x)$ into an equivalence in the same way; [[grp.order.eg-adjoint-pairs-of-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.07 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 7.** How many closure operators are there on a set with $1$ element? With $2$? With $3$?

<details>
<summary>Solution</summary>

**Answer.** $2$, $7$ and $61$.

By statement 3 of [[grp.order.closure-operator]] it is enough to count intersection-closed families. For a finite set these are the families $\mathcal{F}$ that contain $X$ and the intersection of any two members ([[grp.order.intersection-structure]]). Write $\mathcal{F}' = \mathcal{F} \setminus \lbrace X \rbrace$, a family of proper subsets closed under intersections of two members, since the intersection of two proper subsets is proper.

*One element.* The only proper subset is $\varnothing$: $\mathcal{F}'$ is empty or $\lbrace \varnothing \rbrace$. Two families.

*Two elements, $X = \lbrace 1, 2 \rbrace$.* Proper subsets: $\varnothing$, $\lbrace 1 \rbrace$, $\lbrace 2 \rbrace$. The only intersection that is not one of its arguments is $\lbrace 1 \rbrace \cap \lbrace 2 \rbrace = \varnothing$. So $\mathcal{F}'$ is any subset of the three, except those containing both singletons but not $\varnothing$: $8 - 1 = 7$.

*Three elements, $X = \lbrace 1, 2, 3 \rbrace$.* The proper subsets are $\varnothing$, three singletons and three two-element sets. The conditions on $\mathcal{F}'$:

- two distinct two-element sets meet in a singleton, which must be in $\mathcal{F}'$;
- two distinct singletons meet in $\varnothing$;
- a singleton $\lbrace i \rbrace$ and a two-element set not containing $i$ meet in $\varnothing$.

(All other intersections are one of the two sets.) Sort by the number $d$ of two-element sets in $\mathcal{F}'$; let $S$ be the set of singletons in it.

- $d = 0$. $\varnothing$ is forced exactly when $|S| \ge 2$. So: $|S| = 0$, $2$ choices for $\varnothing$; $|S| = 1$, $3 \times 2 = 6$; $|S| = 2$, $3$; $|S| = 3$, $1$. Total $12$.
- $d = 1$, say $\lbrace 1, 2 \rbrace$ ($3$ choices). $\varnothing$ is forced exactly when $|S| \ge 2$ or $\lbrace 3 \rbrace \in S$. So: $S$ empty, $\lbrace 1 \rbrace$ or $\lbrace 2 \rbrace$, $2$ choices each; $S = \lbrace \lbrace 3 \rbrace \rbrace$, $1$; $|S| = 2$, $3$ sets, $1$ each; $|S| = 3$, $1$. Total $11$, and $33$ over the three choices.
- $d = 2$, say $\lbrace 1, 2 \rbrace$ and $\lbrace 1, 3 \rbrace$ ($3$ choices). $\lbrace 1 \rbrace$ is forced. If $S = \lbrace \lbrace 1 \rbrace \rbrace$, $\varnothing$ is free ($\lbrace 1 \rbrace$ lies in both two-element sets): $2$. Otherwise $|S| \ge 2$ forces $\varnothing$: $S = \lbrace \lbrace 1 \rbrace, \lbrace 2 \rbrace \rbrace$, $\lbrace \lbrace 1 \rbrace, \lbrace 3 \rbrace \rbrace$ or all three, $1$ each. Total $5$, and $15$ over the choices.
- $d = 3$. All three singletons are forced, and then $\varnothing$: $1$.

Altogether $12 + 33 + 15 + 1 = 61$. The script counts the closure operators directly, among the $4096$ maps with $A \subseteq c(A)$, and the families by the number of two-element members.

**Techniques.** None from the registry. The count is moved from operators to families by the bijection, and the families are sorted by their largest proper members.

**Where else.** [[x.grp.order.poset.10]], which counts posets on four points; [[x.grp.order.lattice.16]], which counts small lattices.

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.08 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 8.** For a subset $S$ of a group $G$, the *subsemigroup generated by $S$* is the smallest subset of $G$ that contains $S$ and is closed under products. (a) Find a group $G$ and a set $S$ for which it is not $\langle S \rangle$. (b) Show that it is $\langle S \rangle$ whenever $S$ is non-empty and every element of $S$ has finite order. (c) What happens for $S = \varnothing$?

<details>
<summary>Solution</summary>

**Answer.** (a) $G = \mathbb{Z}$, $S = \lbrace 1 \rbrace$: the subsemigroup is $\lbrace 1, 2, 3, \dots \rbrace$. (c) It is $\varnothing$, while $\langle \varnothing \rangle = \lbrace e \rbrace$.

(a) The set of positive integers contains $1$ and is closed under sums. Every set containing $1$ and closed under sums contains every positive integer, by induction. So it is the subsemigroup generated by $1$, and it is not $\mathbb{Z}$.

(b) Let $T$ be the subsemigroup generated by $S$. By [[grp.order.generated-from-below]], with the single rule of products, $T$ is the set of products $s_1 s_2 \cdots s_k$ with $k \ge 1$ and $s_i \in S$. Since $\langle S \rangle$ is closed under products and contains $S$, $T \subseteq \langle S \rangle$. For the reverse it is enough that $T$ is a subgroup. Let $s \in S$ have order $m$. If $m \ge 2$, then $s^{-1} = s^{m-1}$, a product of $m - 1 \ge 1$ copies of $s$, which lies in $T$; if $m = 1$, then $s = e = s^{-1}$. So $T$ contains the inverse of each element of $S$, and then $(s_1 \cdots s_k)^{-1} = s_k^{-1} \cdots s_1^{-1}$ lies in $T$. Choose $s \in S$; then $e = s s^{-1} \in T$. So $T$ is a subgroup containing $S$, and $\langle S \rangle \subseteq T$.

(c) $\varnothing$ is closed under products, so it is the subsemigroup generated by $\varnothing$; the subgroup generated by $\varnothing$ contains $e$. In a finite group every element has finite order, so the two agree for every non-empty $S$.

**Techniques.** [[tech.inverse-is-a-power]]: in (b), the inverse of an element of finite order is a positive power of it, so closure under products already gives inverses.

**Where else.** [[grp.order.finite-monotone-bijection.proof-inverse-is-a-power]]; [[grp.foundations.finite-subgroup-test.proof-inverse-is-a-power]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.09 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 9.** Find the wrong step in this proof.

*Claim.* For every closure operator $c$ on $X$, the union of a chain of closed sets is closed.

1. Let $(C_i)_{i \in I}$ be a chain of closed sets and $U = \bigcup_i C_i$.
2. By (C1), $U \subseteq c(U)$.
3. Let $x \in c(U)$.
4. Since $c(U) = \bigcup_i c(C_i)$, there is an $i$ with $x \in c(C_i)$.
5. $C_i$ is closed, so $x \in c(C_i) = C_i \subseteq U$.
6. So $c(U) \subseteq U$, and with step 2, $c(U) = U$: $U$ is closed.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

The equality $c(U) = \bigcup_i c(C_i)$ is not available. Order-preservation gives only $\bigcup_i c(C_i) \subseteq c(U)$. The reverse holds when $c$ is algebraic, since then each $x \in c(U)$ lies in $c(F)$ for a finite $F \subseteq U$, and $F$ lies in one $C_i$ ([[grp.order.algebraic-closure-operator]]). It fails in general, and so does the claim: on $\mathbb{N}$, with the finite sets and $\mathbb{N}$ as the closed sets, the chain $\lbrace 0 \rbrace \subseteq \lbrace 0, 2 \rbrace \subseteq \cdots$ has union the even numbers, whose closure is $\mathbb{N}$, while $\bigcup_i c(C_i)$ is the even numbers ([[grp.order.false-every-closure-is-finitary]]). The other steps are correct: steps 2, 5 and 6 use (C1) and closedness as stated.

**Techniques.** None from the registry. The flaw is found by asking which property of $c$ the step uses, and noticing that it is the definition of an algebraic closure operator.

**Where else.** [[grp.order.eg-topological-closure]]; [[grp.order.union-of-chain-of-subgroups.proof-two-elements-in-one-member]], where the corresponding step is justified.

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.10 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 10.** Let $(f, g)$ be a Galois connection between posets $P$ and $Q$, and assume it is known that $f$ reverses order. Put in order the lines that prove $f(g(f(x))) = f(x)$ for $x \in P$. Two lines do not belong.

- A. The defining equivalence with $y = f(x)$, applied to $f(x) \le f(x)$, gives $x \le g(f(x))$.
- B. The same argument for the element $f(x)$ of $Q$, with the roles of $P$ and $Q$ exchanged, gives $f(x) \le f(g(f(x)))$.
- C. Applying the order-reversing map $f$ to the inequality $x \le g(f(x))$ gives $f(g(f(x))) \le f(x)$.
- D. By antisymmetry in $Q$, $f(g(f(x))) = f(x)$.
- E. Since $g \circ f$ is idempotent, $f \circ g \circ f = f$.
- F. Since $f$ is injective, $g(f(x)) = x$.

<details>
<summary>Solution</summary>

**Answer.** A, C, B, D, or A, B, C, D; E and F do not belong. Both orders are accepted: B uses only the argument of A, and C uses its conclusion.

A puts the special value $y = f(x)$ into the equivalence. C applies $f$ to A's inequality. B repeats A on the other side of the connection. D combines the two inequalities of B and C. Line E argues in a circle: the idempotence of $g \circ f$ is proved from the identity being shown ([[grp.order.galois-closure]], statement 3). And idempotence of $g \circ f$ alone does not give it: from $g(f(g(f(x)))) = g(f(x))$, cancelling $g$ needs $g$ injective on the image of $f$, which is statement 4 of [[grp.order.galois-closure]], itself proved from the identity being shown. Line F is false: in the commuting relation of $C_2$, the centraliser map sends both $\varnothing$ and $\lbrace e \rbrace$ to $C_2$, so it is not injective, and $C(C(\lbrace e \rbrace)) = C_2 \ne \lbrace e \rbrace$ ([[grp.order.false-double-centraliser]]).

**Techniques.** None from the registry; the proof is the move proposed below as *apply a Galois map three times*.

**Where else.** [[grp.order.galois-closure.proof-apply-the-maps-three-times]]; Exercise 13(b).

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** On $N_6 = \lbrace 1, 2, 3, 4, 5, 6 \rbrace$ let $a \mathrel{R} b$ mean $a \mid b$. With $\rho$ and $\lambda$ as in [[grp.order.galois-connection]], so that $\rho(A)$ is the set of common multiples of $A$ in $N_6$ and $\lambda(B)$ the set of common divisors of $B$ in $N_6$, list the closed subsets on each side and the bijection between them.

<details>
<summary>Solution</summary>

**Answer.** Seven on each side. With $\lambda$-closed sets on the left and their images under $\rho$ on the right:

$$\begin{aligned}
\lbrace 1 \rbrace &\leftrightarrow N_6, & \lbrace 1, 2 \rbrace &\leftrightarrow \lbrace 2, 4, 6 \rbrace, & \lbrace 1, 3 \rbrace &\leftrightarrow \lbrace 3, 6 \rbrace, & \lbrace 1, 2, 4 \rbrace &\leftrightarrow \lbrace 4 \rbrace, \\
\lbrace 1, 5 \rbrace &\leftrightarrow \lbrace 5 \rbrace, & \lbrace 1, 2, 3, 6 \rbrace &\leftrightarrow \lbrace 6 \rbrace, & N_6 &\leftrightarrow \varnothing . & &
\end{aligned}$$

The closed sets on the left are the sets $\lambda(B)$ (statement 4 of [[grp.order.galois-closure]]). For $B = \varnothing$, $\lambda(B) = N_6$. For $B$ non-empty, the common divisors of $B$ are the divisors of $d = \gcd(B)$, and all of them lie in $N_6$ because $d$ divides an element of $N_6$. So $\lambda(B)$ is the set of divisors of $d$, and $d$ runs through all of $N_6$ (take $B = \lbrace d \rbrace$). This gives the seven sets on the left.

The closed sets on the right are the sets $\rho(A)$. For $A = \varnothing$, $\rho(A) = N_6$. For $A$ non-empty with $m = \operatorname{lcm}(A)$, the common multiples of $A$ in $N_6$ are the multiples of $m$ in $N_6$: none if $m > 6$ (for instance $A = \lbrace 4, 6 \rbrace$, $m = 12$), and otherwise $\lbrace m, 2m, \dots \rbrace \cap N_6$, with $m$ any element of $N_6$. This gives $N_6$, $\lbrace 2, 4, 6 \rbrace$, $\lbrace 3, 6 \rbrace$, $\lbrace 4 \rbrace$, $\lbrace 5 \rbrace$, $\lbrace 6 \rbrace$ and $\varnothing$.

The bijection is $\rho$: the divisors of $d$ go to the multiples of $d$ in $N_6$, since a common multiple of all divisors of $d$ is a multiple of $d$, and $N_6$ goes to $\varnothing$. It reverses inclusion.

**Techniques.** None from the registry. Each closed set is computed as the image of a set on the other side, using $\gcd$ and $\operatorname{lcm}$.

**Where else.** [[grp.order.eg-divisibility-complete]]; [[grp.order.eg-fixed-points-and-stabilisers]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** For the commuting relation ([[grp.order.eg-commuting-relation]]), list the closed sets, that is, the centralisers $C_G(A)$ of subsets $A$, for $G = S_3$, $D_4$ and $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** $S_3$: all six subgroups. $D_4$: $D_4$, $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$, $\lbrace e, r^2, rs, r^3 s \rbrace$ and $\lbrace e, r^2 \rbrace$. $Q_8$: $Q_8$, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ and $\lbrace \pm 1 \rbrace$.

Since $C_G(A) = \bigcap_{a \in A} C_G(a)$, with $C_G(\varnothing) = G$, the closed sets are $G$ and the intersections of centralisers of single elements. For $x \notin Z(G)$, $C_G(x)$ is a proper subgroup containing $x$ and $Z(G)$.

$S_3$. $Z(S_3) = \lbrace e \rbrace$. $C((1\,2))$ contains $\langle (1\,2) \rangle$ and is proper, since $(1\,2)$ is not central. A subgroup strictly containing $\langle (1\,2) \rangle$ has order a multiple of $2$, larger than $2$ and dividing $6$ ([[grp.cosets.lagrange]]), so it is $S_3$. So $C((1\,2)) = \langle (1\,2) \rangle$, and likewise for the other transpositions; $C((1\,2\,3))$ contains $A_3$ and is proper, so it is $A_3$. Any two of these four meet in $\lbrace e \rbrace$. With $S_3$, six closed sets, which are all the subgroups.

$D_4$. $Z(D_4) = \lbrace e, r^2 \rbrace$. For $x \notin Z(D_4)$, $C(x)$ contains $x$ and $r^2$, so it contains $\lbrace e, r^2, x, r^2 x \rbrace$, which has $4$ elements; being proper, it has order $4$ and equals that set. So $C(r) = C(r^3) = \langle r \rangle$, $C(s) = C(r^2 s) = \lbrace e, r^2, s, r^2 s \rbrace$ and $C(rs) = C(r^3 s) = \lbrace e, r^2, rs, r^3 s \rbrace$. Two distinct ones of these meet in $\lbrace e, r^2 \rbrace$. Five closed sets.

$Q_8$. $Z(Q_8) = \lbrace \pm 1 \rbrace$, since $i$, $j$, $k$ do not commute with each other. $C(\pm i)$ contains $\langle i \rangle$, of order $4$, and is proper, so equals $\langle i \rangle$; likewise for $j$ and $k$. Two distinct ones meet in $\lbrace \pm 1 \rbrace$. Five closed sets.

In each group the least closed set is the centre, $C_G(G)$.

**Techniques.** None from the registry. The closed sets are built as intersections of the centralisers of single elements, each pinned down by Lagrange's theorem.

**Where else.** [[grp.order.eg-centraliser-reverses-order]]; [[grp.order.eg-fixed-points-and-stabilisers]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.13 form=prove marking=judged level=2 check=attacked -->
**Exercise 13.** Let $G$ be a group and write $C(A)$ for $C_G(A)$. Prove: (a) $A \subseteq C(C(A))$; (b) $C(C(C(A))) = C(A)$; (c) $C(A) = C(\langle A \rangle)$; (d) $A$ is commutative (any two of its elements commute) if and only if $A \subseteq C(A)$; (e) an abelian subgroup $H$ is maximal among the abelian subgroups of $G$ if and only if $C(H) = H$.

<details>
<summary>Solution</summary>

(a) and (b) are statements 1 and 2 of [[grp.order.galois-closure]] for the commuting relation, where $f = g = C$.

(c) $A \subseteq \langle A \rangle$ and $C$ reverses inclusion, so $C(\langle A \rangle) \subseteq C(A)$. Conversely, $C(C(A))$ is a centraliser, so a subgroup ([[grp.cosets.centraliser]]), and contains $A$ by (a); so it contains $\langle A \rangle$. Applying $C$ and (b): $C(\langle A \rangle) \supseteq C(C(C(A))) = C(A)$.

(d) $A \subseteq C(A)$ says that each $a \in A$ commutes with each element of $A$.

(e) Let $H$ be abelian, so $H \subseteq C(H)$ by (d). Suppose $C(H) = H$ and $H \le K$ with $K$ abelian. Then $K \subseteq C(K) \subseteq C(H) = H$, by (d) and order-reversal, so $K = H$: $H$ is maximal. Conversely, let $H$ be maximal abelian and $x \in C(H)$. The set $T = H \cup \lbrace x \rbrace$ is commutative ($H$ is abelian, and $x$ commutes with $H$ and with itself), so $T \subseteq C(T)$ by (d). The centraliser $C(T)$ is a subgroup ([[grp.cosets.centraliser]]) containing $T$, so it contains $\langle T \rangle$; and $C(T) = C(\langle T \rangle)$ by (c). So $\langle T \rangle \subseteq C(\langle T \rangle)$, and by (d) $\langle T \rangle$ is an abelian subgroup containing $H$. By maximality it equals $H$, so $x \in H$. So $C(H) \subseteq H$, and $C(H) = H$. $\blacksquare$

**Techniques.** [[tech.double-inclusion]] in (c) and (e). The move proposed below as *apply a Galois map three times* gives (b), and is used again in (c).

**Where else.** [[grp.order.eg-maximal-abelian-subgroups]]; Exercise 10.

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $f \colon G \to H$ be a homomorphism with kernel $N$. For subgroups $A \le G$ and $B \le H$ prove:

(a) for every family $(A_i)$ of subgroups of $G$, $f\bigl(\langle \bigcup_i A_i \rangle\bigr) = \langle \bigcup_i f(A_i) \rangle$; and for every family $(B_i)$ of subgroups of $H$, $f^{-1}\bigl(\bigcap_i B_i\bigr) = \bigcap_i f^{-1}(B_i)$;
(b) $f^{-1}(f(A)) = AN$ and $f(f^{-1}(B)) = B \cap f(G)$;
(c) $A \mapsto f(A)$ is an order isomorphism from the subgroups of $G$ containing $N$ onto the subgroups of $f(G)$, with inverse $B \mapsto f^{-1}(B)$.

<details>
<summary>Solution</summary>

Write $f_\ast \colon \operatorname{Sub}(G) \to \operatorname{Sub}(H)$ for the image map, $f_\ast(A) = f(A)$, and $f^\ast \colon \operatorname{Sub}(H) \to \operatorname{Sub}(G)$ for the preimage map, $f^\ast(B) = f^{-1}(B)$. By statement 1 of [[grp.order.maps-induced-on-subgroups]], $f_\ast(A) \le B \iff A \le f^\ast(B)$: image is lower adjoint to preimage.

(a) By statement 6 of [[grp.order.galois-closure]], the lower adjoint preserves every supremum and the upper adjoint every infimum. In $\operatorname{Sub}(G)$ the supremum of a family is the subgroup generated by the union and the infimum is the intersection ([[grp.order.intersection-structure]]). (For the empty family the identities read $f(\lbrace e \rbrace) = \lbrace e \rbrace$ and $f^{-1}(H) = G$.)

(b) Let $x \in G$. Then $x \in f^{-1}(f(A))$ iff $f(x) = f(a)$ for some $a \in A$, iff $a^{-1}x \in N$ for some $a \in A$, iff $x \in aN$ for some $a \in A$, iff $x \in AN$. For the second: $f(f^{-1}(B)) \subseteq B$, and it lies in $f(G)$. If $b \in B \cap f(G)$, say $b = f(x)$, then $x \in f^{-1}(B)$ and $b \in f(f^{-1}(B))$.

(c) By statement 6 of [[grp.order.galois-closure]], $f_\ast$ and $f^\ast$ restrict to mutually inverse order isomorphisms between the closed elements of $f^\ast \circ f_\ast$ and the elements fixed by $f_\ast \circ f^\ast$. By (b), $A$ is closed iff $AN = A$, iff $N \le A$; and $B$ is fixed iff $B \cap f(G) = B$, iff $B \le f(G)$. $\blacksquare$

When $f$ is the quotient map $G \to G/N$, (c) is the correspondence between the subgroups of $G$ containing $N$ and the subgroups of $G/N$ ([[grp.homs.correspondence]]).

**Techniques.** The move proposed below as *compare the upper bounds* is what statement 6 uses for (a). [[tech.chase-one-element]] in (b).

**Where else.** [[grp.order.false-image-preserves-intersections]], where the other halves fail; [[grp.order.eg-adjoint-pairs-of-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** (a) Prove that a subgroup $K$ of $G$ is finitely generated if and only if, whenever $K$ lies in the subgroup generated by the union of a family $(H_i)_{i \in I}$ of subgroups, it lies in the subgroup generated by the union of finitely many of them. (b) Prove that a finitely generated group is not the union of a chain of proper subgroups. (c) Prove that a countable group that is not finitely generated is the union of a chain of proper subgroups.

<details>
<summary>Solution</summary>

(a) *Suppose $K = \langle F \rangle$ with $F$ finite.* For each finite $J \subseteq I$ let $H_J = \langle \bigcup_{j \in J} H_j \rangle$. These form a directed family of subgroups ($H_J$ and $H_{J'}$ lie in $H_{J \cup J'}$), and it is non-empty ($J = \varnothing$). By [[grp.order.union-of-chain-of-subgroups]] its union $U$ is a subgroup. It contains each $H_i$, so it contains $\langle \bigcup_i H_i \rangle$, which contains $K$ and so $F$. The finitely many elements of $F$ lie in finitely many members $H_{J_1}, \dots, H_{J_m}$, hence all in $H_{J}$ with $J = J_1 \cup \cdots \cup J_m$ finite. So $K = \langle F \rangle \le H_J$.

*Conversely*, take the family $\langle x \rangle$, $x \in K$. Their union generates $K$, so $K \le \langle x_1, \dots, x_n \rangle$ for finitely many $x_i \in K$; and $\langle x_1, \dots, x_n \rangle \le K$. So $K = \langle x_1, \dots, x_n \rangle$.

(b) Let $G = \langle x_1, \dots, x_n \rangle$ and suppose $G$ is the union of a chain $\mathcal{C}$ of proper subgroups. Each $x_i$ lies in a member, and of finitely many members of a chain one contains the others; so some member $M$ contains all the $x_i$ (any member will do if $n = 0$, since chains are non-empty). Then $G = \langle x_1, \dots, x_n \rangle \le M$, against $M$ being proper.

(c) Let $G$ be countable and not finitely generated. Then $G$ is infinite (a finite group is generated by its elements); list it as $g_1, g_2, g_3, \dots$. Put $H_n = \langle g_1, \dots, g_n \rangle$. Then $H_1 \le H_2 \le \cdots$ is a chain, each $H_n$ is proper because it is finitely generated and $G$ is not, and every $g_k$ lies in $H_k$, so the union is $G$. $\blacksquare$

The statement of (c) also holds for uncountable groups, by listing the elements along a well-ordering of the shortest possible length ([[grp.order.well-ordering-theorem]]); that argument is not given here. In the language of lattices, (a) says that the finitely generated subgroups are the *compact* elements of $\operatorname{Sub}(G)$.

**Techniques.** [[tech.finitely-many-elements-lie-in-one-member]] in (a) and (b). [[tech.enumerate-and-build]] in (c): the chain is built by adjoining the listed elements one at a time.

**Where else.** [[grp.order.maximal-subgroup-exists]]; [[grp.order.algebraic-closure-operator.proof-finite-subsets-form-a-directed-family]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.16 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 16.** Let $c_1$ and $c_2$ be closure operators on a set $X$. True or false?

(a) $c_2 \circ c_1$ is a closure operator. (b) $A \mapsto c_1(A) \cap c_2(A)$ is a closure operator. (c) $A \mapsto c_1(A) \cup c_2(A)$ is a closure operator. (d) Every order-preserving map $d$ on the subsets of $X$ with $d \circ d = d$ is a closure operator.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) False.

(a) [[grp.order.false-composite-of-closures]].

(b) Let $d(A) = c_1(A) \cap c_2(A)$. (C1): $A$ lies in both. (C2): both $c_i$ preserve inclusion, so their intersection does. (C3): $d(A) \subseteq c_1(A)$, so $c_1(d(A)) \subseteq c_1(c_1(A)) = c_1(A)$, and likewise for $c_2$; so $d(d(A)) \subseteq d(A)$, and the reverse is (C1). Its closed sets are the sets $C_1 \cap C_2$ with $C_i$ closed for $c_i$: if $A = C_1 \cap C_2$ then $c_i(A) \subseteq C_i$, so $d(A) \subseteq A$.

(c) On $X = \lbrace 1, 2, 3, 4 \rbrace$ let $c_1$ have closed sets $\varnothing$, $\lbrace 1, 2 \rbrace$, $X$ and $c_2$ have closed sets $\varnothing$, $\lbrace 2, 3 \rbrace$, $X$; both families are intersection-closed. With $d(A) = c_1(A) \cup c_2(A)$: $d(\lbrace 2 \rbrace) = \lbrace 1, 2 \rbrace \cup \lbrace 2, 3 \rbrace = \lbrace 1, 2, 3 \rbrace$, and $d(\lbrace 1, 2, 3 \rbrace) = X \cup X = X$. So $d$ is not idempotent.

(d) On $X = \lbrace 1 \rbrace$ the constant map $d(A) = \varnothing$ preserves inclusion and is idempotent, but $d(X) \not\supseteq X$. More interesting witnesses are interior operators, such as the core ([[grp.order.eg-core-as-interior]]).

**Techniques.** [[tech.drop-a-hypothesis]] in (d): (C1) is the axiom dropped, and an interior operator keeps the other two.

**Where else.** [[grp.order.false-fixed-point-without-hypotheses]]; [[grp.order.false-composite-of-closures]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.17 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 17.** A subgroup $P$ is *perfect* if it equals its derived subgroup $[P, P]$ ([[grp.solvable.derived-subgroup]]). (a) Show that in $\operatorname{Sub}(G)$ the join of any family of normal subgroups is normal, the join of any family of characteristic subgroups is characteristic, and the join of any family of perfect subgroups is perfect. (b) Deduce that every subgroup $H$ contains a largest normal subgroup of $G$, a largest characteristic subgroup of $G$, and a largest perfect subgroup, and that each of the three maps $H \mapsto$ (that subgroup) is an interior operator on $\operatorname{Sub}(G)$. (c) Find the largest perfect subgroup of $S_4$ and of $A_5$.

<details>
<summary>Solution</summary>

**Answer.** (c) $\lbrace e \rbrace$ and $A_5$.

(a) Let $(K_i)$ be a family and $J = \langle \bigcup_i K_i \rangle$; for the empty family $J = \lbrace e \rbrace$, which is normal, characteristic and perfect. *Normal*: the union of normal subgroups is closed under conjugation, and by the description of normal closures in [[grp.order.generated-from-below]] the subgroup generated by a set closed under conjugation is its normal closure, so it is normal. *Characteristic*: an automorphism $\alpha$ carries $\langle S \rangle$ onto $\langle \alpha(S) \rangle$, since it carries products and inverses to products and inverses; so $\alpha(J) = \langle \bigcup_i \alpha(K_i) \rangle = J$. *Perfect*: each $K_i = [K_i, K_i] \le [J, J]$, so $[J, J]$ is a subgroup containing every $K_i$, and $J \le [J, J] \le J$.

(b) This is the dual form of statement 5 of [[grp.order.closure-operator]] for the complete lattice $\operatorname{Sub}(G)$: a set of subgroups that contains the join of each of its subsets is the set of fixed elements of the interior operator $H \mapsto \bigvee \lbrace K \in \mathcal{O} : K \le H \rbrace$. For normal subgroups this is the core ([[grp.order.eg-core-as-interior]]).

(c) $S_4$: its derived series is $S_4 > A_4 > V_4 > \lbrace e \rbrace$ ([[grp.solvable.derived-series]]). If $P \le S_4$ is perfect, then $P = [P, P] \le [S_4, S_4] = A_4$, and repeating, $P \le V_4$ and then $P \le \lbrace e \rbrace$. So the only perfect subgroup is $\lbrace e \rbrace$. $A_5$: $[A_5, A_5]$ is a normal subgroup ([[grp.solvable.derived-subgroup]]), and it is not $\lbrace e \rbrace$ because $A_5$ is not abelian; $A_5$ is simple ([[grp.zoo.a5]]), so $[A_5, A_5] = A_5$, and $A_5$ itself is the largest perfect subgroup.

**Techniques.** [[tech.dualise-the-statement]]: the correspondence between closure operators and meet-closed sets is turned upside down into one between interior operators and join-closed sets.

**Where else.** [[grp.order.eg-core-as-interior]]; [[tech.define-the-smallest-such-object]], whose move includes "the largest object inside".

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.18 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 18.** Let $G$ act on a set $Y$, and call a subgroup of $G$ *closed* if it is the pointwise stabiliser $G_B$ of some $B \subseteq Y$ ([[grp.order.eg-fixed-points-and-stabilisers]]). Which subgroups of $S_3$ are closed for its action on $\lbrace 1, 2, 3 \rbrace$? Can you find an action of $S_3$ for which every subgroup is closed? One for which only $S_3$ and $\lbrace e \rbrace$ are? What can be said in general?

<details>
<summary>Solution</summary>

*The natural action.* By [[grp.order.eg-fixed-points-and-stabilisers]], the closed subgroups are $S_3$, the three subgroups of order $2$ and $\lbrace e \rbrace$; $A_3$ is not closed.

*Every subgroup closed.* What is missing is $A_3$, so add a point whose stabiliser is $A_3$. Let $S_3$ act on $Y = \lbrace 1, 2, 3, +, - \rbrace$, permuting $1, 2, 3$ as before, fixing $+$ and $-$ by even permutations and exchanging them by odd ones. This is an action because the parity of a product is the sum of the parities. The stabiliser of $+$ is $A_3$, and the subgroups closed before are still closed ($G_{\lbrace 1 \rbrace}$ is unchanged), so all six subgroups are closed.

*Only $S_3$ and $\lbrace e \rbrace$.* The action of $S_3$ on itself by left multiplication: $g \cdot y = gy$. Here $G_y = \lbrace e \rbrace$ for every $y$, so $G_B = \lbrace e \rbrace$ for $B \ne \varnothing$, and $G_\varnothing = S_3$.

*In general.* (i) $G_B = \bigcap_{y \in B} G_y$, so the closed subgroups are the intersections of point stabilisers, with $G$ as the empty intersection. (ii) $H$ is closed exactly when $H = G_{\operatorname{Fix}(H)}$ (statement 4 of [[grp.order.galois-closure]]). (iii) Every subgroup $H$ is a point stabiliser for some action: in the action of $G$ on the left cosets of $H$, the stabiliser of the coset $H$ is $H$. So in the action on the disjoint union of all the sets of left cosets, every subgroup is closed; the action on $\lbrace 1, 2, 3, +, - \rbrace$ above is the part of this one that is needed for $S_3$. (iv) $G_Y$, the least closed subgroup, is the kernel of the action, so $\lbrace e \rbrace$ is closed exactly when the action is faithful; for the trivial action only $G$ is closed. A reader might go on to ask which families of subgroups arise as the closed subgroups of some action; by (i) such a family must contain $G$ and be intersection-closed, and it must contain the conjugates of its members, since $G_{g \cdot B} = g G_B g^{-1}$, where $g \cdot B = \lbrace g \cdot y : y \in B \rbrace$.

**Techniques.** [[tech.build-a-set-to-act-on]]: the points $+$ and $-$, and the cosets in (iii), are built so that a given subgroup appears as a stabiliser.

**Where else.** [[grp.actions.cauchy]]; [[grp.sylow.existence]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.19 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 19.** Let $X = \lbrace 1, 2, 3 \rbrace$ and $\mathcal{S} = \lbrace \lbrace 1, 2 \rbrace, \lbrace 2, 3 \rbrace \rbrace$. Find (a) the topology on $X$ generated by $\mathcal{S}$, and (b) the $\sigma$-algebra generated by $\mathcal{S}$.

<details>
<summary>Solution</summary>

**Answer.** (a) $\lbrace \varnothing, \lbrace 2 \rbrace, \lbrace 1, 2 \rbrace, \lbrace 2, 3 \rbrace, X \rbrace$. (b) All eight subsets of $X$.

(a) From below, as in [[grp.order.eg-topologies-and-sigma-algebras]]: the finite intersections of members of $\mathcal{S}$ are $X$, $\lbrace 1, 2 \rbrace$, $\lbrace 2, 3 \rbrace$ and $\lbrace 1, 2 \rbrace \cap \lbrace 2, 3 \rbrace = \lbrace 2 \rbrace$; their unions add $\varnothing$ and nothing else, since $\lbrace 1, 2 \rbrace \cup \lbrace 2, 3 \rbrace = X$ and the other unions are one of the sets. The five sets are closed under unions and under intersections of two, so they form a topology, and every topology containing $\mathcal{S}$ contains them.

(b) A $\sigma$-algebra containing $\mathcal{S}$ contains the complements $\lbrace 3 \rbrace$ and $\lbrace 1 \rbrace$, their union $\lbrace 1, 3 \rbrace$ and its complement $\lbrace 2 \rbrace$. So it contains every singleton, and so every subset as a finite union of singletons. $\mathcal{P}(X)$ is a $\sigma$-algebra.

**Techniques.** [[tech.generate-from-above-and-from-below]]: in (a) the topology is built in two stages and checked to be a member of the family.

**Where else.** The pair; [[grp.order.generated-equivalence]].

</details>

<!-- unit: kind=exercise id=x.grp.order.closure-operator.20 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 20.** In $\mathbb{R}^2$ let $p = (0, 0)$, $q = (3, 0)$, $r = (0, 3)$ and $A = \lbrace p, q, r \rbrace$. Take the rules of [[grp.order.convex-sets]], "with two points, every point of the segment between them", and the stages $A_0 = A$, $A_1$, $A_2$ of [[grp.order.generated-from-below]]. (a) Describe $A_1$. (b) Does $(1, 1)$ lie in $A_1$? In $A_2$? (c) Show that $A_2 = \operatorname{conv}(A)$.

<details>
<summary>Solution</summary>

**Answer.** (a) The three sides of the triangle $pqr$. (b) Not in $A_1$; in $A_2$. (c) Two stages reach the whole closed triangle.

(a) A rule with premises in $A_0$ gives a point of a segment between two of the three points (with equal points giving the point itself). So $A_1$ is the union of the segments $pq$, $qr$ and $rp$.

(b) The three sides lie on the lines $y = 0$, $x = 0$ and $x + y = 3$, and $(1, 1)$ is on none of them; so $(1, 1) \notin A_1$. The midpoint $m = (\tfrac32, 0)$ of $pq$ is in $A_1$, and so is $r$. Then $\tfrac23 m + \tfrac13 r = (1, 0) + (0, 1) = (1, 1)$, so $(1, 1) \in A_2$. (It is the centroid $\tfrac13(p + q + r)$.)

(c) Each stage lies in the closure, so $A_2 \subseteq \operatorname{conv}(A)$. By statement 3 of [[grp.order.convex-sets]], a point of $\operatorname{conv}(A)$ is $x = ap + bq + cr$ with $a, b, c \ge 0$ and $a + b + c = 1$. If $c = 1$ then $x = r \in A_2$. Otherwise $y = \frac{a}{1 - c} p + \frac{b}{1 - c} q$ is a point of the segment $pq$, so $y \in A_1$, and $x = (1 - c) y + c r$ lies on the segment from $y$ to $r \in A_1$; so $x \in A_2$.

**Techniques.** [[tech.generate-from-above-and-from-below]]: the hull from above (statement 3) is compared with the stages from below.

**Where else.** [[grp.order.convex-sets.proof-segments-and-combinations]]; Exercise 3.

</details>

## Techniques in this lesson

**[[tech.define-the-smallest-such-object]]: define the object as the smallest of its kind containing the data, and get it as an intersection.** It is the content of [[grp.order.intersection-structure]] and statement 1 of [[grp.order.closure-operator]], and it is used for the cosets in [[grp.order.eg-cosets-with-the-empty-set]] and Exercise 4, for topologies and $\sigma$-algebras in [[grp.order.eg-topologies-and-sigma-algebras]], for the convex hull in [[grp.order.convex-sets]], and in its "largest inside" form for interior operators in Exercise 17. Where else: [[grp.foundations.generated-subgroup]]; [[grp.cosets.normal-closure]]; [[grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds]].

**[[tech.generate-from-above-and-from-below]]: describe the smallest closed object as an intersection and as everything reached in finitely many steps, then show they agree.** It is the pair, [[grp.order.generated-from-below.proof-the-union-of-the-stages-is-closed]] and [[grp.order.convex-sets.proof-segments-and-combinations]], and it is used in Exercises 2, 4, 19 and 20. Where else: [[grp.order.generated-equivalence]]; [[grp.foundations.generated-subgroup]].

**[[tech.double-inclusion]].** Used in [[grp.order.closure-operator.proof-closed-sets-and-back]] ($c(A)$ against the intersection of the closed sets containing $A$), in Proof A of [[grp.order.galois-closure]] ($fgf(x) \le f(x)$ and the reverse) and in Exercise 13. Where else: [[grp.order.supremum.proof-two-least-upper-bounds-agree]].

**[[tech.finitely-many-elements-lie-in-one-member]].** Used in [[grp.order.generated-from-below.proof-the-union-of-the-stages-is-closed]] (the premises of a rule lie in one stage), in [[grp.order.algebraic-closure-operator.proof-finite-subsets-form-a-directed-family]] and in Exercise 15; its failure is [[grp.order.false-every-closure-is-finitary]]. Where else: [[grp.order.union-of-chain-of-subgroups.proof-two-elements-in-one-member]]; [[grp.order.false-union-of-chain-of-proper]].

**[[tech.least-fixed-point]].** Used in [[grp.order.generated-from-below.proof-least-fixed-point-of-one-round]], where the closure of a set is the least fixed point of one round of rules. Where else: [[grp.order.knaster-tarski.proof-meet-of-the-pre-fixed-points]]; [[x.grp.order.lattice.13]].

**[[tech.dualise-the-statement]].** Used for interior operators (statement 5 of [[grp.order.closure-operator]], [[grp.order.eg-core-as-interior]], Exercise 17), for $g \circ f \circ g = g$ and the statement on $g$ in [[grp.order.galois-closure]], and for the order-preserving form, which is a Galois connection with one order reversed. Where else: [[grp.order.lattice.proof-order-to-operations-and-back]]; [[grp.order.complete-lattice]].

**[[tech.iterate-until-the-chain-stabilises]].** Used in Exercise 3. Where else: [[grp.order.knaster-tarski.proof-iterate-from-the-bottom]]; [[grp.order.acc-iff-maximal-condition]].

**[[tech.inverse-is-a-power]].** Used in Exercise 8(b). Where else: [[grp.order.finite-monotone-bijection.proof-inverse-is-a-power]].

**[[tech.enumerate-and-build]].** Used in Exercise 15(c). Where else: [[grp.order.maximal-subgroup-exists.proof-enumerate-a-countable-group]].

**[[tech.build-a-set-to-act-on]].** Used in Exercise 18. Where else: [[grp.actions.cauchy]]; [[grp.sylow.existence]].

**[[tech.chase-one-element]]: follow one arbitrary element through the definitions.** Proposed in this cluster's `proposals.yaml`. Used in Exercise 14(b), where $x \in f^{-1}(f(A))$ is followed to $x \in AN$ and back, and an element of $B \cap f(G)$ to $f(f^{-1}(B))$. Where else: [[grp.order.image-and-preimage.proof-chase-one-element]]; [[x.grp.order.sets-families-multisets.03]].

**[[tech.drop-a-hypothesis]].** Used in Exercise 16(d), and in the false statements on chains of closed sets and on composites, which drop finitariness and the compatibility of two closure operators. Where else: [[grp.order.false-fixed-point-without-hypotheses]].

Two moves of this lesson are in neither the registry nor this cluster's proposals. *Apply a Galois map three times*: from $x \le g(f(x))$, apply the order-reversing $f$ and compare with the same inequality on the other side, to get $f \circ g \circ f = f$; it is the whole of [[grp.order.galois-closure.proof-apply-the-maps-three-times]], and it is used in Exercises 5(d), 10 and 13(b, c). *Compare the upper bounds*: to show $f(\bigvee S) = \bigvee f(S)$ for a lower adjoint, show that the two have the same upper bounds by a chain of equivalences; it is [[grp.order.galois-closure.proof-compare-the-upper-bounds]], and it is what Exercise 14(a) and [[grp.order.eg-adjoint-pairs-of-subgroups]] rely on. The blueprint also names *generate from below by stages*; this lesson treats it as part of [[tech.generate-from-above-and-from-below]] and of [[tech.iterate-until-the-chain-stabilises]].

Exercises 1, 6, 7, 9, 10, 11 and 12, and all of Exercise 5 except part (d), use none of these; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** Complete lattices ([[grp.order.complete-lattice]]): an intersection-closed family is complete because it has all infima. The fixed-point theorem ([[grp.order.knaster-tarski]]) gives the second proof of generation from below. The group examples use subgroups, normal subgroups, cores, centralisers and actions.
- **One structure, three descriptions.** Intersection-closed families, closure operators ([[grp.order.closure-operator]]) and, for algebraic closures, sets of finitary rules ([[grp.order.algebraic-closure-operator]]) carry the same information. Generated subgroups ([[grp.foundations.generated-subgroup]]), normal closures ([[grp.cosets.normal-closure]]), generated equivalence relations ([[grp.order.generated-equivalence]]) and convex hulls ([[grp.order.convex-sets]]) are instances, each with a description from above and one from below ([[grp.order.generated-from-below]]).
- **Finitary or not.** The union of a chain of subgroups is a subgroup ([[grp.order.union-of-chain-of-subgroups]]) because the group operations take finitely many arguments; this is the property that Zorn's lemma for families of sets needs ([[grp.order.zorn-for-set-families]]). Topologies, $\sigma$-algebras and topological closure take infinitely many, and the property fails ([[grp.order.false-every-closure-is-finitary]], [[grp.order.eg-topological-closure]]).
- **Galois connections.** A relation gives a Galois connection, and every Galois connection gives two closure operators with order-reversed lattices of closed sets ([[grp.order.galois-closure]]). Centralisers, pointwise stabilisers and fixed points come this way ([[grp.order.eg-commuting-relation]], [[grp.order.eg-fixed-points-and-stabilisers]]). The order-preserving form covers image and preimage ([[grp.order.maps-induced-on-subgroups]]) and normal closure, inclusion and core ([[grp.order.eg-adjoint-pairs-of-subgroups]]); from it the correspondence theorem ([[grp.homs.correspondence]]) follows (Exercise 14).
- **What uses it.** The subgroup lattice ([[grp.order.subgroup-lattice]]) is the lattice of closed sets of the subgroup closure, and its joins are closures of unions; modular lattices ([[grp.order.modular-lattice]]) study the lattice of normal subgroups, closed under joins by Exercise 17.
- **Easily confused.** The closure of a union is not the union of the closures, nor the closure of an intersection the intersection ([[grp.order.false-closure-of-union]], [[grp.order.false-closure-of-intersection]]); one stage of operations is not the closure ([[grp.order.false-one-stage-is-enough]]); the double centraliser is a closure, not the identity ([[grp.order.false-double-centraliser]]).

## Check record

**Attack, round 1.** On 5 December 2026 one attacker, given only this file, read the whole lesson. It examined every unit, so every unit is marked `attacked`, together with `script` where the script asserts its concrete claims. It re-derived every proof line by line except at the places named below, and confirmed every concrete claim, including the counts $2$, $7$ and $61$, the stages in $\mathbb{Z}/12$, the closed sets in $S_3$, $D_4$ and $Q_8$, every witness to a false statement and both chains of topologies on $\mathbb{N}$, and the solutions of Exercises 1 to 4, 6 to 9, 11, 12 and 15 to 20. It raised 8 objections: 1 error, 1 gap, 2 unclear, 4 nits. The writer re-derived each before acting on it and accepted all 8. None is open and no unit is disputed. Nothing here has been read by a mathematician.

1. **[[grp.order.false-composite-of-closures]]**, "Where the argument fails" (error). It said that (C3) for $c_2 \circ c_1$ "would need $c_1$ to leave $c_2$-closed sets $c_2$-closed". In the unit's own witness that condition holds (the subgroup generated by a set closed under conjugation is closed under conjugation), yet $c_2 \circ c_1$ fails (C3). The attacker brute-forced all $61 \times 61$ pairs of closure operators on a set of three points: the stated condition is not necessary, and the condition with the roles exchanged decides exactly. Checked and confirmed, by hand and by script. If $c_2$ leaves $c_1$-closed sets $c_1$-closed, then $c_1$ fixes $c_2(c_1(A))$ and $c_2 c_1 c_2 c_1(A) = c_2 c_2 c_1(A) = c_2 c_1(A)$; conversely, if $c_2 \circ c_1$ satisfies (C3), then $c_2 c_1(A) \subseteq c_1 c_2 c_1(A) \subseteq c_2 c_1 c_2 c_1(A) = c_2 c_1(A)$ by (C1) for $c_1$ and $c_2$. *Fixed:* the paragraph now states the criterion as an equivalence, "(C3) for $c_2 \circ c_1$ holds exactly when $c_2$ leaves $c_1$-closed sets $c_1$-closed, that is, when $c_1(c_2(c_1(A))) = c_2(c_1(A))$ for every $A$", proves both directions, explains $c_1 \circ c_2$ and $c_2 \circ c_1$ in the witness by it, and notes that the old condition holds in the witness. The script now asserts the criterion, in both forms, on all $61 \times 61$ pairs on three points, that the old condition disagrees with it for some pair, and, in $S_3$, that $c_1$ leaves $c_2$-closed sets $c_2$-closed while $c_2(\langle (1\,2) \rangle)$ is not a subgroup.
2. **[[x.grp.order.closure-operator.05]]** (gap: the rule-marked answer key was incomplete). The exercise asks which of (C1), (C2), (C3) fails. In (a) only (C1) was named, but (C3) fails too: in $C_3 = \langle g \rangle$ with $A = \lbrace g \rbrace$, $AA = \lbrace g^2 \rbrace$ and $(AA)(AA) = \lbrace g \rbrace$. In (c) only (C1) and (C2) were named, but $C(C(S_3)) = S_3 \ne \lbrace e \rbrace = C(S_3)$. Checked and confirmed; (f) was already complete ((C1) fails, (C2) and (C3) hold), and in (a) (C2) holds and $C_3$ is the smallest witness for (C3), since in $C_2$ the map satisfies (C3). The writer also noticed that "not" can only mean "not for every group": in the trivial group (a) is the identity, in an abelian group (c) is the constant map to $G$, and in $Q_8$ the core is the identity. *Fixed:* the answer and each part now list every failing axiom with a witness for each, and say which axioms hold; a closing paragraph says for which groups (a), (c) and (f) are closure operators (only the trivial group; exactly the abelian groups; exactly the groups whose subgroups are all normal), with proofs. The script asserts each witness, that (C2) holds for (a) on the subsets of $C_3$, that (C3) holds for (a) in $C_2$, that (C2) and (C3) hold for (f) in $S_3$, and the three characterisations on the groups $C_1$, $C_2$, $C_3$, $C_4$, $V_4$, $S_3$, $D_4$ and $Q_8$.
3. **[[grp.order.false-one-stage-is-enough]]** (unclear). "In particular, '$HK$ is the join …' and 'the union of the conjugates of $H$ is its normal closure'" presented the two claims as consequences of the main false claim, which they are not. Checked and confirmed. *Fixed:* "Two relatives, also false: …".
4. **[[grp.order.generated-from-below]]** (unclear). "The proofs of the last two descriptions are at the end of Proof A" was wrong: the end of Proof A proves the descriptions of generated subgroups and of normal closures, the first two instances, while the description of the equivalence relation by zigzags is proved in [[grp.order.generated-equivalence]]. Also "the pairs in the stages are those joined by zigzags" should speak of the union of the stages. Checked and confirmed. *Fixed:* both sentences, and the same wording in the reason of the matching connection in the front matter.
5. **[[x.grp.order.closure-operator.10]]** (nit). Line E was called circular, but it is also simply invalid: $g \circ f \circ g \circ f = g \circ f$ does not give $f \circ g \circ f = f$ unless $g$ is injective. Checked and confirmed. *Fixed:* the solution now says that the inference does not follow in any case, since cancelling $g$ needs $g$ injective, and points to the non-injective centraliser of line F's witness.
6. **[[x.grp.order.closure-operator.13]]** (nit). In (e), "by (c) and (d) $\langle H \cup \lbrace x \rbrace \rangle \subseteq C(H \cup \lbrace x \rbrace)$" also uses that $C(H \cup \lbrace x \rbrace)$ is a subgroup containing $H \cup \lbrace x \rbrace$. Checked and confirmed. *Fixed:* the step now writes $T = H \cup \lbrace x \rbrace$, gets $T \subseteq C(T)$ from (d), cites [[grp.cosets.centraliser]] for $C(T)$ being a subgroup, so that it contains $\langle T \rangle$, and then uses (c) and (d).
7. **[[x.grp.order.closure-operator.14]]** (nit). In (c), $f_\ast$ and $f^\ast$ were used without definition. Checked and confirmed. *Fixed:* the solution now defines them at the start as the image and preimage maps between $\operatorname{Sub}(G)$ and $\operatorname{Sub}(H)$.
8. **[[grp.order.false-closure-of-union]]** and **[[grp.order.false-finite-index-intersections]]** (nit). The first cites [[grp.order.image-and-preimage]] and the second [[grp.cosets.poincare]] (the objection named only the first unit), and neither id was in `assumes`. Checked and confirmed. *Fixed:* both are added to `assumes`, each with the unit that uses it and what for.

**Units whose text changed after round 1.** For the error, the gap and the unclear points (objections 1 to 4): [[grp.order.false-composite-of-closures]], [[x.grp.order.closure-operator.05]], [[grp.order.false-one-stage-is-enough]], [[grp.order.generated-from-below]]. For the nits (objections 5 to 8): [[x.grp.order.closure-operator.10]], [[x.grp.order.closure-operator.13]], [[x.grp.order.closure-operator.14]]. Also the front matter (`assumes`: entries for [[grp.order.image-and-preimage]] and [[grp.cosets.poincare]], and the reason for [[grp.zoo.q8]]; the reason of the connection from [[grp.order.generated-equivalence]]; `checks`), and this record. The script gained the checks of objections 1 and 2. Round 2 attacked these changes.

**Attack, round 2.** On 5 December 2026 a second attacker, given only this file, read the seven units changed in round 1 ([[grp.order.false-composite-of-closures]], [[x.grp.order.closure-operator.05]], [[grp.order.false-one-stage-is-enough]], [[grp.order.generated-from-below]] with Proof A, [[x.grp.order.closure-operator.10]], [[x.grp.order.closure-operator.13]], [[x.grp.order.closure-operator.14]]) and the front matter, relying on [[grp.order.closure-operator]], both proofs of [[grp.order.galois-closure]], [[grp.order.eg-commuting-relation]], [[grp.order.false-double-centraliser]] and Exercise 3. It found no error and no gap. It confirmed the criterion for $c_2 \circ c_1$ in both directions (no disagreement over the $61 \times 61$ pairs on three points), every claim of Exercise 5 on the eight groups, the witnesses of the false statement on one stage, and the fixes to objections 3, 4, 6 and 7. It raised 5 objections: 2 unclear, 3 nits. The writer re-derived each and accepted all 5. None is open and no unit is disputed.

9. **[[x.grp.order.closure-operator.10]]** (unclear; introduced by the fix to objection 5). The solution said that line E's inference "does not follow in any case", since cancelling $g$ needs $g$ injective, "and a Galois map need not be, as the witness to line F shows". But $f(g(f(x))) = f(x)$ holds in every Galois connection, and cancelling $g$ needs $g$ injective only on the image of $f$, which always holds there (statement 4 of [[grp.order.galois-closure]]: $f(x)$ and $f(g(f(x)))$ are both closed, and $g$ is injective on closed elements). The witness to line F is beside the point: in $C_2$ every centraliser is $C_2$, so the image of the centraliser map is the single set $C_2$, on which it is injective. Checked and confirmed. (The attacker said the map is non-injective only on $\varnothing$ and $\lbrace e \rbrace$; in fact it is constant, which strengthens the objection.) What remains true is that idempotence of $g \circ f$ alone does not license the step: for arbitrary maps with $g$ constant, $g \circ f$ is idempotent and $f \circ g \circ f$ is constant, so differs from any non-constant $f$. *Fixed:* the sentence now reads "idempotence of $g \circ f$ alone does not give it: from $g(f(g(f(x)))) = g(f(x))$, cancelling $g$ needs $g$ injective on the image of $f$, which is statement 4, itself proved from the identity being shown"; the appeal to line F's witness is gone. The account of line F itself is unchanged and correct.
10. **[[x.grp.order.closure-operator.05]]** (unclear: well-posedness). The statement asked "Which of these maps are closure operators?" for "a group $G$" with no quantifier, while the rule-marked answer depends on $G$ ((a) is one on the trivial group, (c) on abelian groups, (f) on $Q_8$). Checked and confirmed. *Fixed:* the statement now asks which maps are closure operators "for every group $G$ (and, in (e), every normal subgroup $N$ of $G$)"; the answer says that each of (a), (c), (f) is still a closure operator for some groups, and keeps the witnesses and the paragraph on which groups.
11. **[[grp.order.false-one-stage-is-enough]]** (nit). "Why it is tempting" said that $\langle 8 \rangle$ in $\mathbb{Z}/12$ "is reached after one stage (Exercise 3)", but that is a stage of the theorem, which includes the identity; the unit's map $A \mapsto A \cup A^{-1} \cup AA$ sends $\lbrace 8 \rbrace$ to $\lbrace 4, 8 \rbrace$ and only then to $\lbrace 0, 4, 8 \rbrace$. Checked and confirmed. *Fixed:* "one stage with the identity reaches $\langle 8 \rangle$ in $\mathbb{Z}/12$ (Exercise 3)". The script now asserts this for the unit. The unit also now cites [[grp.cosets.lagrange]] where it uses that a subgroup of $S_3$ has order dividing $6$ (see objection 13).
12. **Front matter**, the reason given for [[grp.order.generated-equivalence]] in `assumes` (nit). It still said "whose stages are the zigzags", the wording corrected elsewhere under objection 4. Checked and confirmed. *Fixed:* "the union of whose stages is the set of pairs joined by zigzags in that proposition".
13. **Front matter**, the reason for [[grp.cosets.lagrange]], and **[[x.grp.order.closure-operator.14]]** (nit). The witness in [[grp.order.false-one-stage-is-enough]] uses Lagrange's theorem (a subgroup of $S_3$ has order dividing $6$), but the reason named only Exercises 2(f) and 12, and spoke of a bound where divisibility is used. And Exercise 14 tags [[tech.chase-one-element]], which was in neither the front-matter `techniques` nor the Techniques section. Checked and confirmed: the technique is proposed in this cluster's `proposals.yaml`, and the solution of 14(b) does follow one element. *Fixed:* the reason now names the false statement and Exercises 2(f) and 12 and says that the order of a subgroup of a finite group divides the order of the group; [[tech.chase-one-element]] is added to `techniques` and has an entry in the Techniques section, with its use in 14(b) and two places where else.

**Units whose text changed after round 2.** [[x.grp.order.closure-operator.10]], [[x.grp.order.closure-operator.05]] and [[grp.order.false-one-stage-is-enough]]; also the front matter (`assumes` reasons for [[grp.order.generated-equivalence]] and [[grp.cosets.lagrange]], `techniques`, `checks`), the Techniques section and this record. The script gained one assertion for objection 11. The changes are wording only and have not been attacked again.

**Script.** `checks/closure_operator.py` asserts, by brute force, the concrete claims of the units marked `script`: the pair (the subgroups of $\mathbb{Z}$ containing $4$ and $6$, the numbers $4a + 6b$ in a range, the normal subgroups of $S_3$, the conjugates of $(1\,2)$ and their products, and that one round is not a subgroup); the witness of [[grp.order.convex-sets]]; the finite witnesses in [[grp.order.eg-topologies-and-sigma-algebras]]; the closure formula for cosets on every subset of $S_3$ and $D_4$; the normal closures in $S_4$; the cores and the interior axioms on $\operatorname{Sub}(S_3)$, $\operatorname{Sub}(D_4)$ and $\operatorname{Sub}(S_4)$; the two adjunctions and the identities for normal closure and core in the same groups; the closed sets for the actions of $S_3$ and $D_4$; the witnesses to the false statements on unions, intersections (including that no group of order $1$ or $2$ is a witness), one stage (and that one stage with the identity takes $\lbrace 8 \rbrace$ to $\langle 8 \rangle$ in $\mathbb{Z}/12$), the double centraliser (and that it holds in $S_3$) and composites (with the criterion for a composite of two closure operators on all $61 \times 61$ pairs on three points); the closed sets of the commuting relation in $S_3$, $D_4$ and $Q_8$ ([[grp.order.eg-commuting-relation]]); and the answers to Exercises 2, 3 (including, for (d), the first six stages in $\mathbb{Z}$), 4, 5 (every failing axiom and its witness, and for which of eight groups of order at most $8$ each of (a), (c), (f) is a closure operator), 7 (the counts $2$, $7$, $61$ by enumerating maps, and the split $12 + 33 + 15 + 1$), 11, 12, 16 (including that the pointwise intersection of any two of the $61$ closure operators on three points is one), 17 (the perfect subgroups of $S_4$, and that $A_5$ is perfect), 18, 19 and 20. As checks of the theorems on small cases, not of concrete claims, it also confirms [[grp.order.intersection-structure]] and the bijection of [[grp.order.closure-operator]] on sets of at most three points, statements 1 to 5 of [[grp.order.galois-closure]] for every relation between sets of at most two and at most three points, and [[grp.order.generated-from-below]] for subgroups and normal subgroups generated by at most two elements of $S_3$, $D_4$ and $Q_8$. The mark `script` covers the concrete claims of a unit (numbers, lists and verdicts about named finite objects); the general statements and proofs inside such units are unchecked. Claims about infinite objects ($\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{N}$, $\mathbb{R}$, $\mathbb{R}^2$) are argued in the text and checked by the script only where a finite computation applies.
