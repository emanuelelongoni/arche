---
id: lesson.grp.pgroups.unique-subgroup-of-order-p
title: p-groups with a unique subgroup of order p
cluster: grp.pgroups
state: draft
assumes:
  - id: grp.pgroups.cyclic-maximal-subgroup
    reason: The lemma on a cyclic subgroup of index p reads its conclusion off the list of non-abelian groups of order p^n with a cyclic subgroup of index p; Proof A of the main theorem and Exercise 15 apply that list to a subgroup or to the whole group.
  - id: grp.pgroups.cyclic-index-p-normal-form
    reason: The proof of the properties of the generalised quaternion groups uses the normal form x^a y^b, the uniqueness of a group with given data and the formula for the centre; Step 5 of Proof A and Exercise 15 use the data (r, s) of a pair and the formula for the square of x^c g.
  - id: grp.pgroups.dihedral-quaternion-semidihedral
    reason: The generalised quaternion, dihedral and semidihedral groups are the groups defined there by their data; the theorem on the generalised quaternion groups recognises subgroups and quotients by that data.
  - id: grp.pgroups.two-groups-of-maximal-class-data
    reason: The lemma on a cyclic subgroup of index p uses the numbers of involutions of the four families of 2-groups; Exercises 1 and 17 use the table of that theorem.
  - id: grp.pgroups.modular-group-properties
    reason: The lemma uses that the elements with g^p = e of the modular group form C_p x C_p; Exercise 15 uses that this subgroup is carried to itself by every automorphism.
  - id: grp.pgroups.units-mod-prime-power
    reason: Step 5 of Proof A and Exercise 15 use the list of the four solutions of r^2 = 1 modulo 2^m.
  - id: grp.pgroups.maximal-normal-abelian-self-centralising
    reason: Proof A of the main theorem and Exercise 15 start from a maximal normal abelian subgroup and use that it is its own centraliser.
  - id: grp.pgroups.centre-nontrivial
    reason: The proofs of the equivalences and of the theorem for odd p take a central subgroup of order p.
  - id: grp.pgroups.normal-subgroups-around-a-normal-subgroup
    reason: The proof of the theorem for odd p, and Exercise 15, find a normal subgroup of order p^2 of G inside a larger normal subgroup.
  - id: grp.pgroups.omega-of-order-p-cubed
    reason: The proof of the theorem for odd p uses that in a non-abelian group of order p^3, p odd, the elements with g^p = e form a subgroup of order at least p^2. This is the one place where p must be odd.
  - id: grp.pgroups.order-p-squared-classification
    reason: The proofs of the equivalences and of the theorem for odd p, and the central quotient of Q_8, use that a group of order p^2 is cyclic or C_p x C_p.
  - id: grp.pgroups.subgroups-of-order-p-squared-group
    reason: The lemma, Proof B of the main theorem and Exercise 5 use that C_p x C_p has p + 1 subgroups of order p.
  - id: grp.pgroups.counting-subgroups
    reason: The second solution of Exercise 5 uses that the number of subgroups of order p of a p-group is 1 modulo p; the examples compare their counts with it.
  - id: grp.pgroups.subgroups-subnormal
    reason: Exercise 14 uses that a subgroup of order p^j of a group of order p^n lies in a subgroup of order p^k for every k from j to n.
  - id: grp.pgroups.cyclic-iff-one-maximal
    reason: Exercise 3(b) uses that a p-group with at most one maximal subgroup is cyclic.
  - id: grp.pgroups.maximal-subgroups
    reason: Exercise 3(b) uses that the maximal subgroups of a p-group are its subgroups of index p.
  - id: grp.abelian.unique-subgroup-of-order-p-cyclic
    reason: The theorem on abelian groups is the same statement as that unit; it is restated and proved again here because every other proof of the lesson rests on it.
  - id: grp.actions.cauchy
    reason: Used throughout for the fact that a non-trivial p-group contains an element of order p, so that every non-trivial subgroup of G contains a subgroup of order p.
  - id: grp.homs.n-over-c
    reason: Step 3 of Proof A embeds G/A in the automorphism group of A.
  - id: grp.homs.aut-of-cyclic
    reason: Step 3 of Proof A identifies the automorphisms of a cyclic group of order p^m with the units modulo p^m.
  - id: grp.homs.first-isomorphism
    reason: Proofs A and B of the theorem on abelian groups compare the orders of a kernel and an image; Step 3 of Proof A identifies G/A with its image in the group of units.
  - id: grp.homs.correspondence
    reason: Proof A takes the preimage of a subgroup of order p of the image of G in the group of units; the proof for odd p takes the preimage of a normal subgroup of G/Z_0.
  - id: grp.homs.characteristic-in-normal
    reason: The proof for odd p and Exercises 6 and 15 use that a characteristic subgroup of a normal subgroup is normal.
  - id: grp.foundations.subgroups-of-cyclic
    reason: Used for the fact that a cyclic group has exactly one subgroup of each order dividing its order, namely in the converse of the main theorem and in the subgroups of Q_(2^n) that lie in the cyclic subgroup of index 2.
  - id: grp.foundations.order-of-power
    reason: Proof A of the theorem on abelian groups uses that an element b other than e of a p-group has order p times the order of b^p.
  - id: grp.cosets.lagrange
    reason: Used for the fact that the order of an element or subgroup of a group of order p^n is a power of p.
  - id: grp.cosets.product-formula
    reason: The proof of the equivalences computes the order of the product of two subgroups of order p.
  - id: grp.cosets.product-is-subgroup
    reason: The proof of the equivalences uses that the product of a central subgroup with any subgroup is a subgroup.
  - id: grp.cosets.index-two-normal
    reason: The list of normal subgroups of Q_(2^n) uses that a subgroup of index 2 is normal.
  - id: grp.zoo.q8
    reason: The pair and two false statements use Q_8 as the group of the eight quaternions 1, -1, i, -i, j, -j, k, -k.
  - id: grp.zoo.dicn
    reason: The false statement on groups that are not p-groups uses the dicyclic group of order 12.
  - id: grp.zoo.heisenberg-p
    reason: The example of order 27 and Exercise 1 use the Heisenberg group of order 27, of exponent 3.
  - id: grp.actions.orbit-stabiliser
    reason: The solution of Exercise 11 computes the size of an orbit with trivial stabiliser.
  - id: grp.sylow.existence
    reason: Exercises 4, 12 and 13 speak of a Sylow subgroup of a finite group.
  - id: grp.sylow.containment
    reason: The solution of Exercise 13 puts a subgroup of order 8 inside a Sylow 2-subgroup.
  - id: grp.linear.order-of-gl
    reason: The solution of Exercise 13 uses the order of SL_2(F_p).
  - id: grp.foundations.unique-involution-central
    reason: The solution of Exercise 4 uses that a conjugate of the only involution is that involution.
techniques: [tech.take-a-self-centralising-normal-subgroup, tech.act-on-normal-subgroup-by-automorphisms, tech.take-an-outside-element-and-find-its-relations, tech.change-the-presentation, tech.study-the-nth-power-map, tech.count-elements-by-order, tech.induct-through-the-centre, tech.pass-through-a-characteristic-subgroup, tech.lift-from-a-quotient, tech.multiply-by-a-normal-subgroup, tech.rewrite-to-a-normal-form, tech.realise-inside-a-concrete-group, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.average-over-the-group, tech.classify-matrices-by-canonical-form, tech.tabulate-and-guess, tech.rule-out-a-complement-by-element-orders, tech.ask-what-the-proof-used, tech.drop-a-hypothesis]
connections:
  - from: grp.pgroups.unique-subgroup-of-order-p
    rel: uses
    to: grp.pgroups.cyclic-maximal-subgroup
    reason: Proof A reduces to a group with a cyclic subgroup of index p and reads the answer off the classification of those groups.
  - from: grp.pgroups.unique-subgroup-of-order-p
    rel: generalises
    to: grp.abelian.unique-subgroup-of-order-p-cyclic
    reason: For an abelian p-group the theorem says that one subgroup of order p forces the group to be cyclic; without commutativity the generalised quaternion groups appear.
  - from: grp.pgroups.abelian-unique-subgroup-of-order-p
    rel: equivalent-to
    to: grp.abelian.unique-subgroup-of-order-p-cyclic
    reason: Both say that a non-trivial finite abelian p-group with exactly one subgroup of order p is cyclic.
  - from: grp.pgroups.abelian-unique-subgroup-of-order-p.proof-p-th-power-map-has-kernel-of-order-p
    rel: same-idea-as
    to: grp.abelian.unique-subgroup-of-order-p-cyclic.proof-through-p-th-powers
    reason: Both show that the p-th power map has a kernel of order p, apply induction to its image and take a p-th root of a generator of the image.
  - from: grp.pgroups.abelian-unique-subgroup-of-order-p.proof-count-the-solutions-of-x-to-the-p-to-the-k
    rel: same-idea-as
    to: grp.abelian.finite-subgroup-of-field-cyclic
    reason: Both bound the number of solutions of x^d = e by d and conclude that some element has order equal to the order of the group.
  - from: grp.pgroups.odd-non-cyclic-has-normal-rank-two
    rel: contrasts-with
    to: grp.pgroups.false-non-cyclic-has-normal-klein
    reason: The statement for odd p fails for p = 2, for Q_8 (no Klein subgroup) and for D_8 (Klein subgroups, none normal).
  - from: grp.pgroups.unique-subgroup-of-order-p.proof-maximal-normal-abelian-subgroup
    rel: uses
    to: grp.pgroups.maximal-normal-abelian-self-centralising
    reason: The proof embeds the quotient by a maximal normal abelian subgroup A in the automorphism group of A, which needs that A is its own centraliser.
  - from: grp.pgroups.false-unique-involution-cyclic
    rel: same-idea-as
    to: grp.classification.false-unique-involution-cyclic
    reason: Both refute "one involution forces cyclic" by Q_8.
  - from: grp.pgroups.false-unique-subgroups-of-prime-order-cyclic
    rel: illuminates
    to: grp.extensions.all-sylow-cyclic
    reason: The dicyclic group of order 12 has cyclic Sylow subgroups and is not cyclic; how groups with all Sylow subgroups cyclic are built is the subject of that theorem.
  - from: grp.pgroups.generalised-quaternion-properties
    rel: specialises
    to: grp.zoo.dicn
    reason: The generalised quaternion groups are the dicyclic groups of 2-power order; the theorem lists their subgroups and quotients.
checks:
  scripts: [checks/unique_subgroup_of_order_p.py]
  attack: {date: 2026-12-10, objections: 9, open: 0, note: "first mathematical attack with SageMath"}
---

# p-groups with a unique subgroup of order p

Throughout, $p$ is a prime and all groups are finite. Groups are written multiplicatively with identity $e$. A group of order $p$ is cyclic and each of its $p - 1$ elements other than $e$ generates it; so two different subgroups of order $p$ meet only in $e$, every element of order $p$ lies in exactly one subgroup of order $p$, and

$$\text{the number of subgroups of order } p \ = \ \frac{\text{the number of elements of order } p}{p - 1} .$$

For $p = 2$ this is the number of *involutions* (elements of order $2$). For a group $E$ we write $K(E) = \lbrace g \in E : g^p = e \rbrace$; it is a set, and it need not be a subgroup. A *Klein subgroup* is a subgroup isomorphic to $V_4 = C_2 \times C_2$.

Notation from the lesson before this one ([[lesson.grp.pgroups.cyclic-maximal-subgroup]]) is used throughout. If $G$ has order $p^n$, $x \in G$ has order $N = p^{n-1}$ and $y \in G$ lies outside $\langle x \rangle$, then $(x, y)$ is a *pair of $G$ with data $(r, s)$*, where $y x y^{-1} = x^r$ and $y^p = x^s$; every element of $G$ is $x^a y^b$ for exactly one $a$ modulo $N$ and one $b$ with $0 \le b < p$, and two groups with pairs with the same data are isomorphic ([[grp.pgroups.cyclic-index-p-normal-form]]). The *generalised quaternion group* $Q_{2^n}$, for $n \ge 3$, is the group of order $2^n$ with a pair $(x, y)$ with data $(-1,\ 2^{n-2})$:

$$Q_{2^n}: \qquad \lvert x \rvert = 2^{n-1}, \qquad y \notin \langle x \rangle, \qquad y x y^{-1} = x^{-1}, \qquad y^2 = x^{2^{n-2}} = z .$$

$Q_8$ is the quaternion group ([[grp.zoo.q8]]). $D_m$ is the dihedral group of order $2m$; the dihedral, semidihedral and modular $2$-groups $D_{2^{n-1}}$, $SD_{2^n}$, $M_{2^n}$ and the modular group $M_{p^n}$ are as in [[grp.pgroups.dihedral-quaternion-semidihedral]] and [[grp.pgroups.modular-group]]. $U(p^m)$ is the group of units modulo $p^m$.

## Two cases first

<!-- unit: kind=pair id=grp.pgroups.pair-order-8-one-or-several-subgroups-of-order-2 check=attacked,script -->
**Four groups of order $8$, sorted by their involutions.**

*Case 1: one involution.* In the cyclic group $C_8 = \langle c \rangle$ the element $c^k$ has order $2$ only for $k = 4$, so $c^4$ is the only involution. In the quaternion group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, where $i^2 = j^2 = k^2 = -1$, the six elements $\pm i, \pm j, \pm k$ have order $4$, and $-1$ is the only involution. So $C_8$ and $Q_8$ each have exactly one subgroup of order $2$. Their subgroups are few: $C_8$ has the four subgroups $\lbrace e \rbrace < \langle c^4 \rangle < \langle c^2 \rangle < C_8$, and $Q_8$ has six: $\lbrace 1 \rbrace$, $\lbrace \pm 1 \rbrace$, the three cyclic subgroups $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$ of order $4$, and $Q_8$.

*Case 2: several involutions.* In $C_4 \times C_2 = \langle a \rangle \times \langle b \rangle$, with $a$ of order $4$ and $b$ of order $2$, the element $a^i b^j$ has square $a^{2i}$, so the involutions are $a^2$, $b$ and $a^2 b$: three of them. In $D_4$, the group of symmetries of a square, with $r$ a rotation of order $4$ and $s$ a reflection, the involutions are $r^2$ and the four reflections $s, rs, r^2 s, r^3 s$: five of them. In both groups there are two involutions that commute and are different, for instance $a^2$ and $b$, or $r^2$ and $s$ (the rotation $r^2$ commutes with everything). Two different commuting involutions $u, v$ give a subgroup $\lbrace e, u, v, uv \rbrace$ in which every element other than $e$ has order $2$: a Klein subgroup.

**Prompt.** One of the two groups of Case 1 is abelian and the other is not, and the same holds in Case 2. So what do $C_8$ and $Q_8$ share that $C_4 \times C_2$ and $D_4$ lack? Look at the abelian subgroups of each of the four groups. Then guess: which groups of order $16$ have exactly one involution?

<details>
<summary>What the two cases share</summary>

In $C_8$ and in $Q_8$ every abelian subgroup is cyclic: the subgroups of $C_8$ are cyclic, and the abelian subgroups of $Q_8$ are its five proper subgroups, of orders $1$, $2$, $4$, $4$, $4$, each generated by one element. In $C_4 \times C_2$ and in $D_4$ there is an abelian subgroup that is not cyclic, a Klein subgroup. The two properties go together. A Klein subgroup contains three involutions, so a group with one involution has none. In the other direction, a non-trivial finite $2$-group has a central involution $u$; if $v$ is a second involution, then $u$ and $v$ commute and $\lbrace e, u, v, uv \rbrace$ is a Klein subgroup.

So for a non-trivial finite $2$-group "exactly one involution", "no Klein subgroup" and "every abelian subgroup is cyclic" say the same thing, and for an odd prime $p$ the same is true with $C_p \times C_p$ in place of $V_4$. The property passes to subgroups. It does not decide whether the group is abelian: $Q_8$ has it.

The fifth group of order $8$, $C_2 \times C_2 \times C_2$, has seven involutions. The five counts $1, 1, 3, 5, 7$ are odd, as the counting theorem of this cluster says ([[grp.pgroups.counting-subgroups]]); this lesson is about the groups for which the count is exactly $1$.

At order $16$ the groups with one involution are $C_{16}$ and $Q_{16}$, the group with $x$ of order $8$, $y x y^{-1} = x^{-1}$ and $y^2 = x^4$. The main theorem says that this is the whole story: a $2$-group with one involution is cyclic or generalised quaternion, and for odd $p$ a $p$-group with one subgroup of order $p$ is cyclic.

</details>

## Statements

<!-- unit: kind=theorem id=grp.pgroups.abelian-unique-subgroup-of-order-p check=attacked -->
**Theorem (abelian groups with one subgroup of order $p$).** Let $A$ be an abelian group of order $p^n$ with $n \ge 1$. If $A$ has exactly one subgroup of order $p$, then $A$ is cyclic.

The converse holds as well: a cyclic group of order $p^n$ with $n \ge 1$ has exactly one subgroup of order $p$ ([[grp.foundations.subgroups-of-cyclic]]). This is the statement of [[grp.abelian.unique-subgroup-of-order-p-cyclic]]; it is stated again here because every other proof of this lesson rests on it. Commutativity is needed ($Q_8$; see [[grp.pgroups.false-unique-involution-cyclic]]), and so is finiteness ([[grp.abelian.false-unique-subgroup-of-order-p-infinite]]).

<!-- unit: kind=theorem id=grp.pgroups.generalised-quaternion-properties check=attacked -->
**Theorem (the generalised quaternion groups).** Let $n \ge 3$, let $Q = Q_{2^n}$ with its pair $(x, y)$, and put $N = 2^{n-1}$, $X = \langle x \rangle$ and $z = x^{N/2} = x^{2^{n-2}}$.

1. *Elements.* The elements outside $X$ are the $x^c y$ with $0 \le c < N$. Each of them has square $z$ and order $4$, and conjugates every element of $X$ to its inverse. The element $z$ is the only involution of $Q$, and it lies in every subgroup of $Q$ other than $\lbrace e \rbrace$.
2. *Centre.* $Z(Q) = \lbrace e, z \rbrace$. The quotient $Q/Z(Q)$ is the dihedral group $D_{2^{n-2}}$ of order $2^{n-1}$ if $n \ge 4$, and is $V_4$ if $n = 3$.
3. *Subgroups.* Every subgroup of $Q$ is cyclic or generalised quaternion. More exactly, a subgroup $H$ that is not contained in $X$ has $H \cap X = \langle x^d \rangle$ with $d = 2^k$ and $0 \le k \le n - 2$, and for any $x^c y \in H$
   $$H = \langle x^d \rangle \cup \langle x^d \rangle\, x^c y, \qquad \lvert H \rvert = 2^{n-k} .$$
   If $k = n - 2$, then $H = \langle x^c y \rangle$ is cyclic of order $4$. If $k \le n - 3$, then $H \cong Q_{2^{n-k}}$.
4. *Counting.* For $2 \le m \le n - 1$, $Q$ has exactly $2^{n-m} + 1$ subgroups of order $2^m$: one inside $X$, and the $2^{n-m}$ subgroups $\langle x^d \rangle \cup \langle x^d \rangle x^c y$ with $d = 2^{n-m}$ and $0 \le c < d$. It has one subgroup of each of the orders $1$, $2$ and $2^n$. In all, $Q$ has $2^{n-1} + n - 1$ subgroups.
5. *Normal subgroups and quotients.* The normal subgroups of $Q$ are the $n$ subgroups of $X$, the two subgroups $\langle x^2, y \rangle$ and $\langle x^2, xy \rangle$ of index $2$, and $Q$. For $d = 2^k$ with $1 \le k \le n - 2$ the quotient $Q/\langle x^d \rangle$ has order $2d$; it is $V_4$ if $d = 2$ and the dihedral group $D_d$ if $d \ge 4$. Every other quotient of $Q$ by a normal subgroup other than $\lbrace e \rbrace$ has order $1$ or $2$. So no quotient of $Q$ by a non-trivial normal subgroup is cyclic of order greater than $2$, and none is generalised quaternion.

For $n = 3$ this describes $Q_8$: $x = i$, $y = j$, $z = -1$. The numbers of involutions, the centre and the squares of the outside elements are also in the table of [[grp.pgroups.two-groups-of-maximal-class-data]].

<!-- unit: kind=theorem id=grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup check=attacked -->
**Lemma (one subgroup of order $p$ and a cyclic subgroup of index $p$).** Let $G$ be a group of order $p^n$ that has a cyclic subgroup of index $p$ and exactly one subgroup of order $p$. Then $G$ is cyclic, or $p = 2$, $n \ge 3$ and $G \cong Q_{2^n}$.

<!-- unit: kind=theorem id=grp.pgroups.unique-subgroup-of-order-p check=attacked -->
**Theorem ($p$-groups with one subgroup of order $p$).** Let $G$ be a group of order $p^n$ with $n \ge 1$. Then $G$ has exactly one subgroup of order $p$ if and only if

- $G$ is cyclic, or
- $p = 2$, $n \ge 3$ and $G$ is the generalised quaternion group $Q_{2^n}$.

The two cases exclude each other, because $Q_{2^n}$ is not abelian. In particular, for odd $p$ a $p$-group with exactly one subgroup of order $p$ is cyclic, and a $2$-group with exactly one involution is cyclic or generalised quaternion.

Where the hypotheses are used. That $G$ is a $p$-group is used to find a normal abelian subgroup that is its own centraliser, and to bring in the units modulo a prime power; for a group whose order is divisible by two primes, one subgroup of each prime order does not make the group cyclic or quaternion ([[grp.pgroups.false-unique-subgroups-of-prime-order-cyclic]]). Finiteness is needed already for abelian groups. The exception at $p = 2$ is one group for each order from $8$ on, not $Q_8$ alone ([[grp.pgroups.false-unique-involution-q8-or-cyclic]]).

<!-- unit: kind=theorem id=grp.pgroups.every-abelian-subgroup-cyclic check=attacked -->
**Theorem (four ways to say it).** Let $G$ be a finite $p$-group with $G \ne \lbrace e \rbrace$. The following are equivalent.

- (a) $G$ has exactly one subgroup of order $p$.
- (b) Every abelian subgroup of $G$ is cyclic.
- (c) $G$ has no subgroup isomorphic to $C_p \times C_p$.
- (d) Every subgroup of $G$ of order $p^2$ is cyclic.

By the main theorem each of them holds exactly when $G$ is cyclic or generalised quaternion. The condition $G \ne \lbrace e \rbrace$ is needed only for (a): the trivial group satisfies (b), (c) and (d) and has no subgroup of order $p$.

<!-- unit: kind=theorem id=grp.pgroups.odd-non-cyclic-has-normal-rank-two check=attacked -->
**Theorem (odd $p$: a normal $C_p \times C_p$).** Let $p$ be an odd prime and let $G$ be a finite $p$-group that is not cyclic. Then $G$ has a normal subgroup isomorphic to $C_p \times C_p$.

This is stronger than the main theorem for odd $p$, which gives a subgroup $C_p \times C_p$ and says nothing about normality. That $p$ is odd is used at one point of the proof, and the statement is false for $p = 2$ ([[grp.pgroups.false-non-cyclic-has-normal-klein]]); Exercise 15 finds all the $2$-groups for which it fails.

## Proofs

<!-- unit: kind=proof id=grp.pgroups.abelian-unique-subgroup-of-order-p.proof-p-th-power-map-has-kernel-of-order-p of=grp.pgroups.abelian-unique-subgroup-of-order-p check=attacked -->
**Proof A of the theorem on abelian groups: the $p$-th power map has a kernel of order $p$.**

*Idea.* In an abelian group $a \mapsto a^p$ is a homomorphism. Its kernel is the one subgroup of order $p$, so its image has index $p$; the image is cyclic by induction, and a $p$-th root of a generator of the image generates everything.

Let $A$ be abelian of order $p^n$, $n \ge 1$, with exactly one subgroup $P$ of order $p$. We use strong induction on $n$.

Since $A$ is abelian, $(ab)^p = a^p b^p$, so $\varphi \colon A \to A$, $\varphi(a) = a^p$, is a homomorphism. Its kernel is $K(A) = \lbrace a : a^p = e \rbrace$. Every $a \ne e$ in $K(A)$ has order $p$, so $\langle a \rangle$ is a subgroup of order $p$ and therefore equals $P$; hence $K(A) \subseteq P$. Conversely every element of $P$ has order dividing $p$ ([[grp.cosets.lagrange]]), so $P \subseteq K(A)$. So the kernel of $\varphi$ is $P$, of order $p$, and the image $A^p = \varphi(A)$ has order $p^n / p = p^{n-1}$ ([[grp.homs.first-isomorphism]]).

If $n = 1$, then $A$ has prime order and is cyclic.

Let $n \ge 2$. Then $A^p$ is an abelian group of order $p^{n-1} \ge p$. It contains a subgroup of order $p$ ([[grp.actions.cauchy]]), and every subgroup of order $p$ of $A^p$ is a subgroup of order $p$ of $A$, hence is $P$. So $A^p$ has exactly one subgroup of order $p$, and by the induction hypothesis it is cyclic: $A^p = \langle c \rangle$ with $c$ of order $p^{n-1}$. By the definition of $A^p$ there is $b \in A$ with $b^p = c$. The order of $b$ is a power $p^j$ of $p$, and $j \ge 1$ because $c \ne e$. The order of $b^p$ is $p^j / \gcd(p^j, p) = p^{j-1}$ ([[grp.foundations.order-of-power]]). So $p^{j-1} = p^{n-1}$, the element $b$ has order $p^n = \lvert A \rvert$, and $A = \langle b \rangle$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.actions.cauchy]], [[grp.foundations.order-of-power]], [[grp.cosets.lagrange]].
*Packaging.* Strong induction on $n$. The same proof is [[grp.abelian.unique-subgroup-of-order-p-cyclic.proof-through-p-th-powers]] in the cluster on abelian groups; it is written out again here in the notation of this lesson.

<!-- unit: kind=proof id=grp.pgroups.abelian-unique-subgroup-of-order-p.proof-count-the-solutions-of-x-to-the-p-to-the-k of=grp.pgroups.abelian-unique-subgroup-of-order-p check=attacked -->
**Proof B of the theorem on abelian groups: count the solutions of $a^{p^k} = e$.**

*Idea.* If $a^p = e$ has only $p$ solutions, then $a^{p^k} = e$ has at most $p^k$ solutions for every $k$. So fewer than $p^n$ elements have order less than $p^n$, and some element has order $p^n$.

Let $A$ be abelian of order $p^n$, $n \ge 1$, with exactly one subgroup $P$ of order $p$. For $k \ge 0$ put

$$K_k = \lbrace a \in A : a^{p^k} = e \rbrace .$$

It is the kernel of the homomorphism $a \mapsto a^{p^k}$ of the abelian group $A$, so it is a subgroup, and $K_0 \subseteq K_1 \subseteq K_2 \subseteq \cdots$. Here $K_0 = \lbrace e \rbrace$, and $K_1 = P$ by the argument of the second paragraph of Proof A; so $\lvert K_1 \rvert = p$.

*Claim: $\lvert K_k \rvert \le p^k$ for every $k \ge 0$.* This holds for $k = 0$. Suppose it holds for $k$. The map $\psi \colon K_{k+1} \to K_1$, $\psi(a) = a^{p^k}$, takes its values in $K_1$, because $(a^{p^k})^p = a^{p^{k+1}} = e$, and it is a homomorphism because $A$ is abelian. Its kernel is the set of $a \in K_{k+1}$ with $a^{p^k} = e$, that is $K_k$. So $\lvert K_{k+1} \rvert = \lvert K_k \rvert \cdot \lvert \psi(K_{k+1}) \rvert \le p^k \cdot p$ ([[grp.homs.first-isomorphism]]).

Now $\lvert K_{n-1} \rvert \le p^{n-1} < p^n = \lvert A \rvert$, so there is $a \in A$ with $a^{p^{n-1}} \ne e$. The order of $a$ divides $p^n$ ([[grp.cosets.lagrange]]) and does not divide $p^{n-1}$, so it is $p^n$, and $A = \langle a \rangle$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]].
*Packaging.* Direct; the claim by induction on $k$.

**Comparing the two proofs for abelian groups.** Both study the $p$-th power map ([[tech.study-the-nth-power-map]]), and both use the hypothesis only once, to see that its kernel has order $p$. Proof A goes down into the image $A^p$ and comes back up with a $p$-th root; it shows that $A^p$ is cyclic of index $p$. Proof B never leaves $A$: it climbs the chain of kernels $K_1 \subseteq K_2 \subseteq \cdots$ and counts. What Proof B proves is a statement about counting, "if $a^{p^k} = e$ has at most $p^k$ solutions for each $k$, the group is cyclic", and in that form it applies to a finite group of non-zero elements of a field, where a polynomial of degree $d$ has at most $d$ roots ([[grp.abelian.finite-subgroup-of-field-cyclic]], Exercise 16). A third proof, with a different idea, is [[grp.abelian.unique-subgroup-of-order-p-cyclic.proof-element-of-order-p-outside]]: an element of largest order that did not generate $A$ would leave room for an element of order $p$ outside the subgroup it generates. All three need commutativity. In $Q_8$ the solutions of $a^2 = e$ are $\pm 1$, but squaring is not a homomorphism ($i^2 j^2 = 1$ and $(ij)^2 = -1$), the image of squaring is $\lbrace \pm 1 \rbrace$ and not a subgroup of index $2$, and $a^4 = e$ has $8$ solutions, not at most $4$.

<!-- unit: kind=proof id=grp.pgroups.generalised-quaternion-properties.proof-intersect-with-the-cyclic-subgroup of=grp.pgroups.generalised-quaternion-properties check=attacked -->
**Proof of the theorem on the generalised quaternion groups.**

*Idea.* Every outside element inverts $X$ and has square $z$. So a subgroup that is not inside $X$ is $H \cap X$ together with one coset of it, and an outside element of $H$ with a generator of $H \cap X$ is again a pair with quaternion data, unless $H \cap X$ is too small.

By the normal form ([[grp.pgroups.cyclic-index-p-normal-form]], part 2) the elements of $Q$ are the $x^a$ with $a$ modulo $N$, which form $X$, and the $x^c y$ with $c$ modulo $N$, which are the elements outside $X$. From $y x y^{-1} = x^{-1}$ we get $y x^a y^{-1} = x^{-a}$, and since $x^c$ commutes with $x^a$,

$$(x^c y)\, x^a\, (x^c y)^{-1} = x^{-a} \qquad \text{for all } a, c. \tag{1}$$

Also $x\,(x^c y)\,x^{-1} = x^{c+1}\,(y x^{-1} y^{-1})\, y = x^{c+2}\, y$, and so, for every integer $b$,

$$x^b\,(x^c y)\,x^{-b} = x^{c + 2b}\, y . \tag{2}$$

*Part 1.* By (1), $(x^c y)^2 = x^c\,(y x^c y^{-1})\,y^2 = x^c x^{-c} z = z$. As $z$ has order $2$, the element $x^c y$ has order $4$; in particular it is not an involution. The cyclic group $X$ of even order $N$ has exactly one involution, $z$ ([[grp.foundations.subgroups-of-cyclic]]). So $z$ is the only involution of $Q$. A subgroup $H \ne \lbrace e \rbrace$ is a non-trivial $2$-group, so it contains an involution ([[grp.actions.cauchy]]), which must be $z$.

*Part 2.* Here $r = -1 \not\equiv 1 \pmod N$, because $N \ge 4$. By part 6 of [[grp.pgroups.cyclic-index-p-normal-form]], $Z(Q) = \lbrace x^a : -2a \equiv 0 \pmod N \rbrace = \lbrace e, z \rbrace$. Write $\bar g$ for the image of $g$ in $\bar Q = Q / \lbrace e, z \rbrace$, a group of order $2^{n-1}$. The power $x^a$ lies in $\lbrace e, z \rbrace$ exactly when $N/2$ divides $a$, so $\bar x$ has order $N/2 = 2^{n-2}$. The element $\bar y$ is not a power of $\bar x$, since otherwise $y \in X \lbrace e, z \rbrace = X$. And $\bar y \bar x \bar y^{-1} = \bar x^{-1}$, $\bar y^2 = \bar z = \bar e$. If $n \ge 4$, then $(\bar x, \bar y)$ is a pair of the group $\bar Q$ of order $2^{n-1} \ge 8$ with data $(-1, 0)$, which is the data of the dihedral group of that order ([[grp.pgroups.dihedral-quaternion-semidihedral]]); so $\bar Q \cong D_{2^{n-2}}$. If $n = 3$, then $\bar Q$ has order $4$ and contains the two different involutions $\bar x$ and $\bar y$; a cyclic group of order $4$ has one involution, so $\bar Q$ is not cyclic and is $V_4$ ([[grp.pgroups.order-p-squared-classification]]).

*Part 3.* Let $H \le Q$. If $H \subseteq X$, then $H$ is cyclic. Suppose not, and choose $g = x^c y \in H$. The subgroup $H \cap X$ of the cyclic group $X$ is $\langle x^d \rangle$ for a divisor $d$ of $N$ ([[grp.foundations.subgroups-of-cyclic]]), so $d = 2^k$ with $0 \le k \le n - 1$. If $h = x^{c'} y$ is any element of $H$ outside $X$, then $h g^{-1} = x^{c' - c} \in H \cap X$. Hence

$$H = (H \cap X) \cup (H \cap X)\, g, \qquad \lvert H \rvert = 2\, \lvert H \cap X \rvert .$$

By part 1, $z = g^2 \in H \cap X$, so $H \cap X$ has even order $N/d$; hence $d \le N/2$, that is $k \le n - 2$, and $\lvert H \rvert = 2N/d = 2^{n-k}$.

If $k = n - 2$, then $\lvert H \rvert = 4$, and $g \in H$ has order $4$: $H = \langle g \rangle$ is cyclic.

If $k \le n - 3$, put $x_1 = x^d$ and $N_1 = N/d = 2^{n-1-k} \ge 4$. Then $x_1$ has order $N_1 = \lvert H \rvert / 2$; $g \in H$ is not in $\langle x_1 \rangle \subseteq X$; $g x_1 g^{-1} = x_1^{-1}$ by (1); and $g^2 = z = x^{N/2} = x_1^{N_1/2}$, because $d \cdot N_1/2 = N/2$. So $(x_1, g)$ is a pair of $H$ with data $(-1,\ N_1/2)$, where $H$ has order $2N_1 = 2^{n-k}$ and $n - k \ge 3$. This is the data of $Q_{2^{n-k}}$, and two groups with pairs with the same data are isomorphic ([[grp.pgroups.cyclic-index-p-normal-form]], part 3): $H \cong Q_{2^{n-k}}$.

*Part 4.* Fix $m$ with $2 \le m \le n - 1$. Inside the cyclic group $X$ of order $2^{n-1}$ there is exactly one subgroup of order $2^m$. By part 3, a subgroup of order $2^m$ not inside $X$ is $W \cup W x^c y$, where $W = \langle x^d \rangle$ has order $2^{m-1}$, so that $d = N / 2^{m-1} = 2^{n-m}$. Conversely, for this $d$ and any $c$ the set $S_c = W \cup W g$, with $g = x^c y$, is a subgroup: $z \in W$ because $W$ has even order; $g W g^{-1} = W$ by (1), so $W g = g W$; hence $(Wg)(Wg) = W W g^2 = W$ and $W (Wg) = (Wg) W = Wg$, and a non-empty finite subset closed under multiplication is a subgroup. It has order $2^m$ and is not inside $X$. Finally $S_c = S_{c'}$ exactly when $x^{c'} y \in W x^c y$, that is when $c' \equiv c \pmod d$. So there are $d = 2^{n-m}$ such subgroups, and $2^{n-m} + 1$ subgroups of order $2^m$ in all. The subgroups of order $1$ and $2^n$ are $\lbrace e \rbrace$ and $Q$, and the only subgroup of order $2$ is $\lbrace e, z \rbrace$ by part 1. The total is

$$3 + \sum_{m=2}^{n-1} \left( 2^{n-m} + 1 \right) = 3 + \left( 2^{n-1} - 2 \right) + (n - 2) = 2^{n-1} + n - 1 .$$

*Part 5.* A subgroup $\langle x^d \rangle$ of $X$ is normal in $Q$: conjugation by $x$ fixes its elements and conjugation by $y$ inverts them, and $x, y$ generate $Q$. There are $n$ of them, one for each divisor $d = 2^k$ of $N$, $0 \le k \le n - 1$. Now let $H$ be a normal subgroup not inside $X$, and let $g = x^c y \in H$. By (2), $x g x^{-1} = x^{c+2} y \in H$, so $x^2 = (x^{c+2} y)(x^c y)^{-1} \in H$. Hence $H$ contains $\langle x^2 \rangle \cup \langle x^2 \rangle g$, which by part 4 (with $m = n - 1$, $d = 2$) is a subgroup of order $2^{n-1}$, of index $2$. So $H$ is that subgroup or $H = Q$. The two subgroups of this kind are $\langle x^2 \rangle \cup \langle x^2 \rangle y = \langle x^2, y \rangle$ and $\langle x^2 \rangle \cup \langle x^2 \rangle xy = \langle x^2, xy \rangle$; both are normal, having index $2$ ([[grp.cosets.index-two-normal]]).

For the quotients, let $d = 2^k$ with $1 \le k \le n - 2$, and write $\bar g$ for the image of $g$ in $\bar Q = Q / \langle x^d \rangle$, of order $2^n / (N/d) = 2d$. As in part 2: $\bar x$ has order $d$; $\bar y \notin \langle \bar x \rangle$; $\bar y \bar x \bar y^{-1} = \bar x^{-1}$; and $\bar y^2 = \bar z = \bar e$, because $z \in \langle x^d \rangle$ ($d$ divides $N/2$). If $d = 2$, $\bar Q$ has order $4$ and two different involutions $\bar x, \bar y$, so it is $V_4$. If $d \ge 4$, $(\bar x, \bar y)$ is a pair with data $(-1, 0)$ of a group of order $2d \ge 8$, which is therefore $D_d$. The remaining normal subgroups other than $\lbrace e \rbrace$ are $X$, the two other subgroups of index $2$, and $Q$, with quotients of order $2$, $2$, $2$ and $1$. None of the quotients found is cyclic of order greater than $2$, and none is generalised quaternion: $V_4$ and $D_d$ have more than one involution. $\blacksquare$

*Uses.* [[grp.pgroups.cyclic-index-p-normal-form]] (parts 2, 3 and 6), [[grp.pgroups.dihedral-quaternion-semidihedral]], [[grp.foundations.subgroups-of-cyclic]], [[grp.actions.cauchy]], [[grp.pgroups.order-p-squared-classification]], [[grp.cosets.index-two-normal]].
*Packaging.* Direct, by the normal form ([[tech.rewrite-to-a-normal-form]]). Only one idea is offered for this theorem: the facts are read off from the two relations, and a second proof would be the same computation in a model, for instance in the quaternions ([[grp.pgroups.eg-finite-2-subgroups-of-the-quaternions]]).

<!-- unit: kind=proof id=grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup.proof-count-subgroups-of-order-p-on-the-list of=grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup check=attacked -->
**Proof of the lemma: go through the list.**

*Idea.* The groups with a cyclic subgroup of index $p$ are known, and for each the number of subgroups of order $p$ is known.

If $G$ is abelian, it is cyclic by [[grp.pgroups.abelian-unique-subgroup-of-order-p]] ($n \ge 1$, since $G$ has a subgroup of order $p$).

Let $G$ be non-abelian. By [[grp.pgroups.cyclic-maximal-subgroup]], $n \ge 3$ and $G$ is isomorphic to one of: $M_{p^n}$, if $p$ is odd; $D_4$ or $Q_8$, if $p = 2$ and $n = 3$; $D_{2^{n-1}}$, $Q_{2^n}$, $SD_{2^n}$ or $M_{2^n}$, if $p = 2$ and $n \ge 4$.

- In $M_{p^n}$, for any $p$, the elements with $g^p = e$ form a subgroup isomorphic to $C_p \times C_p$ ([[grp.pgroups.modular-group-properties]], part 3), which has $p + 1$ subgroups of order $p$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]).
- The dihedral group of order $2^n$, $n \ge 3$, has $2^{n-1} + 1 \ge 5$ involutions, and the semidihedral group of order $2^n$, $n \ge 4$, has $2^{n-2} + 1 \ge 5$ ([[grp.pgroups.two-groups-of-maximal-class-data]]).

Each of these has more than one subgroup of order $p$. The only groups left are $Q_8$ and $Q_{2^n}$ with $n \ge 4$, and these occur only for $p = 2$. $\blacksquare$

*Uses.* [[grp.pgroups.abelian-unique-subgroup-of-order-p]], [[grp.pgroups.cyclic-maximal-subgroup]], [[grp.pgroups.modular-group-properties]], [[grp.pgroups.two-groups-of-maximal-class-data]], [[grp.pgroups.subgroups-of-order-p-squared-group]].
*Packaging.* Direct: inspection of a list.

<!-- unit: kind=proof id=grp.pgroups.every-abelian-subgroup-cyclic.proof-pair-with-a-central-subgroup of=grp.pgroups.every-abelian-subgroup-cyclic check=attacked -->
**Proof of the four equivalences: pair a second subgroup with a central one.**

*Idea.* Three of the implications are immediate from the abelian case and the list of groups of order $p^2$. For the fourth, a subgroup of order $p$ in the centre and any other subgroup of order $p$ multiply to a copy of $C_p \times C_p$.

*(a) implies (b).* Let $H$ be an abelian subgroup of $G$. If $H = \lbrace e \rbrace$ it is cyclic. Otherwise $H$ contains a subgroup of order $p$ ([[grp.actions.cauchy]]), and only one, because a subgroup of $H$ is a subgroup of $G$. So $H$ is cyclic by [[grp.pgroups.abelian-unique-subgroup-of-order-p]].

*(b) implies (c).* $C_p \times C_p$ is abelian and not cyclic: each of its elements has order $1$ or $p$.

*(c) and (d) are equivalent.* A group of order $p^2$ is isomorphic to $C_{p^2}$ or to $C_p \times C_p$, and not to both ([[grp.pgroups.order-p-squared-classification]]). So "no subgroup is $C_p \times C_p$" and "every subgroup of order $p^2$ is cyclic" say the same.

*(c) implies (a).* Since $G \ne \lbrace e \rbrace$, the centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]), and it contains a subgroup $P_0$ of order $p$ ([[grp.actions.cauchy]]). So $G$ has at least one subgroup of order $p$. Suppose $P$ is a subgroup of order $p$ with $P \ne P_0$. Then $P \cap P_0 = \lbrace e \rbrace$, as two different subgroups of order $p$ meet only in $e$. Since the elements of $P_0$ commute with everything, $P_0 P = P P_0$, so $P_0 P$ is a subgroup ([[grp.cosets.product-is-subgroup]]), of order $p \cdot p / 1 = p^2$ ([[grp.cosets.product-formula]]). Take two of its elements $ab$ and $a'b'$ with $a, a' \in P_0$ and $b, b' \in P$. As $a, a'$ are central and $b, b'$ lie in the cyclic group $P$, $(ab)(a'b') = a a' b b' = (a'b')(ab)$, and $(ab)^p = a^p b^p = e$. So $P_0 P$ is abelian of order $p^2$ with no element of order $p^2$: it is not cyclic, hence isomorphic to $C_p \times C_p$. This contradicts (c). So $P_0$ is the only subgroup of order $p$. $\blacksquare$

*Uses.* [[grp.pgroups.abelian-unique-subgroup-of-order-p]], [[grp.pgroups.centre-nontrivial]], [[grp.actions.cauchy]], [[grp.pgroups.order-p-squared-classification]], [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]].
*Packaging.* Direct for three implications; contradiction for (c) implies (a). The move in the last step is [[tech.multiply-by-a-normal-subgroup]]. No second proof is offered: each implication is a few lines from the definitions.

<!-- unit: kind=proof id=grp.pgroups.unique-subgroup-of-order-p.proof-maximal-normal-abelian-subgroup of=grp.pgroups.unique-subgroup-of-order-p check=attacked -->
**Proof A of the main theorem: through a maximal normal abelian subgroup.**

*Idea.* A maximal normal abelian subgroup $A$ is cyclic and is its own centraliser, so $G/A$ acts faithfully on $A$ and sits inside the group of units modulo $\lvert A \rvert$. A subgroup $B$ with $[B : A] = p$ has a cyclic subgroup of index $p$, so the lemma applies to it: $p = 2$ and $B$ is quaternion. If $G/A$ had order $4$ or more, some element would act on $A$ by $x \mapsto x^{1 + \lvert A \rvert / 2}$, and next to such an element there is always a second involution.

*The groups named have one subgroup of order $p$.* A cyclic group of order $p^n$ with $n \ge 1$ has exactly one subgroup of order $p$ ([[grp.foundations.subgroups-of-cyclic]]). The group $Q_{2^n}$ has exactly one involution ([[grp.pgroups.generalised-quaternion-properties]], part 1), hence exactly one subgroup of order $2$.

*Conversely*, let $G$ have order $p^n$, $n \ge 1$, and exactly one subgroup $P$ of order $p$.

*Step 1: the hypothesis passes to subgroups.* If $H \le G$ and $H \ne \lbrace e \rbrace$, then $H$ contains a subgroup of order $p$ ([[grp.actions.cauchy]]), and every subgroup of order $p$ of $H$ is one of $G$, so it is $P$. So $H$ has exactly one subgroup of order $p$.

*Step 2: a cyclic subgroup that is its own centraliser.* Let $A$ be a maximal normal abelian subgroup of $G$. Then $C_G(A) = A$ ([[grp.pgroups.maximal-normal-abelian-self-centralising]]). So $A \ne \lbrace e \rbrace$, since the centraliser of $\lbrace e \rbrace$ is $G \ne \lbrace e \rbrace$. By Step 1 and [[grp.pgroups.abelian-unique-subgroup-of-order-p]], $A$ is cyclic: $A = \langle x \rangle$ with $x$ of order $p^m$, $m \ge 1$. If $G = A$, then $G$ is cyclic and we are done. Suppose from now on that $G \ne A$.

*Step 3: $G/A$ inside the units.* For $g \in G$ the element $g x g^{-1}$ lies in the normal subgroup $A$ and generates it, so $g x g^{-1} = x^{\rho(g)}$ for a residue $\rho(g)$ modulo $p^m$ that is prime to $p$ ([[grp.homs.aut-of-cyclic]]). From $(gh) x (gh)^{-1} = g x^{\rho(h)} g^{-1} = x^{\rho(g)\rho(h)}$, the map $\rho \colon G \to U(p^m)$ is a homomorphism. Its kernel is the set of $g$ that commute with $x$, that is $C_G(A) = A$. (This is [[grp.homs.n-over-c]] for the normal subgroup $A$.) So the image $R = \rho(G)$ is a subgroup of $U(p^m)$ isomorphic to $G/A$ ([[grp.homs.first-isomorphism]]); it is a $p$-group, and $R \ne \lbrace 1 \rbrace$ because $G \ne A$.

*Step 4: one step above $A$.* The non-trivial $p$-group $R$ contains a subgroup $R_1$ of order $p$ ([[grp.actions.cauchy]]). Let $B = \rho^{-1}(R_1)$. It is a subgroup of $G$ containing $A$ with $[B : A] = p$ ([[grp.homs.correspondence]]). It is not abelian: an element $g \in B$ with $\rho(g) \ne 1$ does not commute with $x$. It has the cyclic subgroup $A$ of index $p$, and by Step 1 it has exactly one subgroup of order $p$. By the lemma ([[grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup]]) $B$ is cyclic, or $p = 2$ and $B$ is generalised quaternion. It is not cyclic. So

$$p = 2 \qquad \text{and} \qquad B \cong Q_{2^{m+1}}, \quad m + 1 \ge 3 .$$

For odd $p$ this is a contradiction, so $G = A$ is cyclic, and the theorem is proved for odd $p$. From now on $p = 2$.

*Step 5: $R$ has order $2$.* Suppose $\lvert R \rvert \ge 4$. The groups $U(2)$ and $U(4)$ have order $1$ and $2$, so $m \ge 3$. By part 3 of [[grp.pgroups.units-mod-prime-power]] the solutions of $r^2 \equiv 1 \pmod{2^m}$ are the four residues $1$, $-1$, $1 + 2^{m-1}$, $-1 + 2^{m-1}$. We show that $1 + 2^{m-1} \in R$.

- If $R$ contains an element $u$ of order $4$, then $u^2$ has order $2$, so it is one of $-1$, $1 + 2^{m-1}$, $-1 + 2^{m-1}$. But $u$ is odd, so $u^2 \equiv 1 \pmod 8$, while $-1 \equiv 7$ and $-1 + 2^{m-1} \equiv 3$ or $7 \pmod 8$. Hence $u^2 = 1 + 2^{m-1}$, and it lies in $R$.
- If $R$ contains no element of order $4$, then every element of $R$ has order $1$ or $2$ (an element of order $2^j$ with $j \ge 2$ has a power of order $4$). So $R$ is contained in the set of the four solutions of $r^2 \equiv 1$; as $\lvert R \rvert \ge 4$, $R$ is that set, and it contains $1 + 2^{m-1}$.

So there is $g \in G$ with $g x g^{-1} = x^r$, where $r = 1 + 2^{m-1}$. Since $r^2 = 1 + 2^m + 2^{2m-2} \equiv 1 \pmod{2^m}$ and $r \not\equiv 1$, the residue $r$ has order $2$, and $B_1 = \rho^{-1}(\lbrace 1, r \rbrace) = A \cup Ag$ is a subgroup of order $2^{m+1}$ in which $(x, g)$ is a pair, with data $(r, s)$, where $g^2 = x^s$. By part 1 of [[grp.pgroups.cyclic-index-p-normal-form]], $s(r - 1) \equiv 0 \pmod{2^m}$, that is $s \cdot 2^{m-1} \equiv 0 \pmod{2^m}$: so $s$ is even, $s = 2t$. By part 5 of the same theorem, for every integer $c$,

$$(x^c g)^2 = x^{c(1 + r) + s} = x^{2\left( c\,(1 + 2^{m-2}) + t \right)} .$$

Because $m \ge 3$, the number $1 + 2^{m-2}$ is odd, so it is invertible modulo $2^{m-1}$, and there is $c$ with $c\,(1 + 2^{m-2}) \equiv -t \pmod{2^{m-1}}$. For this $c$ the exponent is divisible by $2^m$ and $(x^c g)^2 = e$. The element $x^c g$ is not in $A$, because $g$ is not; so it is an involution outside $A$. The cyclic group $A$ of even order contains an involution as well. So $G$ has two involutions, against the hypothesis. Therefore $\lvert R \rvert < 4$, and $\lvert R \rvert = 2$ because $R \ne \lbrace 1 \rbrace$.

*Step 6: conclusion.* So $[G : A] = \lvert R \rvert = 2$, and the subgroup $B$ of Step 4, which contains $A$ with index $2$, is $G$. Hence $G \cong Q_{2^{m+1}}$, with $n = m + 1 \ge 3$. $\blacksquare$

*Uses.* [[grp.pgroups.maximal-normal-abelian-self-centralising]], [[grp.pgroups.abelian-unique-subgroup-of-order-p]], [[grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup]] (and through it [[grp.pgroups.cyclic-maximal-subgroup]]), [[grp.pgroups.units-mod-prime-power]], [[grp.pgroups.cyclic-index-p-normal-form]] (parts 1 and 5), [[grp.pgroups.generalised-quaternion-properties]], [[grp.homs.aut-of-cyclic]], [[grp.homs.n-over-c]], [[grp.homs.first-isomorphism]], [[grp.homs.correspondence]], [[grp.actions.cauchy]], [[grp.foundations.subgroups-of-cyclic]].
*Packaging.* Direct, with a contradiction inside Step 4 (for odd $p$) and inside Step 5. The frame is [[tech.take-a-self-centralising-normal-subgroup]] followed by [[tech.act-on-normal-subgroup-by-automorphisms]]; the correction of $g$ to $x^c g$ in Step 5, after the action and the square of the outside element $g$ have been found ([[tech.take-an-outside-element-and-find-its-relations]]), is [[tech.change-the-presentation]], and it uses the same modular action as case (ii) of [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]].

<!-- unit: kind=proof id=grp.pgroups.odd-non-cyclic-has-normal-rank-two.proof-elements-of-order-p-in-a-normal-subgroup-of-order-p-cubed of=grp.pgroups.odd-non-cyclic-has-normal-rank-two check=attacked -->
**Proof of the theorem for odd $p$: the elements with $g^p = e$ in a normal subgroup of order $p^3$.**

*Idea.* Divide by a central subgroup of order $p$ and use induction: a normal $C_p \times C_p$ of the quotient pulls back to a normal subgroup $E$ of order $p^3$. In a group of order $p^3$, for odd $p$, the elements with $g^p = e$ form a subgroup of order at least $p^2$, and no choice was made in defining it, so it is normal in $G$. A normal subgroup of $G$ of order $p^2$ inside it is the subgroup wanted.

Let $p$ be odd and let $G$ be a non-cyclic group of order $p^n$. Groups of order $1$ and $p$ are cyclic, so $n \ge 2$. We use strong induction on $n$: assume the theorem for non-cyclic groups of order $p^k$ with $k < n$.

The centre of $G$ is not trivial ([[grp.pgroups.centre-nontrivial]]); let $w \in Z(G)$ have order $p$ ([[grp.actions.cauchy]]) and put $Z_0 = \langle w \rangle$, a normal subgroup of order $p$.

*Case 1: $G/Z_0$ is cyclic.* Let $g Z_0$ generate it. Then every element of $G$ is $g^i w^j$, and $g$ and $w$ commute, so $G$ is abelian. As $G$ is abelian and not cyclic, it has two different subgroups $P_1, P_2$ of order $p$ ([[grp.pgroups.abelian-unique-subgroup-of-order-p]], and $G$ has at least one by Cauchy's theorem). They meet only in $e$, and $N = P_1 P_2$ is a subgroup of the abelian group $G$, of order $p^2$ ([[grp.cosets.product-formula]]). Every element of $N$ has $p$-th power $e$, so $N$ is not cyclic, and $N \cong C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). It is normal because $G$ is abelian.

*Case 2: $G/Z_0$ is not cyclic.* It has order $p^{n-1}$, so by the induction hypothesis it has a normal subgroup $\bar E \cong C_p \times C_p$. Let $E$ be the preimage of $\bar E$ in $G$: a normal subgroup of $G$ containing $Z_0$, of order $p^3$, with $E/Z_0 \cong C_p \times C_p$ ([[grp.homs.correspondence]]). Consider

$$K = K(E) = \lbrace g \in E : g^p = e \rbrace .$$

*$K$ is a subgroup of $E$ of order $p^2$ or $p^3$.* If $E$ is abelian, $K$ is the kernel of the homomorphism $g \mapsto g^p$, so it is a subgroup. The group $E$ is not cyclic, because its quotient $E/Z_0$ is not; so $E$ has at least two subgroups of order $p$ ([[grp.pgroups.abelian-unique-subgroup-of-order-p]]), both inside $K$, and $\lvert K \rvert \ge 2p - 1 > p$. As $\lvert K \rvert$ is a power of $p$, it is $p^2$ or $p^3$. If $E$ is not abelian, it is a non-abelian group of order $p^3$ with $p$ odd, and $K$ is a subgroup of order $p^2$ or $p^3$ by [[grp.pgroups.omega-of-order-p-cubed]]. **This is the one place where $p$ must be odd.**

*$K$ is normal in $G$.* An automorphism $f$ of $E$ sends an element with $g^p = e$ to an element with $f(g)^p = f(g^p) = e$, so $f(K) \subseteq K$: $K$ is characteristic in $E$. As $E$ is normal in $G$, $K$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]).

*A normal subgroup of order $p^2$ inside $K$.* By part 1 of [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]], applied to the normal subgroup $K$ of order $p^2$ or $p^3$, there is a normal subgroup $N$ of $G$ of order $p^2$ with $N \subseteq K$. Every element of $N$ has $p$-th power $e$, so $N$ has no element of order $p^2$ and is not cyclic. Hence $N \cong C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]). $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.actions.cauchy]], [[grp.pgroups.abelian-unique-subgroup-of-order-p]], [[grp.pgroups.omega-of-order-p-cubed]], [[grp.pgroups.normal-subgroups-around-a-normal-subgroup]], [[grp.pgroups.order-p-squared-classification]], [[grp.homs.correspondence]], [[grp.homs.characteristic-in-normal]], [[grp.cosets.product-formula]].
*Packaging.* Strong induction on the order, through a central quotient ([[tech.induct-through-the-centre]], [[tech.lift-from-a-quotient]]); the step from $E$ to $K$ is [[tech.pass-through-a-characteristic-subgroup]].

<!-- unit: kind=proof id=grp.pgroups.unique-subgroup-of-order-p.proof-normal-rank-two-for-odd-p of=grp.pgroups.unique-subgroup-of-order-p check=attacked -->
**Proof B of the main theorem, for odd $p$ only: a normal $C_p \times C_p$.**

*Idea.* For odd $p$ a non-cyclic $p$-group contains $C_p \times C_p$, which alone has $p + 1$ subgroups of order $p$.

Let $p$ be odd and let $G$ be a group of order $p^n$, $n \ge 1$, with exactly one subgroup of order $p$. If $G$ were not cyclic, it would have a normal subgroup $N \cong C_p \times C_p$ by [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]], and $N$ has $p + 1 \ge 2$ subgroups of order $p$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]), all of them subgroups of $G$. So $G$ is cyclic. The converse is as in Proof A. $\blacksquare$

*Uses.* [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]], [[grp.pgroups.subgroups-of-order-p-squared-group]].
*Packaging.* Contradiction.

**Comparing the proofs of the main theorem.** Proof A works for every prime and finds the exceptional groups. It rests on the classification of the lesson before this one and on the units modulo $2^m$: the action of $G$ on a cyclic subgroup $A$ is so restricted that $G$ can be at most twice as large as $A$. Proof B is for odd $p$ only. It uses neither that classification nor the units; its inputs are the centre, the groups of order $p^3$ and the correspondence theorem. It shows something Proof A does not: for odd $p$ a non-cyclic group has a *normal* subgroup $C_p \times C_p$. It also shows where the prime $2$ is special: the one step that needs $p$ odd is that the elements with $g^p = e$ of a group of order $p^3$ form a subgroup of order at least $p^2$, and this fails for $D_4$ (six such elements, not a subgroup) and for $Q_8$ (two such elements). Correspondingly the conclusion of Proof B fails for $p = 2$ in two ways: $Q_8$ has no Klein subgroup at all, and $D_8$ has Klein subgroups but no normal one ([[grp.pgroups.false-non-cyclic-has-normal-klein]]).

For $p = 2$ this lesson has one proof of the main theorem only. A proof by induction through a maximal subgroup $M$ (which is cyclic or generalised quaternion by induction) can be written, but when $M$ is quaternion it has to find a cyclic normal subgroup of index $4$ and study the action on it, and it ends with the computation of Step 5; it is Proof A in other packaging, not a second idea. The method of Proof A is the one that goes further: with "every normal abelian subgroup is cyclic" in place of "one involution" it classifies the $2$-groups with no normal Klein subgroup (Exercise 15).

## Examples and false neighbours

<!-- unit: kind=example id=grp.pgroups.eg-subgroups-of-q8-and-q16 check=attacked,script -->
**Example (all subgroups of $Q_8$ and $Q_{16}$).** In $Q_8$, with $x$ of order $4$ and $z = x^2$, the subgroups are

$$\lbrace e \rbrace, \qquad \lbrace e, z \rbrace, \qquad \langle x \rangle,\ \langle y \rangle,\ \langle xy \rangle, \qquad Q_8 :$$

six subgroups, and the five proper ones are cyclic. Here $\langle y \rangle = \lbrace e, y, z, zy \rbrace$ contains both $y$ and $x^2 y$, and $\langle xy \rangle$ contains $xy$ and $x^3 y$.

In $Q_{16}$, with $x$ of order $8$ and $z = x^4$, the theorem on the generalised quaternion groups (with $n = 4$) gives eleven subgroups.

| order | subgroups | number |
|---|---|---|
| $1$ | $\lbrace e \rbrace$ | $1$ |
| $2$ | $\lbrace e, z \rbrace$ | $1$ |
| $4$ | $\langle x^2 \rangle$; $\langle y \rangle$, $\langle xy \rangle$, $\langle x^2 y \rangle$, $\langle x^3 y \rangle$ | $5$ |
| $8$ | $\langle x \rangle \cong C_8$; $\langle x^2, y \rangle \cong Q_8$, $\langle x^2, xy \rangle \cong Q_8$ | $3$ |
| $16$ | $Q_{16}$ | $1$ |

Each subgroup of order $4$ is cyclic; for instance $\langle y \rangle = \lbrace e, y, x^4, x^4 y \rbrace$. The numbers $5 = 2^{4-2} + 1$ and $3 = 2^{4-3} + 1$ are those of part 4 of the theorem, and $11 = 2^3 + 4 - 1$. The elements have orders $1, 2, 4, 8$ in numbers $1, 1, 10, 4$: two elements of order $4$ in $\langle x \rangle$ and the eight outside elements. Seven of the eleven subgroups are normal; the four that are not are the $\langle x^c y \rangle$, since conjugation by $x$ carries $\langle x^c y \rangle$ to $\langle x^{c+2} y \rangle$. Every count in the table is odd.

<!-- unit: kind=example id=grp.pgroups.eg-finite-2-subgroups-of-the-quaternions check=attacked -->
**Example (the finite $2$-subgroups of the non-zero quaternions).** Let $\mathbb{H}$ be the real quaternions $a + bi + cj + dk$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$. Every non-zero quaternion has an inverse, so the non-zero quaternions form a group $\mathbb{H}^\times$ under multiplication, and a product of two non-zero quaternions is not zero.

*One involution.* If $q^2 = 1$, then $(q - 1)(q + 1) = q^2 - 1 = 0$, so $q = 1$ or $q = -1$. So $-1$ is the only involution of $\mathbb{H}^\times$, and a finite subgroup of $\mathbb{H}^\times$ of even order contains it ([[grp.actions.cauchy]]). By the main theorem, a finite subgroup of $\mathbb{H}^\times$ whose order is a power of $2$ is cyclic or generalised quaternion.

*Both kinds occur.* Let $n \ge 3$ and $\zeta = \cos(2\pi/2^{n-1}) + i \sin(2\pi/2^{n-1})$, a complex number of order $2^{n-1}$ with $\zeta^{2^{n-2}} = -1$. Then $\langle \zeta \rangle$ is cyclic of order $2^{n-1}$. Since $j i j^{-1} = -i$, conjugation by $j$ sends $a + bi$ to $a - bi$, so $j \zeta j^{-1} = \zeta^{-1}$; and $j^2 = -1 = \zeta^{2^{n-2}}$. The $2^n$ quaternions $\zeta^a$ and $\zeta^a j$, $0 \le a < 2^{n-1}$, are different from one another (the first kind have the form $a' + b'i$, the second kind $c'j + d'k$), and the two relations show that a product of two of them is one of them. So they form a group of order $2^n$ in which $(\zeta, j)$ is a pair with data $(-1,\ 2^{n-2})$: it is $Q_{2^n}$. For $n = 3$, $\zeta = i$ and the group is $\lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$. This is the matrix model of [[grp.pgroups.dihedral-quaternion-semidihedral]] in other clothes.

In a field the same argument gives more, and every finite subgroup of the non-zero elements is cyclic; Exercise 16 says what changes ([[grp.abelian.false-finite-subgroup-of-division-ring-cyclic]]).

<!-- unit: kind=example id=grp.pgroups.eg-sd16-and-m16-are-not-on-the-list check=attacked,script -->
**Non-example ($SD_{16}$ and $M_{16}$).** Both have order $16$ and an element $x$ of order $8$, with $z = x^4$, and neither is cyclic or quaternion.

In $SD_{16}$, where $y x y^{-1} = x^3$ and $y^2 = e$, the involutions are $z$ and the four elements $x^c y$ with $c$ even: five. So it contains Klein subgroups, for instance $\langle z, y \rangle = \lbrace e, z, y, zy \rbrace$. This one is not normal: $x y x^{-1} = x^{1 - 3} y = x^6 y$, which is not in it. Yet $SD_{16}$ contains the subgroup $\langle x^2, xy \rangle \cong Q_8$, which has one involution: the property "one subgroup of order $p$" passes down to subgroups and not up to larger groups.

In $M_{16}$, where $y x y^{-1} = x^5$ and $y^2 = e$, the involutions are $z$, $y$ and $zy$: three. With $e$ they form the Klein subgroup $\langle z, y \rangle$, which is normal, being the set of all solutions of $g^2 = e$.

<!-- unit: kind=example id=grp.pgroups.eg-order-27-subgroups-of-order-3 check=attacked,script -->
**Example (order $27$).** There are five groups of order $27$ ([[grp.pgroups.order-p-cubed]]). Their numbers of elements of order $3$ and of subgroups of order $3$ are:

| group | elements of order $3$ | subgroups of order $3$ |
|---|---|---|
| $C_{27}$ | $2$ | $1$ |
| $C_9 \times C_3$ | $8$ | $4$ |
| $M_{27} = C_9 \rtimes C_3$ | $8$ | $4$ |
| $C_3 \times C_3 \times C_3$ | $26$ | $13$ |
| the Heisenberg group $H_3$ | $26$ | $13$ |

Only the cyclic group has one, as the main theorem says, and the others have at least $p + 1 = 4$. Each count is congruent to $1$ modulo $3$. In $M_{27}$ the nine elements with $g^3 = e$ form a normal subgroup $C_3 \times C_3$ ([[grp.pgroups.modular-group-properties]]); in $H_3$, of exponent $3$ ([[grp.zoo.heisenberg-p]]), each of the four subgroups of order $9$ is normal and isomorphic to $C_3 \times C_3$. These are the normal subgroups promised by [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]].

<!-- unit: kind=false-statement id=grp.pgroups.false-unique-involution-cyclic check=attacked,script -->
**False statement.** "A $2$-group with exactly one involution is cyclic."

*Why it is tempting.* It is true for abelian groups, and the corresponding statement for odd primes is true without any condition. Both proofs of the abelian case look as if they should carry over: "squaring has a kernel of order $2$, so the squares form a subgroup of index $2$, cyclic by induction".

*Witness.* $Q_8$: its only involution is $-1$; it has six elements of order $4$ and none of order $8$, and it is not abelian. It is the smallest witness, because a group of order $2$ or $4$ with one involution is $C_2$ or $C_4$ ($V_4$ has three).

*Where the argument fails.* At "squaring has a kernel": squaring is a homomorphism only when the group is abelian. In $Q_8$, $i^2 j^2 = 1$ and $(ij)^2 = k^2 = -1$. The squares do form a subgroup, $\lbrace \pm 1 \rbrace$, but its index is $4$, not $2$. The same witness is used in [[grp.abelian.false-unique-subgroup-of-order-p-nonabelian]] and [[grp.classification.false-unique-involution-cyclic]].

<!-- unit: kind=false-statement id=grp.pgroups.false-unique-involution-q8-or-cyclic check=attacked,script -->
**False statement.** "A $2$-group with exactly one involution is cyclic or isomorphic to $Q_8$."

*Why it is tempting.* $Q_8$ is the witness everyone meets first, and among the groups of order $8$ the statement is right. The argument runs: "a maximal normal abelian subgroup $A = \langle x \rangle$ has index $2$; an outside element $y$ inverts $x$ and $y^2$ is the involution of $A$; these relations describe $Q_8$."

*Witness.* $Q_{16}$: it has order $16$, so it is not $Q_8$; it is not abelian, so not cyclic; and its only involution is $z = x^4$, because every element outside $\langle x \rangle$ has square $z$. Among the $14$ groups of order $16$, the only ones with one involution are $C_{16}$ and $Q_{16}$ (Exercise 6).

*Where the argument fails.* At "these relations describe $Q_8$". The relations $y x y^{-1} = x^{-1}$, $y^2 = x^{\lvert x \rvert / 2}$ describe $Q_8$ only when $x$ has order $4$. The order of $A$ can be any power of $2$ from $4$ on, and each gives a different group $Q_{2^n}$.

<!-- unit: kind=false-statement id=grp.pgroups.false-non-cyclic-has-normal-klein check=attacked,script -->
**False statement.** "A $2$-group that is not cyclic has a normal subgroup isomorphic to $V_4$."

*Why it is tempting.* It is the case $p = 2$ of [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]], and it is true for every non-cyclic abelian $2$-group and for $D_4$, where $\lbrace e, r^2, s, r^2 s \rbrace$ is a normal Klein subgroup.

*Witness.* Two witnesses, which fail in different ways. $Q_8$ has no Klein subgroup at all, since it has one involution. $D_8$, the dihedral group of order $16$ with $x$ of order $8$, $y x y^{-1} = x^{-1}$, $y^2 = e$ and $z = x^4$, has Klein subgroups and none is normal. Indeed a Klein subgroup $V$ contains three involutions; $\langle x \rangle$ contains only one, so $V$ contains some $x^c y$. If $V$ were normal it would contain $x\,(x^c y)\,x^{-1} = x^{c+2} y$ and hence $x^{c+2} y\,(x^c y)^{-1} = x^2$, an element of order $4$; but $V$ has no element of order $4$. (The Klein subgroups of $D_8$ are the four subgroups $\lbrace e, z, x^c y, x^{c+4} y \rbrace$, $0 \le c \le 3$.) The semidihedral group $SD_{16}$ is a third witness, of the second kind.

*Where the argument fails.* Run the proof for odd $p$ with $p = 2$. For $G = D_8$: $Z_0 = \lbrace e, z \rbrace$, $G/Z_0 \cong D_4$ has a normal Klein subgroup, and its preimage is $E = \langle x^2, y \rangle \cong D_4$. The set $K(E)$ of solutions of $g^2 = e$ in $E$ has six elements and is not a subgroup. For $G = Q_8$: $G/Z_0 \cong V_4$, so $E = Q_8$, and $K(E) = \lbrace e, z \rbrace$ has order $2$, not at least $4$. The step "the elements with $g^p = e$ in a group of order $p^3$ form a subgroup of order at least $p^2$" is true for odd $p$ only ([[grp.pgroups.false-elements-of-order-p-form-subgroup]]).

<!-- unit: kind=false-statement id=grp.pgroups.false-unique-subgroups-of-prime-order-cyclic check=attacked,script -->
**False statement.** "A finite group that has exactly one subgroup of order $p$ for every prime $p$ dividing its order is cyclic."

*Why it is tempting.* It is true for abelian groups: each primary part is cyclic by the theorem on abelian groups, and a product of cyclic groups of coprime orders is cyclic. $Q_8$ refutes the statement as it stands, but one may hope that the quaternion groups are the only obstacle: "each Sylow subgroup is a $p$-group with one subgroup of order $p$, so it is cyclic or generalised quaternion; if all of them are cyclic, the group is the direct product of its cyclic Sylow subgroups, hence cyclic."

*Witness.* The dicyclic group of order $12$ ([[grp.zoo.dicn]]): $G = \langle a \rangle \rtimes \langle b \rangle$ with $a$ of order $3$, $b$ of order $4$ and $b a b^{-1} = a^{-1}$. Its elements are the $a^i b^j$. For $j$ odd, $(a^i b^j)^2 = a^i a^{-i} b^{2j} = b^2$, so these six elements have order $4$. The element $b^2$ commutes with $a$, so $(a^i b^2)^2 = a^{2i}$ and $a^i b^2$ has order $2$ for $i = 0$ and order $6$ for $i = 1, 2$. So $G$ has one involution, $b^2$; two elements of order $3$, $a$ and $a^2$; six of order $4$; and two of order $6$. It has exactly one subgroup of order $2$ and exactly one of order $3$; its Sylow subgroups are cyclic, of orders $4$ and $3$; and it is not abelian. It is not a $p$-group, so the main theorem says nothing about it.

*Where the argument fails.* At "the group is the direct product of its cyclic Sylow subgroups". The first half of the argument is right: every Sylow subgroup is cyclic or generalised quaternion. But the Sylow subgroups need not be normal, and they need not commute with each other: here $\langle b \rangle$ is one of three Sylow $2$-subgroups, and $b$ inverts $a$. The main theorem controls each Sylow subgroup and not the way they are put together; that is the subject of [[grp.extensions.all-sylow-cyclic]].

## Exercises

In the exercises $Q_{2^n}$ has its pair $(x, y)$, with $x$ of order $2^{n-1}$, $y x y^{-1} = x^{-1}$ and $y^2 = z = x^{2^{n-2}}$, and $X = \langle x \rangle$.

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** How many subgroups of order $p$ does each group have?

- (a) $p = 2$, order $32$: $C_{32}$, $C_{16} \times C_2$, $D_{16}$, $Q_{32}$, $SD_{32}$, $M_{32}$.
- (b) $p = 3$, order $27$: $C_{27}$, $C_9 \times C_3$, $M_{27}$, and the Heisenberg group $H_3$, in which every element other than $e$ has order $3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $1$, $3$, $17$, $1$, $9$, $3$. (b) $1$, $4$, $4$, $13$.

The number of subgroups of order $p$ is the number of elements of order $p$ divided by $p - 1$.

(a) A cyclic group has one involution. In $C_{16} \times C_2$ the element $(a, b)$ has square $(a^2, e)$, which is the identity for the two $a$ with $a^2 = e$ and both $b$: four solutions of $g^2 = e$, so three involutions. The other four groups are the four families of order $2^n$ with $n = 5$, whose numbers of involutions are $2^{n-1} + 1 = 17$ (dihedral), $1$ (quaternion), $2^{n-2} + 1 = 9$ (semidihedral) and $3$ (modular) by [[grp.pgroups.two-groups-of-maximal-class-data]].

(b) $C_{27}$ has two elements of order $3$. In $C_9 \times C_3$ the solutions of $g^3 = e$ are the pairs $(a, b)$ with $a^3 = e$: $3 \cdot 3 = 9$ of them, so eight elements of order $3$ and $8/2 = 4$ subgroups. $M_{27}$ has the same number of elements of each order as $C_9 \times C_3$ ([[grp.pgroups.modular-group-properties]], part 4): again $4$. In $H_3$ all $26$ elements other than $e$ have order $3$: $13$ subgroups.

The groups with exactly one are the two cyclic groups and $Q_{32}$, as the main theorem says.

**Techniques.** [[tech.count-elements-by-order]]: the subgroups of order $p$ are counted through the elements of order $p$, each subgroup holding $p - 1$ of them.

**Where else.** [[grp.pgroups.eg-order-27-subgroups-of-order-3]]; [[grp.pgroups.order-p-squared-classification.proof-distinct-by-elements-of-order-p]]; [[grp.pgroups.counting-elements-of-order-p]], which explains why every answer is congruent to $1$ modulo $p$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** For $Q_{32}$: (a) how many elements are there of each order? (b) How many subgroups are there of each order, and what is each up to isomorphism?

<details>
<summary>Solution</summary>

**Answer.** (a) Orders $1, 2, 4, 8, 16$: $1, 1, 18, 4, 8$ elements. (b) Orders $1, 2, 4, 8, 16, 32$: $1, 1, 9, 5, 3, 1$ subgroups, $20$ in all. Those of order $4$ are all cyclic; of the five of order $8$ one is $C_8$ and four are $Q_8$; of the three of order $16$ one is $C_{16}$ and two are $Q_{16}$.

Here $n = 5$, $x$ has order $16$ and $z = x^8$.

(a) The cyclic group $X$ of order $16$ has $1, 1, 2, 4, 8$ elements of orders $1, 2, 4, 8, 16$. The $16$ elements outside $X$ all have order $4$ ([[grp.pgroups.generalised-quaternion-properties]], part 1). So there are $2 + 16 = 18$ elements of order $4$.

(b) By part 4 of the theorem there are $2^{5-m} + 1$ subgroups of order $2^m$ for $m = 2, 3, 4$: $9$, $5$ and $3$; and one each of orders $1$, $2$, $32$. The total is $20 = 2^4 + 5 - 1$. For each order one subgroup lies in $X$ and is cyclic. The others are $\langle x^d \rangle \cup \langle x^d \rangle x^c y$ with $d = 2^{5-m}$; by part 3 they are cyclic of order $4$ when $\langle x^d \rangle$ has order $2$ (that is $m = 2$, $d = 8$: the eight subgroups $\langle x^c y \rangle$, $0 \le c < 8$), and generalised quaternion otherwise: four copies of $Q_8$ ($d = 4$) and two of $Q_{16}$ ($d = 2$).

As a check, each of the eight subgroups $\langle x^c y \rangle$ holds two elements of order $4$, which accounts for the $16$ outside elements.

**Techniques.** [[tech.rewrite-to-a-normal-form]]: every subgroup is described through the elements $x^a$ and $x^c y$ it contains.

**Where else.** [[grp.pgroups.eg-subgroups-of-q8-and-q16]]; [[x.grp.pgroups.cyclic-maximal-subgroup.03]], which lists the subgroups of index $2$ of all four families; [[grp.pgroups.counting-subgroups]], which predicts that the six counts are odd.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.03 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 3.** True or false? Give a proof or a witness.

- (a) A $2$-group in which every abelian subgroup is cyclic is cyclic.
- (b) A group of order $p^n$, $n \ge 1$, with exactly one subgroup of index $p$ is cyclic.
- (c) A non-trivial $p$-group whose centre is cyclic has exactly one subgroup of order $p$.
- (d) A non-trivial $p$-group has exactly one subgroup of order $p$ if and only if its centre is cyclic and contains every element of order $p$.
- (e) If a $p$-group $G$ has exactly one subgroup of order $p$, then so does every subgroup of $G$ other than $\lbrace e \rbrace$, and so does every quotient of $G$ other than the trivial one.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False. (d) True. (e) False.

(a) $Q_8$: its abelian subgroups are its five proper subgroups, all cyclic, and $Q_8$ is not abelian.

(b) The maximal subgroups of a $p$-group are its subgroups of index $p$ ([[grp.pgroups.maximal-subgroups]]), and a $p$-group with at most one maximal subgroup is cyclic ([[grp.pgroups.cyclic-iff-one-maximal]]).

(c) $D_4$: its centre $\lbrace e, r^2 \rbrace$ is cyclic and it has five involutions. Another witness is $M_{16}$, with cyclic centre $\langle x^2 \rangle$ of order $4$ and three involutions.

(d) Suppose $G$ has exactly one subgroup $P$ of order $p$. The centre is an abelian subgroup, so it is cyclic ([[grp.pgroups.every-abelian-subgroup-cyclic]]). It is not trivial ([[grp.pgroups.centre-nontrivial]]), so it contains a subgroup of order $p$, which must be $P$. An element of order $p$ generates a subgroup of order $p$, that is $P$, so it lies in $P \subseteq Z(G)$. Conversely, suppose $Z(G)$ is cyclic and contains every element of order $p$. Then the elements of order $p$ of $G$ are those of the cyclic group $Z(G)$, which is not trivial; it has $p - 1$ of them. So $G$ has $(p-1)/(p-1) = 1$ subgroup of order $p$.

(e) The part about subgroups is true (Step 1 of Proof A). The part about quotients is false: $Q_8 / \lbrace \pm 1 \rbrace \cong V_4$ has three subgroups of order $2$. More generally no quotient of $Q_{2^n}$ by a non-trivial normal subgroup, other than those of order at most $2$, has one involution ([[grp.pgroups.generalised-quaternion-properties]], part 5).

**Techniques.** [[tech.search-the-small-groups-first]] for the witnesses in (a), (c) and (e): $Q_8$ and $D_4$ are tried before anything larger. Parts (b) and (d) apply statements directly.

**Where else.** [[grp.pgroups.false-unique-involution-cyclic]]; [[grp.extensions.false-every-abelian-subgroup-cyclic-suffices]], where (a) is the reason a group with all abelian subgroups cyclic need not have cyclic Sylow subgroups; [[grp.pgroups.minimal-normal-order-p]], whose part 3 is about $p$-groups with cyclic centre.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Let $G$ be a finite group of even order with exactly one involution $t$; $G$ need not be a $2$-group. The following proves that $t$ is central and that every Sylow $2$-subgroup of $G$ is cyclic or generalised quaternion. One step is missing. Supply it.

1. For $g \in G$ the element $g t g^{-1}$ has order $2$, so it is $t$. Hence $t$ is central.
2. Let $S$ be a Sylow $2$-subgroup of $G$. Its order is the largest power of $2$ dividing $\lvert G \rvert$, which is at least $2$; so $S \ne \lbrace e \rbrace$.
3. (missing)
4. By the theorem on $p$-groups with one subgroup of order $p$, $S$ is cyclic or generalised quaternion.

<details>
<summary>Solution</summary>

**The missing step.** *$S$ has exactly one involution.* The group $S$ is a non-trivial $2$-group, so it contains an involution ([[grp.actions.cauchy]]). An involution of $S$ is an involution of $G$, so it is $t$. Hence $t \in S$ and $t$ is the only involution of $S$; so $S$ has exactly one subgroup of order $2$, and step 4 applies.

Without this step, step 4 has no hypothesis to work with: the theorem is about a $p$-group with one subgroup of order $p$, and steps 1 and 2 say nothing yet about the involutions of $S$. Once $t \in S$ is established, uniqueness in $G$ gives uniqueness in $S$.

**Techniques.** None from the registry. The step restricts the hypothesis from $G$ to a subgroup, as Step 1 of Proof A does.

**Where else.** [[grp.foundations.unique-involution-central]], which is step 1; Exercise 13, where the group is $SL_2(\mathbb{F}_p)$; [[grp.pgroups.false-unique-subgroups-of-prime-order-cyclic]], which shows that the conclusion cannot be improved to "$G$ is cyclic or quaternion".

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.05 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 5.** Let $G$ be a finite $p$-group that is not cyclic and, if $p = 2$, not generalised quaternion. Prove that $G$ has at least $p + 1$ subgroups of order $p$. Show that for every $p$ there is such a group with exactly $p + 1$.

<details>
<summary>Solution</summary>

$G$ is not trivial, since the trivial group is cyclic. By the main theorem $G$ does not have exactly one subgroup of order $p$.

*First solution.* By [[grp.pgroups.every-abelian-subgroup-cyclic]], (c) fails as (a) does: $G$ has a subgroup $E \cong C_p \times C_p$. It has $p + 1$ subgroups of order $p$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]), and they are subgroups of $G$.

*Second solution.* The number of subgroups of order $p$ of a $p$-group is congruent to $1$ modulo $p$ ([[grp.pgroups.counting-subgroups]] with $k = 1$). It is positive and not $1$, so it is at least $1 + p$.

*The bound is attained.* $C_p \times C_p$ has exactly $p + 1$. So has $C_{p^2} \times C_p$: the solutions of $g^p = e$ are the $p \cdot p$ pairs $(a, b)$ with $a^p = e$, giving $p^2 - 1$ elements of order $p$ and $(p^2 - 1)/(p - 1) = p + 1$ subgroups. For $p = 2$ these are $V_4$ and $C_4 \times C_2$, with three involutions each.

**Techniques.** None from the registry in the first solution, which applies two statements of this lesson. The second solution combines the main theorem with a congruence from another lesson.

**Where else.** [[grp.pgroups.counting-elements-of-order-p]]; [[grp.actions.false-unique-subgroup-of-order-p]]; [[grp.pgroups.eg-order-27-subgroups-of-order-3]], where the possible numbers at order $27$ are $1$, $4$ and $13$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.06 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 6.** (a) Find all groups of order $16$ with exactly one involution. (b) Find five groups of order $16$, no two of them isomorphic, each with exactly three involutions. (c) Show that in any $2$-group with exactly three involutions, the involutions and $e$ form a normal Klein subgroup.

<details>
<summary>Solution</summary>

**Answer.** (a) $C_{16}$ and $Q_{16}$. (b) $C_8 \times C_2$, $C_4 \times C_4$, $M_{16}$, $C_4 \rtimes C_4$ (with a generator of the second factor inverting the first) and $C_2 \times Q_8$.

(a) By the main theorem a group of order $16$ with one involution is cyclic or generalised quaternion, and both $C_{16}$ and $Q_{16}$ have one.

(b) *Three involutions each.* In an abelian group the solutions of $g^2 = e$ form a subgroup; in $C_8 \times C_2$ and in $C_4 \times C_4$ it has order $2 \cdot 2 = 4$, so there are three involutions. $M_{16}$ has three ([[grp.pgroups.two-groups-of-maximal-class-data]]). $C_4 \rtimes C_4$ has one element of order $1$, three of order $2$ and twelve of order $4$ ([[grp.pgroups.eg-c4-by-c4-no-element-of-order-8]]). In $C_2 \times Q_8$, $(u, q)^2 = (e, q^2)$ is the identity exactly when $q = \pm 1$: four solutions, three involutions.

*No two are isomorphic.* The first two are abelian and the other three are not. $C_8 \times C_2$ has an element of order $8$ and $C_4 \times C_4$ has none. $M_{16}$ has an element of order $8$ and the last two have none. In $C_2 \times Q_8$ every element of order $4$ has the same square, $(e, -1)$, so the set of squares has two elements; in $C_4 \rtimes C_4 = \langle a \rangle \rtimes \langle b \rangle$ the squares $e$, $a^2$ and $b^2$ are three different elements ($a^2 \ne b^2$ because $\langle a \rangle \cap \langle b \rangle = \lbrace e \rbrace$).

*Marking.* Any five different groups from this list are a correct answer to (b). In fact these five are all the groups of order $16$ with exactly three involutions; that needs the list of the $14$ groups of order $16$ ([[grp.pgroups.order-16-list]]), which this lesson does not prove, and it is not part of the exercise.

(c) Let $G$ be a $2$-group with exactly three involutions. Its centre contains an involution $u$ ([[grp.pgroups.centre-nontrivial]], [[grp.actions.cauchy]]). Let $v$ be another involution. Then $uv = vu$, so $(uv)^2 = u^2 v^2 = e$, and $uv \ne e$, $uv \ne u$, $uv \ne v$. So $uv$ is the third involution, and $V = \lbrace e, u, v, uv \rbrace$ is closed under multiplication: a Klein subgroup. It is the set of all solutions of $g^2 = e$ in $G$, and conjugation carries a solution to a solution, so $V$ is normal.

**Techniques.** [[tech.distinguish-by-an-invariant]] in (b): commutativity, the largest order of an element and the number of squares tell the five groups apart. Part (a) applies the main theorem; part (c) is a direct computation.

**Where else.** [[grp.pgroups.order-16-invariants]]; [[grp.pgroups.false-unique-involution-q8-or-cyclic]]; [[grp.pgroups.false-modular-distinguished-by-order-statistics]], where $M_{16}$ and $C_8 \times C_2$ cannot be told apart by element orders.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** Find each of the following, or show that none exists.

- (a) A $2$-group that is not cyclic and not generalised quaternion and has no normal Klein subgroup.
- (b) A non-cyclic group of order $3^n$ in which every abelian subgroup is cyclic.
- (c) A non-abelian group of order $24$ with exactly one subgroup of order $2$ and exactly one subgroup of order $3$.

<details>
<summary>Solution</summary>

**Answer.** (a) $D_8$, the dihedral group of order $16$ (or $SD_{16}$). (b) None. (c) $C_3 \times Q_8$.

(a) $D_8$ has nine involutions, so it is neither cyclic nor quaternion. It has no normal Klein subgroup: a Klein subgroup $V$ contains an involution $x^c y$ outside $\langle x \rangle$, since $\langle x \rangle$ has only one; if $V$ were normal it would contain $x\,(x^c y)\,x^{-1}\,(x^c y)^{-1} = x^2$, of order $4$. The same argument works in every dihedral group of order at least $16$. It does not work in $D_4$, where $x^2$ has order $2$, and $D_4$ does have normal Klein subgroups.

(b) Let $G$ have order $3^n$ with every abelian subgroup cyclic; then $G \ne \lbrace e \rbrace$ or $G$ is cyclic already. By [[grp.pgroups.every-abelian-subgroup-cyclic]] $G$ has exactly one subgroup of order $3$, and by the main theorem for an odd prime $G$ is cyclic.

(c) In $C_3 \times Q_8$ the element $(c, q)$ has order $2$ exactly when $c = e$ and $q = -1$, and order $3$ exactly when $c \ne e$ and $q = 1$ (the orders of elements of $Q_8$ are $1$, $2$, $4$). So there is one involution and there are two elements of order $3$: one subgroup of each order. The group is not abelian because $Q_8$ is not. (The dicyclic group of order $24$ is another answer. $SL_2(\mathbb{F}_3)$ is not: it has one involution and four subgroups of order $3$.)

**Techniques.** [[tech.search-the-small-groups-first]] in (a) and (c). Part (b) applies two theorems of this lesson.

**Where else.** [[grp.pgroups.false-non-cyclic-has-normal-klein]]; Exercise 15, which finds every answer to (a); [[grp.pgroups.false-unique-subgroups-of-prime-order-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The statement "every $2$-group that is not cyclic has a normal Klein subgroup" is false. Which step of this "proof" by induction on $\lvert G \rvert$ is wrong, and why?

1. Let $G$ be a non-cyclic $2$-group, let $w$ be a central involution and $Z_0 = \lbrace e, w \rbrace$.
2. If $G/Z_0$ is cyclic, then $G$ is abelian. Being non-cyclic, it has two different involutions, and they generate a Klein subgroup, which is normal because $G$ is abelian.
3. Otherwise, by induction, $G/Z_0$ has a normal Klein subgroup $E/Z_0$, where $E$ is a normal subgroup of $G$ of order $8$.
4. The set $K$ of all $g \in E$ with $g^2 = e$ is a subgroup of $E$ of order at least $4$.
5. Every automorphism of $E$ carries $K$ to itself, so $K$ is normal in $G$; and $K$ contains a normal subgroup $N$ of $G$ of order $4$.
6. Every element of $N$ has square $e$, so $N$ is a Klein subgroup.

<details>
<summary>Solution</summary>

**Answer.** Step 4.

Step 4 is true when $E$ is abelian, and false for both non-abelian groups of order $8$. If $E \cong D_4$, the solutions of $g^2 = e$ are $e$, the rotation of order $2$ and the four reflections: six elements, and six does not divide eight, so they are not a subgroup. If $E \cong Q_8$, the solutions are $\pm 1$: a subgroup, but of order $2$. Both cases happen. For $G = D_8$ and $w = x^4$, the quotient $G/Z_0 \cong D_4$ has the normal Klein subgroup $\langle x^2, y \rangle / Z_0$, and $E = \langle x^2, y \rangle \cong D_4$. For $G = Q_8$, $G/Z_0 \cong V_4$ and $E = Q_8$.

The other steps are correct as steps: 1 uses the centre of a $2$-group; 2 is the abelian case; 3 is the induction hypothesis and the correspondence theorem; 5 and 6 would follow from 4. For an odd prime $p$ the corresponding step 4, about the solutions of $g^p = e$ in a group of order $p^3$, is true ([[grp.pgroups.omega-of-order-p-cubed]]), and the proof is then the proof of [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]].

**Techniques.** [[tech.pass-through-a-characteristic-subgroup]], misapplied: the set defined without choices is not a subgroup, or is too small.

**Where else.** [[grp.pgroups.false-elements-of-order-p-form-subgroup]]; [[grp.pgroups.false-p-th-power-map-homomorphism]], the reason the solutions of $g^2 = e$ are not a subgroup; [[grp.pgroups.false-non-cyclic-has-normal-klein]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $G$ be a $p$-group with exactly one subgroup of order $p$. The lines below, in the right order, prove that $G$ is cyclic or generalised quaternion. Two lines do not belong. Put the others in order.

- **A.** If $G \ne A$, the image of $G$ in the group of units is a non-trivial $p$-group, so it has a subgroup of order $p$; let $B$ be the preimage of that subgroup in $G$. Then $[B : A] = p$ and $B$ is not abelian.
- **B.** So $[G : A] = 2$, $G = B$, and $G$ is generalised quaternion.
- **C.** The centre of $G$ is cyclic, so it is equal to $A$.
- **D.** Let $A$ be a maximal normal abelian subgroup of $G$. It is its own centraliser, and it has exactly one subgroup of order $p$, so it is cyclic: $A = \langle x \rangle$. If $G=A$, then $G$ is cyclic and we are done.
- **E.** An element $g$ acting by $x \mapsto x^{1 + \lvert A \rvert / 2}$ has $g^2 = x^{2t}$ for an integer $t$, and for a suitable $c$ the element $x^c g$ is an involution outside $A$. This is impossible.
- **F.** $B$ has a cyclic subgroup of index $p$ and exactly one subgroup of order $p$, and it is not cyclic; so $p = 2$ and $B$ is generalised quaternion.
- **G.** The group of units modulo $\lvert A \rvert$ is cyclic and $G/A$ is a $p$-group, so $G/A$ is cyclic.
- **H.** If $[G : A] \ge 4$, the image of $G$ in the group of units contains the residue $1 + \lvert A \rvert / 2$.
- **I.** Conjugation, $g x g^{-1} = x^{\rho(g)}$, gives a homomorphism $\rho$ from $G$ to the group of units modulo $\lvert A \rvert$, with kernel $A$.

<details>
<summary>Solution</summary>

**Answer.** D, I, A, F, H, E, B. Lines C and G do not belong.

Line C is false: in $Q_8$ the centre has order $2$ and a maximal normal abelian subgroup has order $4$. Line G is false for $p = 2$: the units modulo $2^m$ are not a cyclic group when $m \ge 3$ ([[grp.pgroups.false-units-mod-2-power-cyclic]]); and no line needs it.

The order is forced. D introduces $A$ and $x$. I needs $x$, and uses that $A$ is its own centraliser for the kernel. A needs the image of $G$ in the units, from I, and introduces $B$. F is about $B$ and yields $p = 2$. H speaks of $\lvert A \rvert / 2$, so it comes after $p = 2$ is known. E refutes the possibility raised by H. B draws the conclusion from "not $[G:A] \ge 4$" and from F.

**Techniques.** [[tech.take-a-self-centralising-normal-subgroup]] (line D) and [[tech.act-on-normal-subgroup-by-automorphisms]] (lines I, A and H): the proof is the passage from a self-centralising cyclic subgroup to a subgroup of its automorphism group.

**Where else.** [[grp.pgroups.unique-subgroup-of-order-p.proof-maximal-normal-abelian-subgroup]], which these lines are; Exercise 15, where the same lines with a different line E classify another family; [[grp.pgroups.normal-abelian-subgroup-bound]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $G$ be a finite $p$-group with $G \ne \lbrace e \rbrace$.

- (a) Prove that $G$ has exactly one subgroup of order $p$ if and only if any two subgroups of $G$ other than $\lbrace e \rbrace$ have an intersection other than $\lbrace e \rbrace$.
- (b) Suppose $G$ has exactly one subgroup of order $p$, and $H, K$ are subgroups with $H \cap K = \lbrace e \rbrace$ and $HK = G$. Prove that $H = \lbrace e \rbrace$ or $K = \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

(a) Suppose $P$ is the only subgroup of order $p$. A subgroup $H \ne \lbrace e \rbrace$ is a non-trivial $p$-group, so it contains a subgroup of order $p$ ([[grp.actions.cauchy]]), which is $P$. So any two subgroups other than $\lbrace e \rbrace$ both contain $P$, and their intersection contains $P$.

Conversely, suppose any two subgroups other than $\lbrace e \rbrace$ have an intersection other than $\lbrace e \rbrace$. $G$ has a subgroup of order $p$ by Cauchy's theorem. If $P_1 \ne P_2$ were two of them, $P_1 \cap P_2$ would be a subgroup of $P_1$ other than $P_1$, so of order $1$, as $p$ is prime; this contradicts the hypothesis. So there is exactly one.

(b) If $H$ and $K$ were both different from $\lbrace e \rbrace$, then by (a) $H \cap K \ne \lbrace e \rbrace$. So one of them is trivial (and the other is $G$).

In particular no proper non-trivial normal subgroup of a cyclic $p$-group or of $Q_{2^n}$ has a complement, and such a group is not a semidirect product, or a direct product, of two proper subgroups.

**Techniques.** [[tech.rule-out-a-complement-by-element-orders]] in (b): every non-trivial subgroup already contains the elements of order $p$, so no subgroup can miss another.

**Where else.** [[x.grp.pgroups.cyclic-maximal-subgroup.07]], which counts the complements of $\langle x \rangle$ in the four families and finds none in $Q_{2^n}$; [[grp.pgroups.false-q8-is-split]]; [[grp.pgroups.false-cyclic-index-p-always-splits]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a $p$-group with exactly one subgroup of order $p$, and let $G$ act on a finite set $\Omega$ in such a way that $e$ is the only element fixing every point. Prove that some orbit has exactly $\lvert G \rvert$ points. What is the least $m$ such that $Q_{16}$ is isomorphic to a subgroup of $S_m$? What is it for $D_4$?

<details>
<summary>Solution</summary>

Let $P$ be the subgroup of order $p$. For $\omega \in \Omega$ let $G_\omega$ be its stabiliser. If $G_\omega \ne \lbrace e \rbrace$ for every $\omega$, then every $G_\omega$ contains a subgroup of order $p$ ([[grp.actions.cauchy]]), which is $P$; so the elements of $P$ fix every point of $\Omega$, against the hypothesis. Hence $G_\omega = \lbrace e \rbrace$ for some $\omega$, and the orbit of $\omega$ has $[G : G_\omega] = \lvert G \rvert$ points ([[grp.actions.orbit-stabiliser]]).

*$Q_{16}$.* A subgroup of $S_m$ isomorphic to $Q_{16}$ acts on $\lbrace 1, \dots, m \rbrace$ with only the identity fixing every point, so $m \ge 16$ by what was just proved. And $Q_{16}$ acts on itself by left multiplication, which embeds it in $S_{16}$. So the least $m$ is $16$.

*$D_4$.* The symmetries of a square permute its four vertices, and only the identity fixes all four: $D_4$ is isomorphic to a subgroup of $S_4$. It is not isomorphic to a subgroup of $S_3$, of order $6$. So the least $m$ is $4$. The proof above breaks down for $D_4$ at "which is $P$": the stabilisers of the vertices are two different subgroups of order $2$, generated by the reflections in the two diagonals.

**Techniques.** None from the registry. The solution looks at the stabilisers of a given action and applies the orbit-stabiliser theorem to a point whose stabiliser is trivial.

**Where else.** The same argument for $Q_8$ is in [[lesson.grp.classification.order-8]]; [[grp.actions.coset-action]], whose part 5 says that an action on the cosets of $H$ is faithful exactly when $H$ contains no non-trivial normal subgroup; [[grp.actions.n-factorial]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.12 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $F$ be a field whose characteristic is not $p$, let $V \ne 0$ be a vector space over $F$, and let $G$ be a finite group of invertible linear maps $V \to V$ such that no element of $G$ other than the identity fixes a non-zero vector. Prove that every subgroup of $G$ of order $p^2$ is cyclic. What follows for a Sylow $p$-subgroup of $G$?

<details>
<summary>Solution</summary>

Suppose $E \le G$ is isomorphic to $C_p \times C_p$. Let $P_0, \dots, P_p$ be its $p + 1$ subgroups of order $p$ ([[grp.pgroups.subgroups-of-order-p-squared-group]]). Every element of $E$ other than the identity has order $p$ and lies in exactly one $P_i$, the one it generates; the identity lies in all $p + 1$.

Fix $v \in V$. For a subgroup $H$ of $E$ put $s_H = \sum_{g \in H} g(v)$. For $h \in H$, $h(s_H) = \sum_{g \in H} (hg)(v) = s_H$, because $g \mapsto hg$ permutes $H$. So $s_H$ is fixed by every element of $H$. If $H \ne \lbrace 1 \rbrace$, an element of $H$ other than the identity fixes $s_H$, so by hypothesis $s_H = 0$. Hence

$$s_{P_0} = \cdots = s_{P_p} = 0 \qquad \text{and} \qquad s_E = 0 .$$

Now add the $p + 1$ sums $s_{P_i}$. Each $g(v)$ with $g \ne 1$ occurs once, and $v = 1(v)$ occurs $p + 1$ times; so

$$0 = \sum_{i=0}^{p} s_{P_i} = \sum_{g \in E} g(v) + p\,v = s_E + p\,v = p\,v .$$

As the characteristic of $F$ is not $p$, $p$ is invertible in $F$ and $v = 0$. This holds for every $v \in V$, so $V = 0$, against the hypothesis. So $G$ has no subgroup isomorphic to $C_p \times C_p$, and a subgroup of order $p^2$, being $C_{p^2}$ or $C_p \times C_p$ ([[grp.pgroups.order-p-squared-classification]]), is cyclic.

*Sylow subgroups.* Let $S$ be a Sylow $p$-subgroup of $G$. If $S$ is trivial it is cyclic. Otherwise $S$ is a non-trivial $p$-group with no subgroup $C_p \times C_p$, so it has exactly one subgroup of order $p$ ([[grp.pgroups.every-abelian-subgroup-cyclic]]), and by the main theorem $S$ is cyclic, or $p = 2$ and $S$ is generalised quaternion.

An instance: $Q_8$, as the Sylow $2$-subgroup of $SL_2(\mathbb{F}_3)$, acts on $\mathbb{F}_3^2$, and none of its elements other than the identity has the eigenvalue $1$.

**Techniques.** [[tech.average-over-the-group]]: the sum of the images of $v$ over a subgroup is fixed by that subgroup, by shifting the index of summation. Here the sums are not divided by anything; they are forced to vanish, and comparing the sums over the subgroups of order $p$ with the sum over $E$ leaves $p\,v$.

**Where else.** [[grp.extensions.maschke]], where the same sum over a group produces an invariant complement; [[grp.pgroups.elementary-abelian-subgroup-count]], which counts the $p + 1$ lines of $C_p \times C_p$; [[grp.extensions.all-sylow-cyclic]], which treats the groups all of whose Sylow subgroups are cyclic.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.13 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 13.** Let $p$ be an odd prime and $S = SL_2(\mathbb{F}_p)$, the group of $2 \times 2$ matrices of determinant $1$ over the field with $p$ elements; its order is $p(p^2 - 1)$.

- (a) Find all involutions of $S$.
- (b) What does this lesson say about a Sylow $2$-subgroup of $S$?
- (c) Decide which case occurs for $p = 3, 5, 7$, and name the Sylow $2$-subgroup.
- (d) State and prove what happens for every odd $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) Only $-I$. (b) It is cyclic or generalised quaternion. (c) $Q_8$, $Q_8$, $Q_{16}$. (d) For every odd $p$ a Sylow $2$-subgroup of $SL_2(\mathbb{F}_p)$ is generalised quaternion, of order the largest power of $2$ dividing $p^2 - 1$.

(a) Let $g \in S$ with $g^2 = I$. Every vector is $v = \tfrac12 (v + gv) + \tfrac12 (v - gv)$, where $2$ is invertible because $p$ is odd; $g$ fixes the first summand and negates the second. So $\mathbb{F}_p^2$ is the sum of the eigenspaces of $g$ for $1$ and $-1$, and in a basis of eigenvectors $g$ is diagonal with entries $\pm 1$. Its determinant is $1$, so the entries are $1, 1$ or $-1, -1$: $g = I$ or $g = -I$. And $-I$ has determinant $1$ and order $2$, since $-1 \ne 1$ in $\mathbb{F}_p$.

(b) The order $p(p-1)(p+1)$ is even, so a Sylow $2$-subgroup $T$ is not trivial; its only involution is $-I$ (as in Exercise 4). By the main theorem $T$ is cyclic or generalised quaternion.

(c) and (d). The orders are $24$, $120$, $336$, with $2$-parts $8$, $8$, $16$. To decide between the two cases it is enough to exhibit a non-abelian $2$-subgroup, and this can be done for all odd $p$ at once. Choose $\alpha, \beta \in \mathbb{F}_p$ with $\alpha^2 + \beta^2 = -1$. They exist: the squares $\alpha^2$ take $(p+1)/2$ values, and so do the numbers $-1 - \beta^2$; two subsets of $\mathbb{F}_p$ with $(p+1)/2$ elements each have a common element. Put

$$a = \begin{pmatrix} \alpha & \beta \\ \beta & -\alpha \end{pmatrix}, \qquad b = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} .$$

Then $\det a = -\alpha^2 - \beta^2 = 1$, $\det b = 1$, and multiplying out,

$$a^2 = (\alpha^2 + \beta^2)\, I = -I, \qquad b^2 = -I, \qquad ab = \begin{pmatrix} \beta & -\alpha \\ -\alpha & -\beta \end{pmatrix} = -\,ba .$$

So $a$ and $b$ have order $4$, and $b a b^{-1} = -a = a^{-1} \ne a$. The subgroup $\langle a, b \rangle$ consists of the eight matrices $\pm I, \pm a, \pm b, \pm ab$; $(a, b)$ is a pair of it with data $(-1, 2)$, so it is $Q_8$. It lies in some Sylow $2$-subgroup $T$ ([[grp.sylow.containment]]). So $T$ is not abelian, hence not cyclic, and by (b) it is generalised quaternion. Its order is the $2$-part of $p(p^2 - 1)$, that is of $p^2 - 1$; as $p$ is odd, $p^2 \equiv 1 \pmod 8$, so this order is at least $8$, as it must be.

For $p = 3$: $p^2 - 1 = 8$, $T \cong Q_8$ (with $\alpha = \beta = 1$). For $p = 5$: $24$, $T \cong Q_8$ (with $\alpha = 2$, $\beta = 0$). For $p = 7$: $48$, $T \cong Q_{16}$ (with $\alpha = 2$, $\beta = 3$).

*What else a reader might find.* A different route to (d) bounds the order of an element of $2$-power order of $S$ by the larger of the $2$-parts of $p - 1$ and $p + 1$, through its eigenvalues in the field with $p^2$ elements; since one of these $2$-parts is exactly $2$, no element has order equal to the $2$-part of $p^2 - 1$, and $T$ is not cyclic. One may also notice that for $p = 3$ the subgroup $Q_8$ is normal in $S$, and ask for which $p$ the group $S$ has a normal Sylow $2$-subgroup. The same statements hold over every finite field of odd order.

**Techniques.** [[tech.classify-matrices-by-canonical-form]] in (a): an involution is diagonalised and its determinant read off. [[tech.tabulate-and-guess]] in (c) and (d): three cases, a pattern, then a proof. [[tech.realise-inside-a-concrete-group]] in reverse: an explicit $Q_8$ is found inside the matrix group.

**Where else.** [[x.grp.pgroups.cyclic-maximal-subgroup.13]], which identifies the Sylow $2$-subgroups of $GL_2(\mathbb{F}_3)$ and $SL_2(\mathbb{F}_3)$; [[grp.zoo.sl2-f3]]; Exercise 12, since $S$ acts on $\mathbb{F}_p^2$ but an element of order $p$ fixes a non-zero vector, so that exercise does not apply to $S$ itself.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a group of order $p^n$ and let $1 < k < n$. Suppose $G$ has exactly one subgroup of order $p^k$. Prove that $G$ is cyclic.

<details>
<summary>Solution</summary>

Let $H$ be the subgroup of order $p^k$.

*Every subgroup of order at most $p^k$ lies in $H$.* A subgroup $L$ of order $p^j$ with $j \le k$ is the first term of a chain $L = L_0 < L_1 < \cdots$ of subgroups with $\lvert L_i \rvert = p^{j+i}$, reaching $G$ ([[grp.pgroups.subgroups-subnormal]]). The term $L_{k-j}$ has order $p^k$, so it is $H$, and $L \le H$.

*$H$ is cyclic.* Since $k < n$ there is $g \in G$ with $g \notin H$. Let $\langle g \rangle$ have order $p^j$. If $j \le k$, then $\langle g \rangle \le H$ by the previous paragraph, which is false. So $j > k$, and the cyclic group $\langle g \rangle$ has a subgroup of order $p^k$, which is $H$. So $H \le \langle g \rangle$ and $H$ is cyclic. We have also shown:

$$\text{every element outside } H \text{ has order at least } p^{k+1} . \tag{$\ast$}$$

*$G$ has exactly one subgroup of order $p$.* A subgroup of order $p$ lies in $H$ by the first paragraph ($k \ge 1$), and the cyclic group $H \ne \lbrace e \rbrace$ has exactly one subgroup of order $p$.

*Conclusion.* By the main theorem $G$ is cyclic, or $p = 2$ and $G \cong Q_{2^n}$. Suppose $G = Q_{2^n}$. The elements outside $X$ have order $4$, and $4 < 2^{k+1}$ because $k \ge 2$; so by $(\ast)$ they all lie in $H$. Then $y \in H$ and $xy \in H$, so $x = (xy) y^{-1} \in H$ and $H = G$, which contradicts $k < n$. So $G$ is cyclic. $\blacksquare$

The hypothesis $k > 1$ was used only in the last paragraph. For $k = 1$ the statement is the main theorem, with its exception. Conversely a cyclic group of order $p^n$ has exactly one subgroup of each order $p^k$.

**Techniques.** None from the registry. The solution places every small subgroup inside the one subgroup of order $p^k$ by a theorem on chains of subgroups, deduces that there is one subgroup of order $p$, and applies the main theorem.

**Where else.** [[grp.pgroups.counting-subgroups]], which says that the number of subgroups of order $p^k$ is congruent to $1$ modulo $p$, so that "exactly one" is the least it can be; [[grp.foundations.cyclic-classification]]; [[grp.pgroups.generalised-quaternion-properties]], part 4, where $Q_{2^n}$ is seen to have $2^{n-k} + 1 \ge 3$ subgroups of order $2^k$ for $2 \le k \le n - 1$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.15 form=prove marking=judged level=4 check=attacked -->
**Exercise 15.** Find, with proof, all finite $2$-groups that have no normal subgroup isomorphic to $V_4$.

<details>
<summary>Solution</summary>

**Answer.** The cyclic $2$-groups; the generalised quaternion groups $Q_{2^n}$, $n \ge 3$; the dihedral groups $D_{2^{n-1}}$ of order $2^n$ with $n \ge 4$; and the semidihedral groups $SD_{2^n}$, $n \ge 4$.

Let $G$ be a $2$-group.

*Step 0: "no normal Klein subgroup" is the same as "every normal abelian subgroup is cyclic".* A normal Klein subgroup is a normal abelian subgroup that is not cyclic. Conversely let $N$ be a normal abelian subgroup of $G$ that is not cyclic. The set $K(N)$ of solutions of $g^2 = e$ in $N$ is a subgroup, because $N$ is abelian, and it is characteristic in $N$, hence normal in $G$ ([[grp.homs.characteristic-in-normal]]). As $N$ is not cyclic it has at least two involutions ([[grp.pgroups.abelian-unique-subgroup-of-order-p]]), so $\lvert K(N) \rvert \ge 4$. So $K(N)$ contains a normal subgroup of $G$ of order $4$ ([[grp.pgroups.normal-subgroups-around-a-normal-subgroup]], part 1), and all its elements have square $e$: it is a normal Klein subgroup.

So suppose from now on that every normal abelian subgroup of $G$ is cyclic.

*Step 1: the frame of Proof A.* Let $A$ be a maximal normal abelian subgroup. It is cyclic, $A = \langle x \rangle$ of order $2^m$, and $C_G(A) = A$ ([[grp.pgroups.maximal-normal-abelian-self-centralising]]). If $G = A$, then $G$ is cyclic. Suppose $G \ne A$. As in Step 3 of Proof A, $g x g^{-1} = x^{\rho(g)}$ defines a homomorphism $\rho \colon G \to U(2^m)$ with kernel $A$; its image $R \cong G/A$ is a non-trivial subgroup of the abelian group $U(2^m)$. So $m \ge 2$.

*Step 2: if $m \ge 3$, then $1 + 2^{m-1} \notin R$.* Suppose $g \in G$ acts by $x \mapsto x^r$ with $r = 1 + 2^{m-1}$. As in Step 5 of Proof A, $B = A \cup Ag$ is a subgroup of order $2^{m+1}$, and there is $c$ such that $g_1 = x^c g$ is an involution outside $A$. Then $(x, g_1)$ is a pair of $B$ with data $(1 + 2^{m-1},\ 0)$, so $B \cong M_{2^{m+1}}$, with $m + 1 \ge 4$. In the modular group the solutions of $b^2 = e$ form a Klein subgroup $V$ ([[grp.pgroups.modular-group-properties]], part 3), and it is characteristic in $B$. Now $B = \rho^{-1}(\lbrace 1, r \rbrace)$ is the preimage of a subgroup of the abelian group $R$; that subgroup is normal in $R$, so $B$ is normal in $G$. Hence $V$ is normal in $G$ ([[grp.homs.characteristic-in-normal]]): a normal Klein subgroup, which is excluded.

*Step 3: $\lvert R \rvert = 2$.* If $m = 2$ this holds because $U(4)$ has order $2$. If $m \ge 3$ and $\lvert R \rvert \ge 4$, then $1 + 2^{m-1} \in R$ by the argument of Step 5 of Proof A (which used only that $R$ is a subgroup of $U(2^m)$ of order at least $4$), against Step 2.

*Step 4: the candidates.* So $[G : A] = 2$: $G$ is a non-abelian group (as $C_G(A) = A \ne G$) of order $2^{m+1}$ with a cyclic subgroup of index $2$. By [[grp.pgroups.cyclic-maximal-subgroup]] it is $D_4$ or $Q_8$, or one of $D_{2^{n-1}}$, $Q_{2^n}$, $SD_{2^n}$, $M_{2^n}$ with $n \ge 4$. Two of these have a normal Klein subgroup: in $D_4$ the subgroup $\lbrace e, x^2, y, x^2 y \rbrace$ has index $2$; in $M_{2^n}$ the solutions of $g^2 = e$ form a characteristic Klein subgroup. The others are on the list of the answer.

*Step 5: the groups on the list have no normal Klein subgroup.* A non-trivial cyclic $2$-group and a generalised quaternion group each have one involution. They have no Klein subgroup, and the trivial group has none either. Let $G$ be $D_{2^{n-1}}$ or $SD_{2^n}$ with $n \ge 4$, with its pair $(x, y)$ and $y x y^{-1} = x^r$, where $r = -1$ or $r = -1 + 2^{n-2}$. Suppose $V$ is a normal Klein subgroup. It has three involutions and $\langle x \rangle$ has one, so $V$ contains some $g = x^c y$. Then $V$ contains $x g x^{-1} = x^{c+1}\,(y x^{-1} y^{-1})\,y = x^{c + 1 - r} y$, and so it contains $(x g x^{-1})\, g^{-1} = x^{1 - r}$. Now $1 - r = 2$ in the dihedral case, and $1 - r = 2 - 2^{n-2} = 2(1 - 2^{n-3})$ with $1 - 2^{n-3}$ odd in the semidihedral case, because $n \ge 4$. In both cases $x^{1-r}$ has the order of $x^2$, which is $2^{n-2} \ge 4$. But $V$ has no element of order $4$. So there is no such $V$. $\blacksquare$

For an odd prime the corresponding list contains the cyclic groups only; that is [[grp.pgroups.odd-non-cyclic-has-normal-rank-two]].

**Techniques.** [[tech.ask-what-the-proof-used]]: Proof A of the main theorem used "one involution" only to make $A$ cyclic and to exclude the action $x \mapsto x^{1 + 2^{m-1}}$, and both survive under the weaker hypothesis. With it, [[tech.take-a-self-centralising-normal-subgroup]], [[tech.act-on-normal-subgroup-by-automorphisms]] and [[tech.pass-through-a-characteristic-subgroup]] (Steps 0 and 2).

**Where else.** [[grp.pgroups.unique-subgroup-of-order-p.proof-maximal-normal-abelian-subgroup]]; [[grp.pgroups.false-non-cyclic-has-normal-klein]]; [[grp.pgroups.two-groups-of-maximal-class-data]], whose first three families are the non-cyclic groups of the answer, except $D_4$.

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.16 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 16.** (a) Let $F$ be a field and let $G$ be a finite group of non-zero elements of $F$ under multiplication, of order $p^n$. Prove that $G$ is cyclic, using about $F$ only that a polynomial of degree $d$ with coefficients in $F$ has at most $d$ roots in $F$. (b) In the group $Q_{16} = \langle \zeta, j \rangle$ of quaternions, where $\zeta = (1 + i)/\sqrt 2$, how many solutions has $q^4 = 1$? How many has $q^2 = 1$? Which step of (a) is not available for the quaternions?

<details>
<summary>Solution</summary>

(a) If $n = 0$ there is nothing to prove. Let $n \ge 1$. The group $G$ is abelian, because multiplication in a field is commutative. The polynomial $t^p - 1$ has at most $p$ roots in $F$, so $G$ has at most $p$ elements with $g^p = 1$, hence at most $p - 1$ elements of order $p$ and at most one subgroup of order $p$. It has one ([[grp.actions.cauchy]]). By [[grp.pgroups.abelian-unique-subgroup-of-order-p]], $G$ is cyclic.

(Proof B of that theorem can be run directly: $t^{p^k} - 1$ has at most $p^k$ roots, so fewer than $p^n$ elements of $G$ satisfy $g^{p^{n-1}} = 1$.)

(b) The solutions of $q^4 = 1$ in $Q_{16}$ are its elements of order $1$, $2$ or $4$: these are $1$, $-1$, $\pm i = \zeta^{\pm 2}$, and the eight elements $\zeta^a j$, which have square $-1$. That is $12$ solutions, more than the degree $4$. The solutions of $q^2 = 1$ are $1$ and $-1$ only.

The root bound used in the direct argument is unavailable over the quaternions. The first argument also uses commutativity of the ambient multiplicative group. Its proof divides the polynomial by $t - c$ for a root $c$ and substitutes another root into the factorisation, and substituting is compatible with multiplication only when the element substituted commutes with the coefficients. For $t^2 - 1 = (t - 1)(t + 1)$ the coefficients $\pm 1$ commute with every quaternion, so the bound survives and $-1$ is the only involution. For $t^4 - 1 = (t - 1)(t + 1)(t^2 + 1)$ the same reasoning shows only that a root other than $\pm 1$ satisfies $q^2 = -1$, and that equation has infinitely many solutions among the quaternions: every $bi + cj + dk$ with $b^2 + c^2 + d^2 = 1$. So the finite $2$-subgroups of the non-zero quaternions have one involution and need not be abelian, which is exactly the situation of the main theorem.

**Techniques.** [[tech.count-elements-by-order]]: the number of solutions of $g^p = 1$ bounds the number of subgroups of order $p$. In (b), [[tech.drop-a-hypothesis]]: commutativity of the field is removed and the witness is $Q_{16}$.

**Where else.** [[grp.abelian.finite-subgroup-of-field-cyclic]], where the group need not have prime power order; [[grp.foundations.cyclic-by-counting]]; [[grp.abelian.false-finite-subgroup-of-division-ring-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.pgroups.unique-subgroup-of-order-p.17 form=compute marking=rule level=2 check=attacked -->
**Exercise 17.** Let $n \ge 3$. Find the conjugacy classes of $Q_{2^n}$: how many are there, and of what sizes? Find the quotient of $Q_{2^n}$ by its derived subgroup.

<details>
<summary>Solution</summary>

**Answer.** There are $2^{n-2} + 3$ classes: two of size $1$, namely $\lbrace e \rbrace$ and $\lbrace z \rbrace$; $2^{n-2} - 1$ of size $2$, the sets $\lbrace x^a, x^{-a} \rbrace$ with $x^a \ne x^{-a}$; and two of size $2^{n-2}$, namely the $x^c y$ with $c$ even and the $x^c y$ with $c$ odd. The quotient by the derived subgroup $\langle x^2 \rangle$ is $V_4$.

Write $N = 2^{n-1}$. Recall from the proof of the theorem on generalised quaternion groups that an element outside $X$ conjugates $x^a$ to $x^{-a}$, and that $x^b (x^c y) x^{-b} = x^{c + 2b} y$.

*Classes inside $X$.* Powers of $x$ fix $x^a$ under conjugation and outside elements send it to $x^{-a}$. So the class of $x^a$ is $\lbrace x^a, x^{-a} \rbrace$. It has one element exactly when $2a \equiv 0 \pmod N$, that is for $e$ and $z$. The other $N - 2$ elements of $X$ form $(N - 2)/2 = 2^{n-2} - 1$ classes of size $2$.

*Classes outside $X$.* Conjugating $x^c y$ by $x^b$ gives $x^{c + 2b} y$. Conjugating by $y$ gives $y x^c = x^{-c} y$, and then by $x^b$ gives $x^{-c + 2b} y$. All of these have an exponent of the same parity as $c$, and $x^{c + 2b} y$ runs through all $N/2$ elements $x^{c'} y$ with $c' \equiv c \pmod 2$. So there are two classes outside $X$, each of size $N/2 = 2^{n-2}$.

*Check.* $1 + 1 + 2\,(2^{n-2} - 1) + 2 \cdot 2^{n-2} = 2^n$. For $n = 3$ this gives the five classes $\lbrace 1 \rbrace, \lbrace -1 \rbrace, \lbrace \pm i \rbrace, \lbrace \pm j \rbrace, \lbrace \pm k \rbrace$ of $Q_8$, and for $n = 4$ it gives $7$ classes.

*The quotient by the derived subgroup.* The derived subgroup is $\langle x^2 \rangle$, of index $4$ ([[grp.pgroups.two-groups-of-maximal-class-data]]; for a direct argument, $y x y^{-1} x^{-1} = x^{-2}$ is a commutator, $\langle x^2 \rangle$ is normal, and the quotient by it has order $4$, so it is abelian). In the quotient the images of $x$ and $y$ have square the identity, because $x^2$ and $y^2 = z = (x^2)^{N/4}$ lie in $\langle x^2 \rangle$; neither image is the identity, because $x \notin \langle x^2 \rangle$ and $y \notin X$; and they are different, because $y \notin X$. So the quotient has two involutions and is $V_4$.

**Techniques.** [[tech.rewrite-to-a-normal-form]]: conjugates are computed on the forms $x^a$ and $x^c y$.

**Where else.** [[x.grp.pgroups.cyclic-maximal-subgroup.17]], where the class numbers of the four families are found; [[grp.pgroups.class-number-congruence]]; [[grp.nilpotent.dihedral-nilpotent]], since the dihedral group of the same order has the same class sizes.

</details>

## Techniques in this lesson

**[[tech.take-a-self-centralising-normal-subgroup]]: choose a normal abelian subgroup $A$ that is maximal; then $C_G(A) = A$ and $G/A$ embeds in $\operatorname{Aut}(A)$.** This is the frame of Proof A of the main theorem and of Exercises 9 and 15. Where else: [[grp.pgroups.maximal-normal-abelian-self-centralising]]; [[grp.pgroups.normal-abelian-subgroup-bound]]; [[grp.nilpotent.fitting-self-centralising]].

**[[tech.act-on-normal-subgroup-by-automorphisms]]: what is known about $\operatorname{Aut}(A)$ limits how the rest of the group acts on $A$.** Used in Steps 3 to 5 of Proof A: the image of $G$ in the units modulo $2^m$ has order at most $2$. Used again in Exercises 9 and 15. Where else: [[grp.homs.n-over-c]]; [[grp.pgroups.normal-of-order-p-central]]; [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]].

**[[tech.take-an-outside-element-and-find-its-relations]] and [[tech.change-the-presentation]].** In Step 5 of Proof A an element $g$ outside $A$ has its action and its square pinned down, and is then replaced by $x^c g$ to make the square trivial; in the proof of the theorem on the generalised quaternion groups a subgroup is recognised from a new pair $(x^d, x^c y)$. Where else: [[grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup]]; [[grp.pgroups.order-p-cubed.proof-case-p-equals-2-by-an-element-of-order-4]]; [[grp.classification.order-2p]].

**[[tech.study-the-nth-power-map]]: in an abelian group $a \mapsto a^p$ is a homomorphism; look at its kernel and its image.** Used in Proofs A and B of the theorem on abelian groups. Where else: [[grp.abelian.unique-subgroup-of-order-p-cyclic.proof-through-p-th-powers]]; [[grp.pgroups.omega-and-p-th-powers]]; [[grp.pgroups.p-th-power-map-class-two]], where it is a homomorphism for odd $p$ in a group that is not abelian.

**[[tech.count-elements-by-order]]: count the solutions of $g^d = e$, or the elements of each order.** Used in Proof B of the theorem on abelian groups, in the examples, and in Exercises 1 and 16. Where else: [[grp.pgroups.counting-elements-of-order-p]]; [[grp.foundations.cyclic-by-counting]]; [[grp.pgroups.two-groups-of-maximal-class-data]].

**[[tech.induct-through-the-centre]] and [[tech.lift-from-a-quotient]].** The proof for odd $p$ divides by a central subgroup of order $p$, applies the induction hypothesis to the quotient and pulls a normal subgroup back. Where else: [[grp.pgroups.subgroups-of-every-order]]; [[grp.pgroups.normalisers-grow]]; [[grp.homs.correspondence]].

**[[tech.pass-through-a-characteristic-subgroup]]: a subgroup of a normal subgroup that is defined without choices is normal in the whole group.** Used in the proof for odd $p$ (the solutions of $g^p = e$ in $E$), in Exercise 6(c) and in Steps 0 and 2 of Exercise 15; Exercise 8 is a failed use of it. Where else: [[grp.homs.characteristic-in-normal]]; [[grp.pgroups.omega-and-p-th-powers]]; [[grp.pgroups.frattini-of-p-group]].

**[[tech.multiply-by-a-normal-subgroup]]: a central (or normal) subgroup times any subgroup is a subgroup.** Used in the proof that (c) implies (a): a central subgroup of order $p$ times another subgroup of order $p$ is $C_p \times C_p$. Where else: [[grp.cosets.product-is-subgroup]]; [[grp.pgroups.normalisers-grow]]; [[x.grp.extensions.all-sylow-cyclic.14]].

**[[tech.rewrite-to-a-normal-form]].** Used in the proof of the theorem on the generalised quaternion groups and in Exercises 2 and 17. Where else: [[grp.pgroups.cyclic-index-p-normal-form]]; [[grp.pgroups.heisenberg-recognition]].

**[[tech.realise-inside-a-concrete-group]].** The generalised quaternion groups are found inside the quaternions (the example) and inside $SL_2(\mathbb{F}_p)$ (Exercise 13). Where else: [[grp.zoo.q8]]; [[grp.zoo.sl2-f3]].

**[[tech.distinguish-by-an-invariant]].** Used in Exercise 6(b). Where else: [[grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre]]; [[grp.pgroups.order-16-invariants]].

**[[tech.search-the-small-groups-first]].** Used in Exercises 3 and 7: $Q_8$, $D_4$ and $D_8$ are the witnesses. Where else: [[grp.pgroups.false-all-proper-subgroups-cyclic]]; [[grp.zoo.counterexamples]].

**[[tech.average-over-the-group]].** Used in Exercise 12. Where else: [[grp.extensions.maschke]].

**[[tech.classify-matrices-by-canonical-form]] and [[tech.tabulate-and-guess]].** Used in Exercise 13. Where else: [[grp.linear.order-of-gl]]; [[x.grp.pgroups.cyclic-maximal-subgroup.13]].

**[[tech.rule-out-a-complement-by-element-orders]].** Used in Exercise 10(b). Where else: [[grp.pgroups.false-cyclic-index-p-always-splits]]; [[grp.pgroups.false-q8-is-split]].

**[[tech.ask-what-the-proof-used]] and [[tech.drop-a-hypothesis]].** Exercise 15 reruns Proof A with a weaker hypothesis; Exercise 16(b) and the false statements drop commutativity, the prime power order and the oddness of $p$ in turn. Where else: [[grp.pgroups.false-non-cyclic-has-normal-klein]]; [[grp.abelian.false-finite-subgroup-of-division-ring-cyclic]].

Exercises 4, 5, 11 and 14 use none of these techniques; each says so in its solution.

## Connections

- **What the lesson uses.** The main theorem rests on four things. The abelian case ([[grp.abelian.unique-subgroup-of-order-p-cyclic]], proved again here). A normal abelian subgroup that is its own centraliser ([[grp.pgroups.maximal-normal-abelian-self-centralising]]), which turns the question into one about a subgroup of the automorphism group of a cyclic group ([[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]]). The classification of the $p$-groups with a cyclic subgroup of index $p$, with the numbers of involutions of the four families of $2$-groups ([[grp.pgroups.cyclic-maximal-subgroup]], [[grp.pgroups.two-groups-of-maximal-class-data]], [[grp.pgroups.modular-group-properties]]). And the units modulo $2^m$ ([[grp.pgroups.units-mod-prime-power]]). The proof for odd $p$ uses instead the non-abelian groups of order $p^3$ ([[grp.pgroups.omega-of-order-p-cubed]]) and normal subgroups of every order inside a normal subgroup ([[grp.pgroups.normal-subgroups-around-a-normal-subgroup]]).
- **What it generalises.** For abelian groups the theorem is the cyclicity criterion [[grp.abelian.unique-subgroup-of-order-p-cyclic]]; the generalised quaternion groups are what commutativity was excluding. For groups of order $p^2$ it is part 3 of [[grp.pgroups.subgroups-of-order-p-squared-group]].
- **What uses it.** The identification of $Q_{16}$ in the list of small groups ([[lesson.grp.classification.list-up-to-15]]); the groups all of whose Sylow subgroups are cyclic, where for odd order "every abelian subgroup is cyclic" is enough ([[grp.extensions.all-sylow-cyclic]], [[grp.extensions.false-every-abelian-subgroup-cyclic-suffices]]); the Sylow $2$-subgroups of $SL_2(\mathbb{F}_p)$ (Exercise 13) and, by Exercise 12, of any finite group acting linearly with no fixed non-zero vectors. The generalised quaternion groups are the dicyclic groups of $2$-power order ([[grp.zoo.dicn]], [[grp.zoo.generalised-quaternion-groups]]).
- **What it is easily confused with.** One involution does not make a $2$-group cyclic ([[grp.pgroups.false-unique-involution-cyclic]]), and the exception is not $Q_8$ alone ([[grp.pgroups.false-unique-involution-q8-or-cyclic]]). "No subgroup $C_p \times C_p$" and "no normal subgroup $C_p \times C_p$" are the same for odd $p$, by the theorem on odd $p$, and different for $p = 2$ ([[grp.pgroups.false-non-cyclic-has-normal-klein]], Exercise 15). The theorem is about groups of prime power order; one subgroup of each prime order in a group of composite order says something only about its Sylow subgroups ([[grp.pgroups.false-unique-subgroups-of-prime-order-cyclic]]). A cyclic centre is weaker than one subgroup of order $p$ (Exercise 3). One subgroup of *index* $p$ is a different condition, and it does force a $p$-group to be cyclic ([[grp.pgroups.cyclic-iff-one-maximal]]).
- Outside group theory: the finite groups of non-zero elements of a field are cyclic, and those of the quaternions need not be ([[grp.abelian.finite-subgroup-of-field-cyclic]], the example on the quaternions, Exercise 16). No other connection outside group theory was looked for.

## Check record

**Attack, 10 December 2026.** The mathematical review re-derived the maximal normal abelian subgroup argument, the odd-prime induction, and the quaternion subgroup and quotient counts. [SageMath checks](../../audit/cas/sage/pgroups-12.py) independently enumerate the small groups with one subgroup of prime order or no normal Klein subgroup, and test the Sylow subgroups of special linear groups over finite fields of odd order.

**Script.** `checks/unique_subgroup_of_order_p.py` is plain Python and runs in under ten seconds. It builds groups from the product rule of the normal-form theorem of the lesson before this one, $(a, b) = x^a y^b$, and as direct products, semidirect products, matrix groups over $\mathbb{F}_3$, $\mathbb{F}_5$, $\mathbb{F}_7$ and a group of quaternions with coordinates in $\mathbb{Q}(\sqrt 2)$. It lists **all** subgroups of each group by adjoining elements one at a time. Its test set is: all $5$ groups of order $8$, $14$ pairwise non-isomorphic groups of order $16$, all $5$ groups of order $27$, the groups of order $2$, $3$, $4$, $5$, $9$, $25$, eight groups of order $81$, ten of order $32$ and the four families of order $64$. A line of its output starting `ok` names a unit whose concrete claims were asserted; a line starting `instances` names a general statement that was only tested on the groups listed.

Units marked `script`, and what is asserted:

- the pair: the numbers of involutions of the five groups of order $8$, the subgroups of $C_8$ and $Q_8$, and which of the five have a Klein subgroup or a non-cyclic abelian subgroup;
- the examples on $Q_8$ and $Q_{16}$, on $SD_{16}$ and $M_{16}$, and on order $27$: every subgroup, count, order and normality statement in them;
- the four false statements: the witnesses $Q_8$, $Q_{16}$, $D_8$, $SD_{16}$, $D_4$ and the dicyclic group of order $12$, with the counts stated; that only $C_{16}$ and $Q_{16}$ among the $14$ groups of order $16$ built have one involution;
- Exercises 1, 2, 6, 7 and 8: the stated answers; Exercise 3: the witnesses, and parts (b) and (d) on the groups of order at most $27$; Exercise 5: the two groups attaining the bound, and the bound on the groups of order at most $27$; Exercise 12: the identity for the sums in the Klein subgroups of $GL_2(\mathbb{F}_5)$ and the instance $Q_8 \le SL_2(\mathbb{F}_3)$; Exercise 13: for $p = 3, 5, 7$ the order, the single involution, the matrices $a, b$ with the stated $\alpha, \beta$, and a Sylow $2$-subgroup with quaternion data of order $8$, $8$, $16$; Exercise 16(b): the $12$ and $2$ solutions.

Units without a `script` mark:

- all six theorems and all eight proofs. They are general statements and arguments. The script tests them as instances: the theorem on abelian groups on $33$ abelian groups of order up to $125$; the lemma on all $217$ admissible data $(r, s)$ at orders $4$ to $125$; the main theorem and the four equivalences on the test set; the theorem for odd $p$ on $13$ non-cyclic groups of order $9$, $25$, $27$, $81$; the theorem on the generalised quaternion groups, all five parts, for $n = 3, 4, 5, 6$; and for Proof A the facts about units modulo $2^m$ for $3 \le m \le 8$ and the existence of the correcting exponent $c$;
- the example on the quaternions (its general part is an argument; the script builds the groups for $n = 3$ and $n = 4$ only);
- Exercises 4 and 9 (nothing to compute), and Exercises 10, 11, 14, 15 and 17 (general statements, tested as instances: 10, 11 and 14 on the test set, 15 on the $2$-groups of the test set and on every group of order $16$, $32$, $64$ with a cyclic subgroup of index $2$, and 17 for $n = 3, 4, 5, 6$).

The script cannot check completeness of a list of groups of a given order. Where the lesson says "the $14$ groups of order $16$" or "the five groups of order $27$", the script checks that the groups it builds are pairwise non-isomorphic, not that there are no others.

**Departures from the plan.**

- A lemma is added, `grp.pgroups.unique-subgroup-of-order-p-with-cyclic-maximal-subgroup`, with its proof. The plan had it as an exercise theme ("a group of order $2^n$ with a unique involution and an element of order $2^{n-1}$"); Proof A needs it, so it is a unit and not an exercise.
- The theorem `grp.pgroups.every-abelian-subgroup-cyclic` is stated for non-trivial groups, because the trivial group has no subgroup of order $p$ and satisfies the other conditions; a fourth condition (every subgroup of order $p^2$ is cyclic) is added.
- The theorem `grp.pgroups.generalised-quaternion-properties` has two parts more than the plan: the number of subgroups of each order, and the normal subgroups and quotients. The plan gave it no proof; one is added. For $n = 3$ the central quotient is $V_4$, which the plan's wording "dihedral of order $2^{n-1}$" covers only if $V_4$ counts as dihedral.
- Proof A does not show that $G/A$ "acts by inversion", as the plan's idea line has it. It shows that $G/A$ has order $2$ and applies the lemma to $G$; this avoids identifying $A$ inside a group known only up to isomorphism.
- A second proof of the theorem on abelian groups is added (`proof-count-the-solutions-of-x-to-the-p-to-the-k`), because the planned proof is the one already in the cluster on abelian groups.
- Exercise themes changed. "All groups of order $16$ with exactly three involutions" became "find five" (Exercise 6), since completeness needs the list of groups of order $16$, which is a later lesson. "Identify the Sylow $2$-subgroup of $SL_2(\mathbb{F}_p)$ for $p = 3, 5, 7$" is done for every odd $p$. The themes on quotients of $Q_{2^n}$ and on its subgroups are in the theorem, not in exercises; "not a semidirect product" is Exercise 10(b) for every group of the theorem. Exercises 4, 11, 15 and 17 are not in the plan.
- The plan's technique ids `tech.n-over-c`, `tech.quotient-by-a-central-subgroup`, `tech.characteristic-in-normal` and `tech.linearise-over-f-p` are not in the registry; registry ids for the same moves are used.
- Planned `assumes` not listed: `grp.pgroups.omega-and-p-th-powers` and `grp.pgroups.subgroups-of-every-order` (not needed), `grp.homs.characteristic-subgroup` (the theorem `grp.homs.characteristic-in-normal` is cited instead).

**What a checker should look at first.** Step 5 of Proof A (that a subgroup of order at least $4$ of the units modulo $2^m$ contains $1 + 2^{m-1}$, and the choice of $c$); parts 3 to 5 of the theorem on the generalised quaternion groups; the case of the proof for odd $p$ in which $E$ is abelian; and the solution of Exercise 15, which is long and is tested by the script only on groups of order at most $64$.
