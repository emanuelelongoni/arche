---
id: lesson.grp.actions.fixed-point-congruence
title: The fixed-point congruence for p-groups
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.action
    reason: Every statement is about an action; Proof B and Exercise 11 check the two axioms of an action for a quotient group acting on a set of fixed points.
  - id: grp.actions.two-forms-agree
    reason: The solutions of Exercises 2 and 5 build an action of a cyclic group from a homomorphism to a symmetric group, k -> g^k.
  - id: grp.actions.fixed-points
    reason: The whole lesson counts Fix_G(X), the set of points fixed by every element of G, and Exercise 10 the set Fix(g) of one element.
  - id: grp.actions.orbit-representatives
    reason: The orbit equation in Proof A and in the divisibility statement sums over a set R' of representatives of the orbits with more than one point.
  - id: grp.actions.orbits-partition
    reason: Proof B and the solutions of Exercises 1 and 4 add up orbit sizes, which needs the orbits to partition the set.
  - id: grp.actions.orbit-stabiliser
    reason: The divisibility statement reads orbit sizes as indices of stabilisers, which holds for any group; Proof A and Proof B then use that for a finite group these indices divide the order of the group.
  - id: grp.actions.orbit-equation
    reason: Proof A and the proof of the divisibility statement start from |X| = |Fix_G(X)| plus the sizes of the non-trivial orbits, written as indices of stabilisers, for any group acting on a finite set.
  - id: grp.actions.conjugation-action
    reason: The proof that a non-trivial normal subgroup of a p-group meets the centre, and Exercises 8 and 15, let a group act by conjugation and use that its fixed points are central elements.
  - id: grp.cosets.coset
    reason: The proof of the normaliser congruence lets H act on the left cosets of H and counts the fixed ones.
  - id: grp.cosets.coset-equality
    reason: The proof of the normaliser congruence and Exercise 9 use that aH = bH exactly when a^{-1}b lies in H, with a = g and b = hg.
  - id: grp.cosets.lagrange
    reason: Proof B uses it for the order of G/Z and the order of an element of the centre; the normaliser congruence counts the cosets of H inside N_G(H) as |N_G(H)|/|H|.
  - id: grp.cosets.normaliser
    reason: The normaliser congruence is stated with N_G(H), and its proof identifies the fixed cosets with the cosets of H inside N_G(H).
  - id: grp.cosets.centre
    reason: Proof B takes a subgroup of the centre; the proof on normal subgroups and Exercises 8 and 15 identify fixed points of conjugation with central elements.
  - id: grp.cosets.normal-subgroup
    reason: Proof B uses that a central subgroup is normal, so that G/Z is a group; Exercise 11 uses that a normal subgroup is carried to itself by conjugation.
  - id: grp.cosets.quotient-group
    reason: Proof B and Exercise 11 let the quotient group G/Z act on the points fixed by Z.
  - id: grp.foundations.order-of-element
    reason: Proof B and Exercise 15 use that the order of an element of a group of order p^n is a power of p; Exercises 2 and 5 use that g^k = e when the order of g divides k, so that k -> g^k is well defined on Z/NZ.
  - id: grp.permutations.order-from-cycle-type
    reason: Exercises 2 and 5 find the order of a permutation as the lcm of its cycle lengths, and Exercise 12 uses it to show that an element of order p in S_p is a p-cycle.
  - id: grp.homs.first-isomorphism
    reason: Exercise 16 uses that the image of a homomorphism from P has order dividing |P|.
  - id: grp.foundations.order-of-power
    reason: Proof B and Exercise 15 pass from an element of order p^j to one of order p by taking its p^(j-1)-th power.
  - id: grp.pgroups.centre-nontrivial
    reason: Proof B needs a central element other than e in a non-trivial p-group; Exercise 15 uses the same fact.
  - id: grp.foundations.exponent-two-abelian
    reason: The remark after the solution of Exercise 15 uses that a group in which every square is e is abelian, to show that for p = 2 only abelian groups attain the largest count of subgroups of order 2.
techniques: [tech.count-fixed-points-mod-p, tech.orbit-sizes-divide-the-order, tech.interpret-the-fixed-points, tech.build-a-set-to-act-on, tech.act-on-subsets-of-fixed-size, tech.restrict-the-action-to-a-subgroup, tech.act-by-conjugation-on-elements, tech.act-by-conjugation-on-subgroups, tech.induct-through-the-centre, tech.work-in-a-quotient, tech.ask-what-the-proof-used]
connections:
  - from: grp.actions.fixed-point-congruence
    rel: uses
    to: grp.actions.orbit-equation
    reason: Proof A writes |X| as the number of fixed points plus the sizes of the non-trivial orbits and shows that p divides each of those sizes.
  - from: grp.actions.fixed-point-congruence
    rel: specialises
    to: grp.actions.fixed-points-divisibility
    reason: For a group of order p^n every orbit with more than one point has size a positive power of p, so the congruence is the divisibility statement with k = p.
  - from: grp.actions.p-subgroup-normaliser-congruence
    rel: uses
    to: grp.actions.fixed-point-congruence
    reason: Its proof lets the p-subgroup H act on the left cosets of H and counts the fixed cosets, which are the cosets of H inside N_G(H).
  - from: grp.pgroups.normalisers-grow
    rel: uses
    to: grp.actions.p-subgroup-normaliser-congruence
    reason: For a proper subgroup H of a p-group G the index [G:H] is a multiple of p, so [N_G(H):H] is a multiple of p and N_G(H) is larger than H.
  - from: grp.pgroups.normal-meets-centre
    rel: uses
    to: grp.actions.fixed-point-congruence
    reason: The proof given here lets G act on a normal subgroup N by conjugation; the fixed points are N ∩ Z(G), whose size is then a multiple of p and at least 1.
  - from: grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time
    rel: uses
    to: grp.pgroups.centre-nontrivial
    reason: Proof B needs a central subgroup of order p, and finds it inside the non-trivial centre.
  - from: grp.actions.fixed-point-congruence
    rel: contrasts-with
    to: grp.actions.orbit-counting
    reason: Orbit counting gives the exact number of orbits of any finite group from the fixed points of each element; the congruence gives only the number of points fixed by the whole group, only modulo p, and only for a group of prime power order.
checks:
  scripts: [checks/fixed_point_congruence.py]
  attack: {date: 2026-12-05, objections: 20, open: 0, note: "two rounds: round 1 read the whole lesson (1 error, 4 gaps, 3 unclear, 5 nits); round 2 examined the changed units, the Techniques section and the Check record (1 unclear, 6 nits); in round 1, 10 were accepted and fixed and 3 answered with a reason and a clarifying change; in round 2 all 7 were accepted and fixed; the units changed in round 2 (Proof B's comparison paragraph, Exercises 5, 9, 11, 12, 14 and 15) and the opening paragraph and Techniques section have not been re-examined by a third attacker"}
---

# The fixed-point congruence for p-groups

Throughout, $p$ is a prime. A *$p$-group* in this lesson is a finite group whose order is a power of $p$, possibly $p^0 = 1$. (That a finite group is a $p$-group exactly when every element has order a power of $p$ is proved in the lesson on Cauchy's theorem.) A group $G$ acts on a set $X$ on the left ([[grp.actions.action]]), and $\operatorname{Fix}_G(X)$ is the set of points fixed by every element of $G$ ([[grp.actions.fixed-points]]).

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-triangle-colourings-and-square-conjugation check=attacked,script -->
**Two actions of groups of prime power order.**

*Case 1: turning the colourings of a triangle.* Colour each corner of an equilateral triangle black or white. There are $2^3 = 8$ colourings. The group $C_3$ of rotations through multiples of a third of a turn acts on them: a rotation carries a colouring to the colouring it produces when the triangle is turned. Sort the colourings by the number of black corners:

| Black corners | Colourings | Orbit sizes |
|---|---|---|
| $0$ | $1$ | $1$ |
| $1$ | $3$ | $3$ |
| $2$ | $3$ | $3$ |
| $3$ | $1$ | $1$ |

A rotation keeps the number of black corners, and a third of a turn moves a single black corner to each of the three positions in turn, so the three colourings with one black corner form one orbit; likewise for one white corner. So $8 = 1 + 3 + 3 + 1$, and exactly $2$ colourings, all black and all white, are fixed by every rotation.

*Case 2: the symmetries of a square, conjugating one another.* Let $D_4 = \lbrace e, r, r^2, r^3, s, rs, r^2 s, r^3 s \rbrace$, with $r$ a quarter turn and $s$ a reflection, so that $s r s^{-1} = r^{-1}$. Let $D_4$ act on itself by conjugation, $g \cdot x = g x g^{-1}$. The orbits are the conjugacy classes:

$$\lbrace e \rbrace, \quad \lbrace r^2 \rbrace, \quad \lbrace r, r^3 \rbrace, \quad \lbrace s, r^2 s \rbrace, \quad \lbrace rs, r^3 s \rbrace .$$

For instance $r s r^{-1} = r (s r^{-1} s^{-1}) s = r \cdot r \cdot s = r^2 s$. So $8 = 1 + 1 + 2 + 2 + 2$, and exactly $2$ elements, $e$ and $r^2$, are fixed by every conjugation: they form the centre.

**Prompt.** In each case write down the order of the group, the number of points, the sizes of the orbits and the number of fixed points. What do the orbit sizes have in common with the order of the group? What does that force on the number of points minus the number of fixed points?

<details>
<summary>What the two cases share</summary>

In Case 1 the group has order $3$, there are $8$ points, the orbits have sizes $1, 1, 3, 3$ and $2$ points are fixed: $8 - 2 = 6$ is a multiple of $3$. In Case 2 the group has order $8 = 2^3$, there are $8$ points, the orbits have sizes $1, 1, 2, 2, 2$ and $2$ points are fixed: $8 - 2 = 6$ is a multiple of $2$.

In both, every orbit has size a power of the prime: an orbit size divides the order of the group, and the only divisors of $p^n$ are $1, p, \dots, p^n$. So an orbit is either a single fixed point or has size divisible by $p$. Taking away the fixed points leaves a sum of multiples of $p$: the number of fixed points is congruent to the number of points modulo $p$. Neither case says which points are fixed, or how many beyond their residue modulo $p$; the count fixes only the residue.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.fixed-point-congruence check=attacked -->
**Theorem (the fixed-point congruence).** Let $G$ be a group of order $p^n$, $n \ge 0$, acting on a finite set $X$. Then:

1. every orbit has size $p^t$ for some $t$ with $0 \le t \le n$, so an orbit with more than one point has size divisible by $p$;
2. $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$.

The hypotheses are used as follows: that $|G|$ is a power of a prime gives statement 1, and that $X$ is finite makes the count in statement 2 a count of finite sets.

<!-- unit: kind=theorem id=grp.actions.fixed-point-exists check=attacked -->
**Corollary (when a fixed point must exist).** Let $G$ be a group of order $p^n$ acting on a finite set $X$, and let $\rho$ be the remainder of $|X|$ on division by $p$, so $0 \le \rho \le p - 1$.

1. $G$ fixes at least $\rho$ points. In particular, if $p$ does not divide $|X|$, then $G$ fixes at least one point.
2. If $p$ divides $|X|$ and $G$ fixes at least one point, then $G$ fixes at least $p$ points.

<!-- unit: kind=theorem id=grp.actions.lucas-congruence check=attacked -->
**Proposition (a congruence for binomial coefficients).** Let $p$ be a prime and $a \ge b \ge 0$ integers. Then

$$\binom{pa}{pb} \equiv \binom{a}{b} \pmod p .$$

Consequently, for $k \ge 0$ and $m \ge 1$, $\binom{p^k m}{p^k} \equiv m \pmod p$; in particular this binomial coefficient is prime to $p$ when $m$ is.

<!-- unit: kind=theorem id=grp.actions.fixed-points-divisibility check=attacked -->
**Proposition (a divisibility for fixed points).** Let a group $G$ act on a finite set $X$ ($G$ need not be finite). Let $k$ be a positive integer that divides the index $[G : G_x]$ for every $x \in X$ with $[G : G_x] > 1$. Then

$$|\operatorname{Fix}_G(X)| \equiv |X| \pmod k .$$

In particular, if $k$ also divides $|X|$, then $k$ divides the number of fixed points. That number may be $0$.

The indices $[G : G_x]$ are finite because $[G : G_x] = |G \cdot x|$ by [[grp.actions.orbit-stabiliser]] and $X$ is finite; the indices greater than $1$ are the sizes of the orbits with more than one point.

<!-- unit: kind=theorem id=grp.actions.p-subgroup-normaliser-congruence check=attacked -->
**Proposition (the normaliser of a $p$-subgroup).** Let $G$ be a finite group and $H \le G$ a subgroup of order $p^m$, $m \ge 0$. Then

$$[N_G(H) : H] \equiv [G : H] \pmod p .$$

In particular, if $p$ divides $[G : H]$, then $p$ divides $[N_G(H) : H]$, and $N_G(H)$ is strictly larger than $H$.

## Proofs

<!-- unit: kind=proof id=grp.actions.fixed-points-divisibility.proof-orbit-equation of=grp.actions.fixed-points-divisibility check=attacked -->
**Proof of the divisibility statement.**

*Idea.* Write $|X|$ as the number of fixed points plus the sizes of the other orbits; by hypothesis $k$ divides each of those sizes.

Let $R'$ be a set of representatives of the orbits with more than one point ([[grp.actions.orbit-representatives]]). By the orbit equation ([[grp.actions.orbit-equation]]), which is stated for any group acting on a finite set,

$$|X| = |\operatorname{Fix}_G(X)| + \sum_{x \in R'} [G : G_x] ,$$

and each index in the sum is greater than $1$. Here $[G : G_x] = |G \cdot x|$ by [[grp.actions.orbit-stabiliser]], whose bijection $g G_x \mapsto g \cdot x$ between the left cosets of $G_x$ and the orbit needs no finiteness of $G$; so the indices are finite even when $G$ is infinite. By hypothesis $k$ divides each of them, so $k$ divides the sum, which is $|X| - |\operatorname{Fix}_G(X)|$. That is the congruence. If also $k$ divides $|X|$, then $k$ divides $|X| - (|X| - |\operatorname{Fix}_G(X)|) = |\operatorname{Fix}_G(X)|$. Nothing forces a fixed point: if every orbit has more than one point, the number of fixed points is $0$, which every $k$ divides. $\blacksquare$

*Uses.* [[grp.actions.orbit-equation]], [[grp.actions.orbit-stabiliser]] (the bijection between cosets and orbit, for any group), [[grp.actions.orbit-representatives]].
*Packaging.* Direct: a divisibility read off a sum.

<!-- unit: kind=proof id=grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p of=grp.actions.fixed-point-congruence check=attacked -->
**Proof A of the fixed-point congruence: every non-trivial orbit has size a multiple of $p$.**

*Idea.* Orbit sizes divide $p^n$, so they are powers of $p$; the orbits of size more than $1$ therefore contribute multiples of $p$ to $|X|$, and only the fixed points are left over.

*Statement 1.* Let $x \in X$. By [[grp.actions.orbit-stabiliser]], $|G \cdot x| = [G : G_x] = p^n / |G_x|$, which divides $p^n$. By uniqueness of factorisation into primes, the positive divisors of $p^n$ are $p^0, p^1, \dots, p^n$. So $|G \cdot x| = p^t$ with $0 \le t \le n$. If the orbit has more than one point then $t \ge 1$ and $p$ divides $p^t$.

*Statement 2.* By statement 1, $k = p$ divides every index $[G : G_x]$ that is greater than $1$. By the orbit equation ([[grp.actions.orbit-equation]]),

$$|X| - |\operatorname{Fix}_G(X)| = \sum_{x \in R'} [G : G_x] ,$$

where $R'$ is a set of representatives of the orbits with more than one point, and every term on the right is a multiple of $p$. So $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$.

$\blacksquare$

*Uses.* [[grp.actions.orbit-stabiliser]], [[grp.actions.orbit-equation]].
*Packaging.* Direct. Statement 2 is the case $k = p$ of [[grp.actions.fixed-points-divisibility]], and the argument above is the proof of that statement written out again with $p$ for $k$.

<!-- unit: kind=proof id=grp.actions.fixed-point-exists.proof-read-the-congruence of=grp.actions.fixed-point-exists check=attacked -->
**Proof of the corollary.**

*Idea.* A non-negative number congruent to $\rho$ is at least $\rho$; a positive multiple of $p$ is at least $p$.

Let $f = |\operatorname{Fix}_G(X)|$. By [[grp.actions.fixed-point-congruence]], $f \equiv |X| \equiv \rho \pmod p$. The non-negative integers congruent to $\rho$ modulo $p$ are $\rho, \rho + p, \rho + 2p, \dots$, so $f \ge \rho$; if $p$ does not divide $|X|$ then $\rho \ge 1$. If $p$ divides $|X|$ then $p$ divides $f$, and if moreover $f \ge 1$ then $f$ is a positive multiple of $p$, so $f \ge p$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.lucas-congruence.proof-rotate-the-columns of=grp.actions.lucas-congruence check=attacked -->
**Proof of the binomial congruence: rotate each column.**

*Idea.* Lay out $pa$ objects in $a$ columns of $p$ and let a cyclic group of order $p$ turn every column at once, moving each object one place down its column and the bottom one to the top. A set of $pb$ objects is fixed exactly when it is made of whole columns, and there are $\binom{a}{b}$ ways to choose $b$ columns.

Let $S = \lbrace 1, \dots, a \rbrace \times \mathbb{Z}/p\mathbb{Z}$, a set of $pa$ elements; call $\lbrace i \rbrace \times \mathbb{Z}/p\mathbb{Z}$ the $i$-th column, its $p$ elements being the places $c \in \mathbb{Z}/p\mathbb{Z}$ down that column. Let $C_p = \mathbb{Z}/p\mathbb{Z}$ act on $S$ by $t \cdot (i, c) = (i, c + t)$. It acts on the set $X$ of subsets of $S$ with $pb$ elements by $t \cdot A = \lbrace t \cdot s : s \in A \rbrace$, which again has $pb$ elements because $s \mapsto t \cdot s$ is a bijection of $S$; the axioms of an action hold elementwise. So $|X| = \binom{pa}{pb}$.

A subset $A$ is fixed by all of $C_p$ exactly when it is a union of orbits of $C_p$ on $S$: if $A$ is fixed and $s \in A$, the whole orbit of $s$ lies in $A$, and a union of orbits is carried to itself. The orbits of $C_p$ on $S$ are the $a$ columns, each with $p$ elements. A union of columns with $pb$ elements consists of exactly $b$ columns, so there are $\binom{a}{b}$ fixed subsets. By [[grp.actions.fixed-point-congruence]], applied to the group $C_p$ of order $p$, $\binom{pa}{pb} \equiv \binom{a}{b} \pmod p$.

For the consequence, apply this with $a = p^{k-1} m$ and $b = p^{k-1}$, then again, $k$ times in all:

$$\binom{p^k m}{p^k} \equiv \binom{p^{k-1} m}{p^{k-1}} \equiv \dots \equiv \binom{m}{1} = m \pmod p . \qquad \blacksquare$$

*Uses.* [[grp.actions.fixed-point-congruence]].
*Packaging.* Direct, then induction on $k$ for the consequence. Exercise 13 reaches the consequence in one step, with a group of order $p^k$ in place of $k$ steps with a group of order $p$; it lays the objects out in rows, which are the columns here turned on their side.

<!-- unit: kind=proof id=grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time of=grp.actions.fixed-point-congruence check=attacked -->
**Proof B of statement 2: peel off one factor of $p$ at a time.**

*Idea.* A central subgroup $Z$ of order $p$ has orbits of size $1$ or $p$, so the points it fixes are congruent in number to $|X|$. The whole group carries those points among themselves, every element of $Z$ fixes each of them, and $G/Z$, of order $p^{n-1}$, acts on them; induction finishes.

The proof is by induction on $n$, the claim for $n$ being: for every group of order $p^n$ and every action of it on a finite set $X$, $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$.

*Base, $n = 0$.* Then $G = \lbrace e \rbrace$, every point is fixed, and $\operatorname{Fix}_G(X) = X$.

*Step.* Let $n \ge 1$, let $|G| = p^n$, and assume the claim for groups of order $p^{n-1}$.

(i) *A central subgroup of order $p$.* By [[grp.pgroups.centre-nontrivial]] the centre $Z(G)$ contains an element $z_0 \ne e$. Its order divides $p^n$ by [[grp.cosets.lagrange]] and [[grp.foundations.order-of-element]], so it is $p^j$ with $j \ge 1$. The element $z = z_0^{p^{j-1}}$ has order $p^j / \gcd(p^j, p^{j-1}) = p$ by [[grp.foundations.order-of-power]], and it is central because it is a power of a central element. Let $Z = \langle z \rangle$, a subgroup of order $p$ all of whose elements are central. Since $g w g^{-1} = w$ for every $g \in G$ and $w \in Z$, the subgroup $Z$ is normal in $G$ ([[grp.cosets.normal-subgroup]]), so the cosets of $Z$ form the quotient group $G/Z$ ([[grp.cosets.quotient-group]]).

(ii) *The points fixed by $Z$.* Let $Z$ act on $X$ by the same rule. Each orbit of $Z$ has size dividing $p$ ([[grp.actions.orbit-stabiliser]]), so size $1$ or $p$. Let $Y = \operatorname{Fix}_Z(X)$, the union of the orbits of $Z$ of size $1$. The orbits partition $X$ ([[grp.actions.orbits-partition]]), so $|X| = |Y| + p \cdot (\text{number of orbits of } Z \text{ of size } p)$, and $|Y| \equiv |X| \pmod p$.

(iii) *$G$ carries $Y$ to itself.* Let $y \in Y$, $g \in G$ and $w \in Z$. Since $w$ is central, $w \cdot (g \cdot y) = (wg) \cdot y = (gw) \cdot y = g \cdot (w \cdot y) = g \cdot y$. So $g \cdot y \in Y$.

(iv) *$G/Z$ acts on $Y$.* Define $gZ \cdot y = g \cdot y$ for $y \in Y$. If $gZ = g'Z$ then $g' = g w$ for some $w \in Z$, and $g' \cdot y = g \cdot (w \cdot y) = g \cdot y$; so the rule is well defined. It lands in $Y$ by (iii). The two axioms of an action hold for $G/Z$ because they hold for $G$: $eZ \cdot y = e \cdot y = y$, and $(gZ)(hZ) \cdot y = ghZ \cdot y = (gh) \cdot y = g \cdot (h \cdot y) = gZ \cdot (hZ \cdot y)$. The group $G/Z$ has order $p^n / p = p^{n-1}$ by [[grp.cosets.lagrange]].

(v) *The same fixed points.* A point $y \in Y$ is fixed by every $gZ$ exactly when $g \cdot y = y$ for every $g \in G$. And every point fixed by $G$ is fixed by $Z \subseteq G$, so lies in $Y$. Hence $\operatorname{Fix}_{G/Z}(Y) = \operatorname{Fix}_G(X)$.

By the induction hypothesis applied to $G/Z$ acting on $Y$, $|\operatorname{Fix}_{G/Z}(Y)| \equiv |Y| \pmod p$. Combining with (ii) and (v), $|\operatorname{Fix}_G(X)| \equiv |Y| \equiv |X| \pmod p$. $\blacksquare$

*Uses.* [[grp.pgroups.centre-nontrivial]], [[grp.cosets.centre]], [[grp.foundations.order-of-element]], [[grp.foundations.order-of-power]], [[grp.cosets.lagrange]], [[grp.cosets.normal-subgroup]], [[grp.cosets.quotient-group]], [[grp.actions.orbit-stabiliser]] (only for a group of order $p$), [[grp.actions.orbits-partition]].
*Packaging.* Induction on $n$, the exponent of $|G|$, for all actions at once.

**Comparing the two proofs.** They make the same count. Proof A removes every non-trivial orbit at once and needs to know that every divisor of $p^n$ other than $1$ is a multiple of $p$. Proof B removes the non-trivial orbits of a subgroup of order $p$, where the only possible sizes are $1$ and $p$, and passes the rest of the work to a smaller group. So by the standard of this library they are one idea, not two.

They differ in what they need and in what they show. Proof A needs nothing about the structure of $G$, and it generalises at once: the divisibility statement [[grp.actions.fixed-points-divisibility]] is Proof A with any $k$ in place of $p$, and the group need not be a $p$-group. Proof B needs a central subgroup of order $p$, which comes from the non-trivial centre, itself proved by the same count applied to conjugation; and it shows a structural fact that Proof A hides: for a normal subgroup $N$, the points fixed by $G$ are the points of $\operatorname{Fix}_N(X)$ fixed by $G/N$. Read for what it uses, Proof B never needs $Z$ to be central, only normal. For a subgroup of order $p$ that gains nothing, since in a $p$-group a normal subgroup of order $p$ is central (Exercise 8). The gain comes with a larger normal subgroup: if the induction is made strong, so that the congruence is known for all smaller $p$-groups, any normal subgroup other than $\lbrace e \rbrace$ and $G$ will do in place of one of order $p$ (Exercise 11 makes this exact). That form generalises along any chain of normal subgroups, and it is the form in which fixed-point arguments are run one layer at a time.

<!-- unit: kind=proof id=grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets of=grp.actions.p-subgroup-normaliser-congruence check=attacked -->
**Proof of the normaliser congruence: count the cosets that $H$ fixes.**

*Idea.* Let $H$ act on its own left cosets by left multiplication. A coset $gH$ is fixed exactly when $g$ normalises $H$, so the fixed cosets are the cosets of $H$ inside $N_G(H)$, and the congruence counts them.

Let $X$ be the set of left cosets of $H$ in $G$, so $|X| = [G : H]$. Let $H$ act on $X$ by $h \cdot gH = hgH$: this is the action of $G$ on its left cosets of $H$, restricted to the subgroup $H$. The axioms hold because $e g H = gH$ and $(h h') g H = h (h' g H)$.

*Which cosets are fixed.* Let $g \in G$. The coset $gH$ is fixed by every $h \in H$ exactly when $hgH = gH$ for all $h \in H$. By [[grp.cosets.coset-equality]], $aH = bH$ exactly when $a^{-1} b \in H$; with $a = g$ and $b = hg$ this says $g^{-1} h g \in H$. (Reading the equation the other way round, with $a = hg$ and $b = g$, gives $g^{-1} h^{-1} g \in H$ instead; for all $h \in H$ at once the two conditions agree, because $h \mapsto h^{-1}$ is a bijection of $H$.) So $gH$ is fixed exactly when $g^{-1} h g \in H$ for all $h \in H$, that is when $g^{-1} H g \subseteq H$. The map $x \mapsto g^{-1} x g$ is injective, so $g^{-1} H g$ has $|H|$ elements; a subset of the finite set $H$ with $|H|$ elements is $H$ itself. So $gH$ is fixed exactly when $g^{-1} H g = H$, which is equivalent to $H = g H g^{-1}$, that is to $g \in N_G(H)$ ([[grp.cosets.normaliser]]).

*How many.* The fixed cosets are therefore the cosets $gH$ with $g \in N_G(H)$. Since $H \le N_G(H)$, these are the left cosets of $H$ in the group $N_G(H)$, and there are $[N_G(H) : H] = |N_G(H)| / |H|$ of them ([[grp.cosets.lagrange]]).

*The congruence.* $H$ has order $p^m$, so by [[grp.actions.fixed-point-congruence]], $[N_G(H) : H] = |\operatorname{Fix}_H(X)| \equiv |X| = [G : H] \pmod p$. If $p$ divides $[G : H]$, it divides $[N_G(H) : H]$, which is at least $1$ (the coset $H$ itself is fixed), hence at least $p \ge 2$; so $N_G(H) \ne H$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]], [[grp.cosets.coset]], [[grp.cosets.coset-equality]], [[grp.cosets.normaliser]], [[grp.cosets.lagrange]].
*Packaging.* Direct: interpret the fixed points, then count them modulo $p$.

<!-- unit: kind=proof id=grp.pgroups.normalisers-grow.proof-fixed-cosets of=grp.pgroups.normalisers-grow check=attacked -->
**Proof that a proper subgroup of a $p$-group is strictly smaller than its normaliser ([[grp.pgroups.normalisers-grow]]).**

*Idea.* In a $p$-group the index of a proper subgroup is a multiple of $p$, and the normaliser congruence turns that into a multiple of $p$ for $[N_G(H) : H]$.

Let $G$ have order $p^n$ and let $H$ be a subgroup with $H \ne G$. By [[grp.cosets.lagrange]], $|H| = p^m$ with $m < n$, so $[G : H] = p^{n - m}$ is a multiple of $p$. By [[grp.actions.p-subgroup-normaliser-congruence]], $p$ divides $[N_G(H) : H]$, which is at least $1$; so $[N_G(H) : H] \ge p$ and $N_G(H) \ne H$. $\blacksquare$

*Uses.* [[grp.actions.p-subgroup-normaliser-congruence]], [[grp.cosets.lagrange]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation of=grp.pgroups.normal-meets-centre check=attacked -->
**Proof that a non-trivial normal subgroup of a $p$-group meets the centre in more than $e$ ([[grp.pgroups.normal-meets-centre]]).**

*Idea.* Let the group act on the normal subgroup by conjugation. The fixed points are the elements of $N$ that are central, and the identity is one of them; the congruence then supplies at least $p - 1$ more.

Let $G$ have order $p^n$ and let $N \trianglelefteq G$ with $N \ne \lbrace e \rbrace$. For $g \in G$ and $x \in N$, $g x g^{-1} \in N$ because $N$ is normal ([[grp.cosets.normal-subgroup]]). So the conjugation action of $G$ on itself ([[grp.actions.conjugation-action]]) restricts to an action on the set $N$. An element $x \in N$ is fixed by it exactly when $g x g^{-1} = x$ for all $g \in G$, that is when $x \in Z(G)$ ([[grp.cosets.centre]]). So the set of fixed points is $N \cap Z(G)$.

By [[grp.cosets.lagrange]], $|N| = p^k$ with $k \ge 1$ since $N \ne \lbrace e \rbrace$. By [[grp.actions.fixed-point-congruence]], $|N \cap Z(G)| \equiv p^k \equiv 0 \pmod p$. Since $e \in N \cap Z(G)$, the number is at least $1$, so it is at least $p \ge 2$. $\blacksquare$

*Uses.* [[grp.actions.fixed-point-congruence]], [[grp.actions.conjugation-action]], [[grp.cosets.normal-subgroup]], [[grp.cosets.centre]], [[grp.cosets.lagrange]].
*Packaging.* Direct. With $N = G$ this is the statement that a non-trivial $p$-group has non-trivial centre, which [[grp.pgroups.centre-nontrivial.proof-class-equation]] proved from the class equation by the same count.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-normalisers-in-s4 check=attacked,script -->
**Example (normalisers of $p$-subgroups of $S_4$).** The table checks [[grp.actions.p-subgroup-normaliser-congruence]] on four subgroups $H$ of $S_4$, which has order $24 = 2^3 \cdot 3$.

| $H$ | $p$ | $[S_4 : H]$ | $N_{S_4}(H)$ | $[N_{S_4}(H) : H]$ |
|---|---|---|---|---|
| $\langle (1\,2) \rangle$ | $2$ | $12$ | $\lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ | $2$ |
| $\langle (1\,2\,3\,4) \rangle$ | $2$ | $6$ | a copy of $D_4$, order $8$ | $2$ |
| $\langle (1\,2\,3) \rangle$ | $3$ | $8$ | the permutations of $1, 2, 3$, order $6$ | $2$ |
| a copy of $D_4$ | $2$ | $3$ | the same copy of $D_4$ | $1$ |

In each row the two indices agree modulo $p$: $12 \equiv 2$ and $6 \equiv 2$ modulo $2$, $8 \equiv 2$ modulo $3$, $3 \equiv 1$ modulo $2$. In the first three rows $p$ divides $[S_4 : H]$ and the normaliser is strictly larger than $H$. In the last row $H$ has odd index and is its own normaliser: $S_4$ has exactly three subgroups of order $8$, the stabilisers of the three ways of splitting the four points into two pairs, and they are conjugate, so $[S_4 : N_{S_4}(H)] = 3$ by [[grp.actions.orbit-stabiliser]] and $N_{S_4}(H)$ has order $8$.

The normaliser in the third row: a permutation $g$ normalises $\langle (1\,2\,3) \rangle$ exactly when $g (1\,2\,3) g^{-1} = (g(1)\, g(2)\, g(3))$ is $(1\,2\,3)$ or $(1\,3\,2)$, which happens exactly when $g$ fixes $4$.

<!-- unit: kind=example id=grp.actions.eg-scalars-on-vectors check=attacked,script -->
**Example (a divisibility from a group that is not a $p$-group).** Let $q$ be a prime and let the multiplicative group $\mathbb{F}_q^\times$ of non-zero elements of the field $\mathbb{F}_q = \mathbb{Z}/q\mathbb{Z}$, of order $q - 1$, act on the set $\mathbb{F}_q^n$ of vectors of length $n$ by scaling, $c \cdot v = cv$. The zero vector is fixed. If $v \ne 0$, then $cv = v$ forces $c = 1$ (look at a non-zero entry of $v$ and cancel it), so the stabiliser of $v$ is trivial and its orbit has $q - 1$ elements. So $k = q - 1$ divides every index greater than $1$, and [[grp.actions.fixed-points-divisibility]] gives

$$q^n \equiv 1 \pmod{q - 1} .$$

For $q = 7$ and $n = 2$: $49 = 1 + 8 \times 6$, the $8$ being the number of lines through the origin in $\mathbb{F}_7^2$. Here $k = 6$ is not a prime power, and $\mathbb{F}_7^\times$ is not a $p$-group. The congruence itself is elementary ($q \equiv 1$ modulo $q - 1$); the example shows only that the divisibility statement asks for nothing about the group.

<!-- unit: kind=false-statement id=grp.actions.false-congruence-for-any-group check=attacked,script -->
**False: "if a prime $p$ divides $|G|$, then $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$ for every action of $G$ on a finite set."** (The hypothesis that $|G|$ is a power of $p$, weakened to $p$ dividing $|G|$.)

*Why it is tempting.* The proof seems to need only that $p$ divides the order of the group, since the orbit sizes divide it.

*Witness.* $S_3$ acting on the set with elements $1, 2, 3$, and $p = 2$. There are $3$ points, one orbit and no fixed point, and $3 \not\equiv 0 \pmod 2$.

*Where the argument fails.* At statement 1 of [[grp.actions.fixed-point-congruence]]: an orbit size divides $|G|$, but a divisor of $|G|$ greater than $1$ need not be divisible by $p$ unless $|G|$ is a power of $p$. Here the orbit has size $3$, a divisor of $6$ prime to $2$.

<!-- unit: kind=false-statement id=grp.actions.false-congruence-modulo-group-order check=attacked,script -->
**False: "if $|G| = p^n$, then $|\operatorname{Fix}_G(X)| \equiv |X|$ modulo $|G|$."**

*Why it is tempting.* Each non-trivial orbit has size a power of $p$, and one may forget that the power can be smaller than $p^n$.

*Witness.* $C_4 = \langle g \rangle$ acting on a set with two points, $g$ swapping them; $g^2$ then acts as the identity, so this is an action. There are $2$ points and no fixed point, and $2 \not\equiv 0 \pmod 4$. The same witness shows that "$p$ prime" cannot be weakened to "$p$ any integer": $C_4$ is a group of order $4^1$, and the congruence fails modulo $4$.

*Where the argument fails.* An orbit has size $[G : G_x]$, which equals $|G|$ only when the stabiliser is trivial. Here every stabiliser is $\langle g^2 \rangle$, of order $2$, and the orbit has size $2$. Only $p$, the smallest possible size of a non-trivial orbit, is sure to divide every such size.

<!-- unit: kind=false-statement id=grp.actions.false-elementwise-fixed-points-give-common-one check=attacked,script -->
**False: "if a $p$-group acts on a finite set and each of its elements fixes some point, then some point is fixed by all of them."**

*Why it is tempting.* By the theorem, each cyclic subgroup $\langle g \rangle$ fixes a number of points congruent to $|X|$, and the whole group fixes a number congruent to the same thing; it seems the common fixed points should exist whenever the separate ones do.

*Witness.* Let $V_4 = \lbrace e, a, b, c \rbrace$, with $a^2 = b^2 = c^2 = e$ and $ab = c$. It has three subgroups of order $2$, $\langle a \rangle$, $\langle b \rangle$ and $\langle c \rangle$, each with $2$ left cosets. Let $V_4$ act by left multiplication on the set $X$ of these $6$ cosets. The element $a$ fixes the two cosets of $\langle a \rangle$: $a x \langle a \rangle = x a \langle a \rangle = x \langle a \rangle$, using that $V_4$ is abelian. Likewise $b$ and $c$ each fix two cosets, and $e$ fixes all six. But $a$ swaps the two cosets of $\langle b \rangle$, and so on round, so each of the three pairs of cosets is an orbit of size $2$ and no point is fixed by all of $V_4$.

*Where the argument fails.* The congruence says $|\operatorname{Fix}(g)| \equiv |X| \equiv |\operatorname{Fix}_{V_4}(X)| \pmod 2$. Here $|X| = 6$, so all three numbers are even: $|\operatorname{Fix}(a)| = 2$ and $|\operatorname{Fix}_{V_4}(X)| = 0$ agree modulo $2$. A congruence says nothing about whether a number is $0$ or $2$. The congruence alone forces a fixed point only when $p$ does not divide $|X|$; when $p$ divides $|X|$, it forces more fixed points only once one is known (statement 2 of [[grp.actions.fixed-point-exists]]).

<!-- unit: kind=false-statement id=grp.actions.false-fixed-vector-over-any-field check=attacked,script -->
**False: "a group of order $p^n$ acting by invertible linear maps on a non-zero finite-dimensional vector space over any field fixes a non-zero vector."** (The field with $p$ elements, replaced by any field.)

*Why it is tempting.* Over $\mathbb{F}_p$ it is true (Exercise 7), and the statement mentions only the group and linearity.

*Witness.* The group $\lbrace 1, -1 \rbrace$ of order $2$ acting on the line $\mathbb{F}_3$ by multiplication. A fixed vector satisfies $-x = x$, so $2x = 0$ and $x = 0$, since $2$ is invertible in $\mathbb{F}_3$. The same group acting on $\mathbb{R}$ fixes only $0$ as well.

*Where the argument fails.* The proof over $\mathbb{F}_p$ uses that the space has $p^d$ elements, a multiple of the prime that divides the order of the group. Over $\mathbb{F}_3$ the space has $3$ elements, and the congruence modulo $2$ only says the number of fixed vectors is odd, which $1$ is. Over $\mathbb{R}$ the set is infinite and the congruence does not apply at all.

Dropping the hypothesis that $X$ is finite leaves nothing to state: the congruence compares sizes of finite sets.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.01 form=prove marking=judged level=1 check=attacked -->
**Exercise 1.** A group $G$ of order $p^n$ acts on a finite set $X$. Show that $p$ divides $|X|$ if and only if $p$ divides $|\operatorname{Fix}_G(X)|$, the number of points fixed by the whole group $G$ (that is, by all its elements at once).

<details>
<summary>Solution</summary>

Write $f = |\operatorname{Fix}_G(X)|$. The orbits partition $X$ ([[grp.actions.orbits-partition]]), so $|X| - f$ is the sum of the sizes of the orbits with more than one point. Each such size is $[G : G_x]$ for a point $x$ of the orbit ([[grp.actions.orbit-stabiliser]]); it divides $p^n$ and exceeds $1$, so it is $p^t$ with $t \ge 1$ and is a multiple of $p$. Hence $p$ divides $|X| - f$.

If $p$ divides $|X|$, then $p$ divides $|X| - (|X| - f) = f$. If $p$ divides $f$, then $p$ divides $(|X| - f) + f = |X|$. $\blacksquare$

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** [[grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation]], where $p$ divides $|X|$ and so divides the number of central elements of $N$; the lesson on Cauchy's theorem, where $p$ divides the number of tuples and so the number of fixed tuples ([[grp.actions.cauchy]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? Give a proof or a witness for each.

(a) Whenever a group of order $16$ acts on a set with $15$ elements, some point is fixed by the whole group.
(b) Whenever a group of order $16$ acts on a set with $15$ elements, at least three points are fixed by the whole group.
(c) Whenever a group of order $9$ acts on a set with $11$ elements, at least two points are fixed by the whole group.
(d) Whenever a group of order $8$ acts on a set with $6$ elements, some point is fixed by the whole group.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False.

The orbit sizes divide the order of the group ([[grp.actions.orbit-stabiliser]]), and the orbits partition the set.

(a) Every orbit has size $1, 2, 4, 8$ or $16$; the sizes other than $1$ are even and add up to $15 - f$, where $f$ is the number of fixed points. So $15 - f$ is even and $f$ is odd, in particular $f \ge 1$.

(b) $15 = 1 + 2 + 4 + 8$ allows exactly one fixed point, and it happens. Let $g = (1\,2)(3\,4\,5\,6)(7\,8\,9\,10\,11\,12\,13\,14)$ in $S_{15}$. Its order is $\operatorname{lcm}(2, 4, 8) = 8$ ([[grp.permutations.order-from-cycle-type]]), which divides $16$, so $g^{16} = e$ and $k \mapsto g^k$ is a well-defined homomorphism from $C_{16} = \mathbb{Z}/16\mathbb{Z}$ to $S_{15}$ ([[grp.foundations.order-of-element]]); by [[grp.actions.two-forms-agree]], $C_{16}$ acts on the $15$ points through it. The orbits are the supports of the three cycles and the single point $15$, so exactly one point is fixed.

(c) Every orbit has size $1, 3$ or $9$; the sizes other than $1$ are multiples of $3$, so $f \equiv 11 \equiv 2 \pmod 3$. A non-negative integer congruent to $2$ modulo $3$ is at least $2$.

(d) $6 = 2 + 4$, and it happens. Let $g = (1\,2)(3\,4\,5\,6)$ in $S_6$, of order $\operatorname{lcm}(2, 4) = 4$, which divides $8$. Then, as in (b), $C_8$ acts on the six points through $k \mapsto g^k$, with orbits of sizes $2$ and $4$ and no fixed point. Here $6$ is even, so the residue of $6$ modulo $2$ is $0$ and nothing forces a fixed point.

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[x.grp.actions.orbit-stabiliser.04]], the same question for a group of order $15$, which is not a $p$-group; [[x.grp.actions.fixed-point-congruence.05]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Colour each corner of a square black or white, giving $16$ colourings. Let the rotation group $C_4 = \langle r \rangle$, and then the full symmetry group $D_4$, act on the colourings. For each group, list the orbit sizes and the colourings fixed by the whole group, and compare $16$ with the number of fixed colourings.

<details>
<summary>Solution</summary>

**Answer.** For both groups the orbit sizes are $1, 1, 2, 4, 4, 4$, and the fixed colourings are all white and all black. $16 - 2 = 14$ is even.

*Under $C_4$.* Sort by the number of black corners. None or four: one colouring each, fixed. One black corner: the quarter turn moves it round all four corners, an orbit of $4$. Three black corners (one white): likewise an orbit of $4$. Two black corners: there are $\binom{4}{2} = 6$ colourings; the four with two adjacent black corners form one orbit under the quarter turn, and the two with opposite black corners form an orbit of $2$, since $r$ swaps them and $r^2$ fixes each. So $16 = 1 + 1 + 4 + 4 + 4 + 2$.

*Under $D_4$.* Every orbit of $D_4$ is a union of orbits of $C_4$ and is made of colourings with the same number of black corners. The two classes with two black corners stay apart, because a symmetry of the square carries adjacent corners to adjacent corners. So the orbits are the same six sets.

In both cases $16 \equiv 2 \pmod 2$, as [[grp.actions.fixed-point-congruence]] requires for groups of order $4$ and $8$. The single element $r^2$ fixes the $4$ colourings in which opposite corners match, and the reflection in a diagonal fixes the $8$ colourings in which the two corners off that diagonal match; both numbers are even too.

**Techniques.** None from the registry. The orbits are found by listing, and the congruence is then checked against them.

**Where else.** [[grp.actions.orbit-counting]] counts these orbits ($6$ of them) from the fixed colourings of each element; [[grp.actions.pair-triangle-colourings-and-square-conjugation]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing step, with its reason, in this proof.

> *Claim.* A group $G$ of order $p^n$ acting on a finite set $X$ whose size is not a multiple of $p$ fixes some point.
> *Proof.* The orbits partition $X$, so $|X|$ is the sum of the orbit sizes. $\underline{\qquad\qquad}$ If no point were fixed, every orbit would have more than one point, so $|X|$ would be a sum of multiples of $p$, hence a multiple of $p$. That contradicts the hypothesis, so some point is fixed.

<details>
<summary>Solution</summary>

**Answer.** *Each orbit with more than one point has size divisible by $p$.* Reason: the orbit of $x$ has size $[G : G_x] = p^n / |G_x|$ by [[grp.actions.orbit-stabiliser]], a divisor of $p^n$; the divisors of $p^n$ are $1, p, \dots, p^n$, and a size greater than $1$ is one of $p, \dots, p^n$, all multiples of $p$.

Without this step the next sentence has no warrant: "a sum of multiples of $p$" is exactly what it supplies.

**Techniques.** [[tech.orbit-sizes-divide-the-order]]: the missing step writes $|X|$ as a sum of divisors of $p^n$ and notes which of those divisors are multiples of $p$. (The claim being proved is itself the case $p \nmid |X|$ of [[tech.count-fixed-points-mod-p]], so that move is the conclusion here, not a tool.)

**Where else.** The same step is statement 1 of [[grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p]] and the step "each term is a power $p^t$ with $t \ge 1$" of [[grp.pgroups.centre-nontrivial.proof-class-equation]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.05 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 5.** A group of order $27$ acts on a set with $10$ elements. Which numbers can occur as the number of points fixed by the whole group? For each that can occur, give an action that realises it.

<details>
<summary>Solution</summary>

**Answer.** Exactly $1$, $4$, $7$ and $10$.

*Nothing else.* The fixed count $f$ satisfies $f \equiv 10 \equiv 1 \pmod 3$ by [[grp.actions.fixed-point-congruence]], and $0 \le f \le 10$. The integers in that range congruent to $1$ modulo $3$ are $1, 4, 7, 10$.

*Each occurs.* Let $C_{27} = \mathbb{Z}/27\mathbb{Z}$ act on the points $1, \dots, 10$ through $k \mapsto g^k$ for a permutation $g$ whose order divides $27$; then $g^{27} = e$, so this is a well-defined homomorphism to $S_{10}$ ([[grp.foundations.order-of-element]]), hence an action ([[grp.actions.two-forms-agree]]), and its orbits are the cycles of $g$ (with fixed points of $g$ as orbits of size $1$).

- $g = e$: all $10$ points are fixed.
- $g = (1\,2\,3)$, of order $3$: $7$ points are fixed.
- $g = (1\,2\,3)(4\,5\,6)$, of order $\operatorname{lcm}(3, 3) = 3$ ([[grp.permutations.order-from-cycle-type]]): $4$ points are fixed.
- $g = (1\,2\,3\,4\,5\,6\,7\,8\,9)$, of order $9$: $1$ point, the point $10$, is fixed. (So is $g = (1\,2\,3)(4\,5\,6)(7\,8\,9)$.)

*Any group of order $27$.* The cyclic group was used because one permutation describes each of its actions; the answer is the same whichever group of order $27$ is meant. Let $G$ have order $27$. It has a subgroup $K$ of order $3$ inside its centre, found as in step (i) of Proof B. It has a subgroup $M$ of order $9$: if some element has order $9$ or $27$, a power of it has order $9$ ([[grp.foundations.order-of-power]]) and generates one; otherwise every element other than $e$ has order $3$, and for $g \notin K$ the subgroups $\langle g \rangle$ and $K$ meet only in $e$ (a proper subgroup of a group of order $3$ is trivial), so the products $g^i w$ with $0 \le i \le 2$ and $w \in K$ are nine distinct elements, and they form a subgroup because the elements of $K$ commute with $g$. Now $G$ acts by left multiplication on the left cosets of a proper subgroup $L$ with no fixed coset: if $hgL = gL$ for every $h \in G$, then $g^{-1} h g \in L$ for every $h$ ([[grp.cosets.coset-equality]]), and these are $27$ distinct elements, since $h \mapsto g^{-1} h g$ is injective, while $L$ has at most $9$. The $9$ cosets of $K$ together with one point fixed by everything give $1$ fixed point; the $3$ cosets of $M$ with $7$ fixed points added give $7$; two disjoint copies of the $3$ cosets of $M$ with $4$ fixed points added give $4$; and the trivial action gives $10$.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** [[x.grp.actions.orbit-stabiliser.06]], building an action with prescribed orbit sizes; [[x.grp.actions.fixed-point-congruence.02]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $p$ be a prime and $a$ a positive integer. Prove that $a^p \equiv a \pmod p$, by finding a group of order $p$ and a set of $a^p$ elements on which it acts with exactly $a$ fixed points.

<details>
<summary>Solution</summary>

Let $A$ be an alphabet of $a$ letters and let $X$ be the set of strings $w = (w_1, \dots, w_p)$ of length $p$ with entries in $A$; $|X| = a^p$. Let $C_p = \mathbb{Z}/p\mathbb{Z}$ act on $X$ by cyclic shift: for $k \in \mathbb{Z}/p\mathbb{Z}$, $(k \cdot w)_i = w_{i - k}$, indices read modulo $p$. This is an action: $0$ shifts by nothing, and shifting by $l$ and then by $k$ is shifting by $k + l$.

*Fixed strings.* A string fixed by the whole group is in particular fixed by $1$, so $w_i = w_{i-1}$ for every $i$, and all its entries are equal. Conversely a constant string is fixed by every shift. So there are exactly $a$ fixed strings, one for each letter.

$C_p$ has order $p^1$, so by [[grp.actions.fixed-point-congruence]], $a \equiv a^p \pmod p$. $\blacksquare$

Along the way: a non-constant string has an orbit of exactly $p$ strings, so the non-constant strings fall into $(a^p - a)/p$ classes under rotation, the number of necklaces of $p$ beads with $a$ colours that are not all one colour.

**Techniques.** [[tech.build-a-set-to-act-on]], [[tech.count-fixed-points-mod-p]].

**Where else.** The same set, with the letters replaced by elements of a group and the strings restricted to those whose product is $e$, proves [[grp.actions.cauchy]] in the lesson on Cauchy's theorem; the case of two colours is Case 1 of [[grp.actions.pair-triangle-colourings-and-square-conjugation]] with $p = 3$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.07 form=prove marking=judged level=2 check=attacked -->
**Exercise 7.** Let $P$ be a subgroup of $GL_n(\mathbb{F}_p)$, the invertible $n \times n$ matrices over the field with $p$ elements, and suppose $|P|$ is a power of $p$. Here $n \ge 1$.

(a) Show that some non-zero vector $v \in \mathbb{F}_p^n$ satisfies $Av = v$ for every $A \in P$.
(b) Show that the set of such vectors (with $0$) is a subspace whose number of elements is consistent with your argument in (a).
(c) Show by an example that (a) can fail if $|P|$ is not a power of $p$.

<details>
<summary>Solution</summary>

(a) Let $P$ act on $X = \mathbb{F}_p^n$ by $A \cdot v = Av$; this is an action because $Iv = v$ and $(AB)v = A(Bv)$. Then $|X| = p^n$ with $n \ge 1$, so by [[grp.actions.fixed-point-congruence]] the number of vectors fixed by all of $P$ is a multiple of $p$. The zero vector is fixed, so there are at least $p \ge 2$ fixed vectors, and one of them is not $0$.

(b) The fixed vectors are the common solutions of $(A - I)v = 0$ for $A \in P$, an intersection of kernels of linear maps, so they form a subspace $W$. A subspace of dimension $d$ over $\mathbb{F}_p$ has $p^d$ elements, one for each choice of $d$ coordinates in a basis. (These two facts are linear algebra, used here without an id in this library.) By (a), $d \ge 1$, and $p^d$ is indeed a multiple of $p$.

(c) In $GL_2(\mathbb{F}_3)$ let $P = \lbrace I, -I \rbrace$, of order $2$. A vector with $-v = v$ satisfies $2v = 0$, so $v = 0$ because $2$ is invertible modulo $3$. Only $0$ is fixed. The set has $9$ elements, odd, and the group has order $2$, which is not a power of $3$; with $p = 2$ the congruence would demand an odd number of fixed vectors, and $1$ is odd, so no contradiction arises. This is [[grp.actions.false-fixed-vector-over-any-field]] in dimension $2$.

**Techniques.** [[tech.count-fixed-points-mod-p]].

**Where else.** Exercise 16 continues this to put every element of $P$ in triangular form; the group of upper unitriangular matrices is a Sylow $p$-subgroup of $GL_n(\mathbb{F}_p)$ ([[grp.sylow.sylow-of-gl]]); [[grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation]] makes the same move with $e$ in place of $0$.

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.08 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 8.** Let $G$ be a group of order $p^n$ and $N$ a normal subgroup of $G$ of order $p$. The lines below, put in the right order, prove that $N \subseteq Z(G)$. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** That number, $|N \cap Z(G)|$, is at least $1$ because $e \in N \cap Z(G)$; being a multiple of $p$, it is at least $p$.
- **B.** The fixed points of that action are the $x \in N$ with $g x g^{-1} = x$ for every $g \in G$, that is, the elements of $N \cap Z(G)$.
- **C.** Since $N$ has prime order it is abelian, so every element of $N$ commutes with every element of $G$.
- **D.** Let $g \in G$ and $x \in N$. Since $N$ is normal, $g x g^{-1} \in N$, so $g \cdot x = g x g^{-1}$ defines an action of $G$ on the set $N$.
- **E.** So $N \cap Z(G)$ is a subset of $N$ with at least $p$ elements, while $|N| = p$; hence $N \cap Z(G) = N$, that is, $N \subseteq Z(G)$.
- **F.** Since $G$ has order a power of $p$, the size of $N \cap Z(G)$ is congruent to $|N| = p$, hence to $0$, modulo $p$.
- **G.** By Lagrange's theorem $|Z(G)| = p$.

<details>
<summary>Solution</summary>

**Answer.** D, B, F, A, E. Lines C and G do not belong.

D sets up the action. B begins "that action", so it follows D, and it identifies the fixed points as $N \cap Z(G)$. F counts that set modulo $p$, which needs the set named in B. A begins "that number" and uses F's conclusion. E draws the conclusion from A.

Line C is false reasoning: $N$ being abelian says its elements commute with each other, not with every element of $G$. (The conclusion of the exercise is true, but not for that reason.) Line G is unwarranted and false in general: Lagrange's theorem says only that $|Z(G)|$ divides $p^n$, and in an abelian group of order $p^2$ the centre has order $p^2$.

**Techniques.** [[tech.act-by-conjugation-on-elements]], [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** [[grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation]] is the same argument for any non-trivial normal subgroup; Exercise 15 uses the result to count normal subgroups of order $p$; for groups that are not $p$-groups a normal subgroup of order $p$ need not be central (the rotations of order $3$ in $S_3$).

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** The argument below sets out to show that if $H$ is a subgroup of order $p^m$ of a finite group $G$ and $p$ divides $[G : H]$, then $N_G(H) \ne H$. Exactly one step does not follow from the steps before it and the results of this lesson. Which, and why? Is the conclusion of the argument true?

> (1) Let $H$ act on the set of left cosets of $H$ in $G$ by $h \cdot gH = hgH$.
> (2) $|H|$ is a power of $p$, so the number of cosets fixed by $H$ is congruent to $[G : H]$, hence to $0$, modulo $p$.
> (3) The coset $H$ is fixed, so at least $p$ cosets are fixed.
> (4) A coset $gH$ is fixed by $H$ exactly when $hg = gh$ for every $h \in H$, that is, when $g \in C_G(H)$.
> (5) So $C_G(H)$ contains at least $p$ cosets of $H$, and in particular an element $g \notin H$.
> (6) Every element of $C_G(H)$ normalises $H$, so $g \in N_G(H)$ and $N_G(H) \ne H$.

<details>
<summary>Solution</summary>

**Answer.** Step (4). It is the only inference that fails: step (5) follows from (3) and (4), and step (6) from (5), but because (4) is false the claim of step (5) is false in general, as the witness below shows. The conclusion $N_G(H) \ne H$ is true.

$hgH = gH$ means $g^{-1} h g \in H$ ([[grp.cosets.coset-equality]], with $a = g$ and $b = hg$), not $g^{-1} h g = h$. So $gH$ is fixed by $H$ exactly when $g^{-1} H g \subseteq H$, that is, when $g \in N_G(H)$ (see [[grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets]]), and the centraliser is in general smaller than the normaliser.

*Witness that (4) and (5) fail.* In $S_4$ let $H = \langle (1\,2\,3\,4) \rangle$, of order $4$, with $[S_4 : H] = 6$ even. The coset $(1\,3)H$ is fixed by $H$, because $(1\,3)$ conjugates $(1\,2\,3\,4)$ to its inverse $(3\,2\,1\,4)$ and so normalises $H$; but $(1\,3)$ does not commute with $(1\,2\,3\,4)$. In fact $C_{S_4}(H) = H$: the class of $(1\,2\,3\,4)$ has $6$ elements, so its centraliser has order $4$ ([[grp.actions.orbit-stabiliser]]) and is $H$. So step (5) is false here, while $N_{S_4}(H)$ has order $8$ and the conclusion holds.

Replacing $C_G(H)$ by $N_G(H)$ in steps (4) to (6) gives a correct proof.

**Techniques.** [[tech.interpret-the-fixed-points]].

**Where else.** [[grp.actions.eg-normalisers-in-s4]]; [[x.grp.actions.orbit-stabiliser.10]], where the flaw is likewise to commute two elements without warrant.

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** A group $G$ of order $p^n$ acts on a finite set $X$. True or false?

(a) For every $g \in G$, the number of points fixed by $g$ is congruent to $|X|$ modulo $p$.
(b) For every subgroup $H \le G$, the number of points fixed by all of $H$ is congruent modulo $p$ to the number fixed by all of $G$.
(c) All elements of $G$ other than $e$ fix the same number of points.
(d) $G$ fixes at least as many points as the remainder of $|X|$ on division by $p$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True.

(a) The subgroup $\langle g \rangle$ has order dividing $p^n$ ([[grp.cosets.lagrange]]), so a power of $p$, and the points it fixes are exactly the points $g$ fixes: if $g \cdot x = x$ then $g^k \cdot x = x$ for every integer $k$. By [[grp.actions.fixed-point-congruence]] applied to $\langle g \rangle$, that number is congruent to $|X|$.

(b) $H$ is also a group of order a power of $p$. By the theorem applied to $H$ and to $G$, both numbers are congruent to $|X|$, hence to each other.

(c) $D_4$ acting on the four corners of a square: the quarter turn $r$ fixes no corner and the reflection $s$ in a diagonal fixes two. Both numbers are congruent to $4$ modulo $2$, as (a) says, but they differ.

(d) This is statement 1 of [[grp.actions.fixed-point-exists]]: the fixed count is a non-negative integer congruent to that remainder $\rho$, so it is one of $\rho, \rho + p, \dots$

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** Part (a) gives, summed over $G$, that $\sum_{g} |\operatorname{Fix}(g)|$ is congruent to $|G| \cdot |X|$ modulo $p$, which is compared with orbit counting in [[grp.actions.orbit-counting]]; part (b) with $H$ normal is Exercise 11.

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** Let $G$ be a finite group acting on a finite set $X$, let $N \trianglelefteq G$, and let $Y = \operatorname{Fix}_N(X)$ be the set of points fixed by every element of $N$.

(a) Show that $g \cdot y \in Y$ for every $g \in G$ and $y \in Y$.
(b) Show that $gN \cdot y = g \cdot y$ is a well-defined action of $G/N$ on $Y$, and that its fixed points are exactly the points of $X$ fixed by $G$.
(c) Deduce that if, for a prime $p$, every action of $N$ and every action of $G/N$ on a finite set satisfies $|\text{fixed points}| \equiv |\text{set}| \pmod p$, then so does every action of $G$.
(d) Proof B of the fixed-point congruence chose a central subgroup of order $p$. Which property of that subgroup did it use, and what does (c) allow in its place?

<details>
<summary>Solution</summary>

(a) Let $y \in Y$, $g \in G$ and $w \in N$. Because $N$ is normal, $g^{-1} w g \in N$, so it fixes $y$. Then $w \cdot (g \cdot y) = g \cdot ((g^{-1} w g) \cdot y) = g \cdot y$, using the second axiom of an action twice. So $g \cdot y$ is fixed by every element of $N$.

(b) *Well defined.* If $gN = g'N$ then $g' = g w$ with $w \in N$, and $g' \cdot y = g \cdot (w \cdot y) = g \cdot y$. *Lands in $Y$*: by (a). *Axioms.* $eN \cdot y = y$, and $(gN)(hN) \cdot y = (gh) \cdot y = g \cdot (h \cdot y) = gN \cdot (hN \cdot y)$. *Fixed points.* A point $y \in Y$ is fixed by all of $G/N$ exactly when $g \cdot y = y$ for all $g \in G$. Every point fixed by $G$ is fixed by $N$, so lies in $Y$. So $\operatorname{Fix}_{G/N}(Y) = \operatorname{Fix}_G(X)$.

(c) Given an action of $G$ on $X$, restrict it to $N$: by hypothesis $|Y| \equiv |X| \pmod p$. By (b) and the hypothesis on $G/N$, $|\operatorname{Fix}_G(X)| = |\operatorname{Fix}_{G/N}(Y)| \equiv |Y| \pmod p$. Together, $|\operatorname{Fix}_G(X)| \equiv |X| \pmod p$. $\blacksquare$

(d) Proof B used the centrality of $Z$ twice: in step (i), only to conclude that $Z$ is normal, and in step (iii), to show that $G$ carries $\operatorname{Fix}_Z(X)$ to itself, where part (a) shows that normality is enough. So normality is all it needed. It used $|Z| = p$ only to know the congruence for $Z$ by inspection. By (c), any normal subgroup $N$ with $\lbrace e \rbrace \ne N \ne G$ will do: both $N$ and $G/N$ then have order a smaller power of $p$ ([[grp.cosets.lagrange]]), so strong induction on $n$ gives the theorem. The induction runs only if such an $N$ exists whenever $n \ge 2$, and it does: step (i) of Proof B finds a subgroup $Z$ of order $p$ inside the centre, which is normal, and $Z \ne G$ because $p < p^n$. A group of order $p$ (the case $n = 1$) needs no subgroup at all, since its orbits have size $1$ or $p$, and the case $n = 0$ is the base. So the centre was used only as a place to find a proper non-trivial normal subgroup; its elements commuting with everything was more than the proof needed.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]], [[tech.work-in-a-quotient]], [[tech.ask-what-the-proof-used]].

**Where else.** [[grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time]], which this exercise takes apart; [[grp.actions.quotient-acts-faithfully]], where a quotient acts because a normal subgroup fixes every point; [[tech.induct-through-the-centre]] in the cluster on $p$-groups ([[grp.pgroups.subgroups-of-every-order]]).

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Let $p$ be a prime. Prove that $(p - 1)! \equiv -1 \pmod p$, by letting a group of order $p$ act on the set of $p$-cycles in $S_p$.

<details>
<summary>Solution</summary>

Label the points $1, \dots, p$ and read them modulo $p$, so that $p$ and $0$ name the same point. Let $X$ be the set of $p$-cycles in $S_p$.

*$|X| = (p - 1)!$.* Every $p$-cycle can be written in exactly one way starting with $1$, as $(1\, a_2\, a_3 \dots a_p)$ where $a_2, \dots, a_p$ is an arrangement of $2, \dots, p$; there are $(p - 1)!$ arrangements.

*The action.* Let $\sigma = (1\,2\,\dots\,p)$, so $\sigma(i) = i + 1$, and let $C = \langle \sigma \rangle$, of order $p$, act on $X$ by conjugation, $\sigma^k \cdot \tau = \sigma^k \tau \sigma^{-k}$. Conjugating a cycle relabels its entries: $\sigma \tau \sigma^{-1} = (\sigma(b_1)\, \dots\, \sigma(b_p))$ when $\tau = (b_1\, \dots\, b_p)$, because $\sigma \tau \sigma^{-1}$ sends $\sigma(b_i)$ to $\sigma(\tau(b_i)) = \sigma(b_{i+1})$. So the conjugate of a $p$-cycle is a $p$-cycle, obtained by adding $1$ to every entry, and conjugation is an action ([[grp.actions.conjugation-action]], restricted to $C$ and to the subset $X$, which it preserves).

*The fixed points.* A $p$-cycle $\tau$ is fixed exactly when $\sigma \tau = \tau \sigma$, that is $\tau(i + 1) = \tau(i) + 1$ for every $i$. Then $\tau(i) = \tau(0) + i$ for all $i$, by induction on $i$, so $\tau = \sigma^c$ with $c = \tau(0)$. Conversely each power of $\sigma$ commutes with $\sigma$. A power $\sigma^c$ with $c \not\equiv 0$ has order $p / \gcd(p, c) = p$ ([[grp.foundations.order-of-power]]), and an element of order $p$ in $S_p$ is a $p$-cycle: its cycles have lengths whose least common multiple is $p$ ([[grp.permutations.order-from-cycle-type]]), so each has length $1$ or $p$, and not all have length $1$. So the fixed points are $\sigma, \sigma^2, \dots, \sigma^{p-1}$: there are $p - 1$.

By [[grp.actions.fixed-point-congruence]], $(p - 1)! \equiv p - 1 \equiv -1 \pmod p$. $\blacksquare$

For $p = 5$: $24 = 4 + 20$, the $20$ non-fixed $5$-cycles falling into $4$ orbits of $5$.

**Techniques.** [[tech.build-a-set-to-act-on]], [[tech.act-by-conjugation-on-elements]], [[tech.count-fixed-points-mod-p]].

**Where else.** The number of $p$-cycles and their centraliser in $S_p$ are found from cycle types in [[grp.permutations.conjugacy-is-cycle-type]]; the count of elements of order $p$ in a group whose order $p$ divides is taken modulo $p$ in the lesson on Cauchy's theorem ([[grp.actions.cauchy]]); [[x.grp.actions.fixed-point-congruence.06]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $p$ be a prime, $k \ge 0$ and $m \ge 1$. Prove that

$$\binom{p^k m}{p^k} \equiv m \pmod p .$$

<details>
<summary>Solution</summary>

Let $S = \mathbb{Z}/p^k\mathbb{Z} \times \lbrace 1, \dots, m \rbrace$, a set of $p^k m$ elements set out in $m$ rows of $p^k$, and let $X$ be the set of subsets of $S$ with $p^k$ elements; $|X| = \binom{p^k m}{p^k}$. Let the group $P = \mathbb{Z}/p^k\mathbb{Z}$, of order $p^k$, act on $S$ by $t \cdot (a, j) = (a + t, j)$, turning each row round; it then acts on $X$ by $t \cdot A = \lbrace t \cdot s : s \in A \rbrace$, since $t \cdot A$ again has $p^k$ elements and the axioms hold elementwise.

*Fixed subsets.* A subset $A$ is fixed by $P$ exactly when $t \cdot s \in A$ for every $s \in A$ and $t \in P$, that is, when $A$ is a union of orbits of $P$ on $S$. Those orbits are the $m$ rows, each of $p^k$ elements. A union of rows with $p^k$ elements is a single row. So exactly $m$ subsets are fixed.

By [[grp.actions.fixed-point-congruence]], $\binom{p^k m}{p^k} \equiv m \pmod p$. $\blacksquare$

In particular, if $p$ does not divide $m$, then $p$ does not divide $\binom{p^k m}{p^k}$.

**Techniques.** [[tech.build-a-set-to-act-on]], [[tech.count-fixed-points-mod-p]].

**Where else.** [[grp.actions.lucas-congruence]] reaches the same congruence in $k$ steps, each with a group of order $p$. The last remark, that $\binom{p^k m}{p^k}$ is prime to $p$ when $p \nmid m$, is the arithmetic at the heart of Wielandt's proof of [[grp.sylow.existence]], where a group of order $p^k m$ acts on its subsets of size $p^k$ ([[tech.act-on-subsets-of-fixed-size]]); with $k = 1$ the set and the action here are those of [[grp.actions.lucas-congruence.proof-rotate-the-columns]] with $a = m$ and $b = 1$, the rows here being the columns there; a similar rotation, of strings rather than subsets, is [[x.grp.actions.fixed-point-congruence.06]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.14 form=true-false marking=rule level=3 check=attacked,script -->
**Exercise 14.** True or false? Let $p$ be a prime and $G$ a finite group such that, for every action of $G$ on every finite set $X$, the number of points fixed by $G$ is congruent to $|X|$ modulo $p$. Then $|G|$ is a power of $p$.

<details>
<summary>Solution</summary>

**Answer.** True.

Write $|G| = p^a m$ with $a \ge 0$ and $p \nmid m$, and suppose, for a contradiction, that $m > 1$. Let $X$ be the set of subsets of $G$ with $p^a$ elements, and let $G$ act on $X$ by left multiplication, $g \cdot A = gA = \lbrace gs : s \in A \rbrace$. This is an action: $gA$ again has $p^a$ elements because $x \mapsto gx$ is a bijection of $G$, $eA = A$, and $g(hA) = (gh)A$ by associativity.

*How many points.* $|X| = \binom{p^a m}{p^a} \equiv m \pmod p$ by the consequence in [[grp.actions.lucas-congruence]] (or by Exercise 13), so $|X|$ is not a multiple of $p$.

*No fixed point.* Suppose $gA = A$ for every $g \in G$. The set $A$ is non-empty, since $p^a \ge 1$; take $x \in A$. Then $gx \in gA = A$ for every $g \in G$, and every $y \in G$ has this form, with $g = y x^{-1}$. So $A = G$, and $p^a = |A| = |G| = p^a m$, which contradicts $m > 1$. Hence no subset is fixed by all of $G$.

So the number of fixed points is $0$, while $|X| \equiv m \not\equiv 0 \pmod p$. This contradicts the hypothesis, so $m = 1$ and $|G| = p^a$. $\blacksquare$

The argument covers $a = 0$, where $p$ does not divide $|G|$: then $X$ is the set of single elements, that is, $G$ acting on itself by left multiplication, with $|G|$ points and none fixed. It uses nothing from the cluster on Sylow's theorems. The count of $X$ modulo $p$ is the first step of Wielandt's proof of [[grp.sylow.existence]], which goes on to find a stabiliser of order $p^a$; here the count is used only to show that $G$ has no fixed point.

*Small witnesses.* A failure of the congruence needs an orbit whose size is greater than $1$ and prime to $p$, and that orbit alone is then a witness; a set of $0$ or $1$ points never fails. So a witness has at least $2$ points, and many groups give one with exactly $2$ (any group with a subgroup of index $2$, with $p$ odd). The smallest group that gives a witness at all is $C_2$, acting on itself with any odd prime $p$: $2$ points, none fixed, and $2 \not\equiv 0 \pmod p$; it is the only group of order $2$, and the trivial group never fails. If $p$ is also to divide $|G|$, then $|G|$ has at least two distinct prime factors, so the smallest such groups have order $6$: $C_6$ and $S_3$. With $p = 3$ each acts on the $2$ cosets of its subgroup of order $3$ with no fixed point; with $p = 2$ each acts on the $3$ cosets of a subgroup of order $2$ with no fixed point, which for $S_3$ is [[grp.actions.false-congruence-for-any-group]] in another form.

So the congruence for all actions characterises $p$-groups among finite groups.

**Techniques.** [[tech.act-on-subsets-of-fixed-size]]: the group acts on its own subsets of size $p^a$, and their number is taken modulo $p$; here no stabiliser is sought, only the absence of a fixed subset.

**Where else.** [[x.grp.actions.fixed-point-congruence.13]], which counts the same kind of set modulo $p$; [[grp.sylow.existence]] in Wielandt's form; [[grp.actions.lucas-congruence.proof-rotate-the-columns]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** (a) Count the subgroups of order $2$ in $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$, and the subgroups of order $3$ in $C_9$, $C_3 \times C_3$ and the two non-abelian groups of order $27$.
(b) State a conjecture about the number of subgroups of order $p$ in a non-trivial $p$-group.
(c) Prove it.

<details>
<summary>Solution</summary>

(a) A subgroup of order $p$ is generated by any of its $p - 1$ elements of order $p$, and two distinct subgroups of order $p$ share only $e$, so the number of subgroups of order $p$ is the number of elements of order $p$ divided by $p - 1$.

| Group | Elements of order $p$ | Subgroups of order $p$ |
|---|---|---|
| $C_8$ | $1$ | $1$ |
| $C_4 \times C_2$ | $3$ | $3$ |
| $C_2 \times C_2 \times C_2$ | $7$ | $7$ |
| $D_4$ | $5$ | $5$ |
| $Q_8$ | $1$ | $1$ |
| $C_9$ | $2$ | $1$ |
| $C_3 \times C_3$ | $8$ | $4$ |
| upper unitriangular $3 \times 3$ over $\mathbb{F}_3$ | $26$ | $13$ |
| $C_9 \rtimes C_3$ | $8$ | $4$ |

(For $D_4$: $r^2$ and the four reflections. For the unitriangular group: every element other than $e$ has order $3$. For $C_9 \rtimes C_3$, with a generator of $C_3$ acting on $C_9$ as multiplication by $4$: the $8$ elements of order $3$ are those of the subgroup $\langle 3 \rangle \times C_3$ other than $e$.)

(b) *Conjecture.* In a non-trivial $p$-group the number of subgroups of order $p$ is congruent to $1$ modulo $p$. Every entry of the table fits: $1, 3, 7, 5, 1$ are odd and $1, 4, 13, 4$ are $1$ more than a multiple of $3$.

(c) *Proof.* Let $|G| = p^n$ with $n \ge 1$ and let $S$ be the set of subgroups of order $p$. Let $G$ act on $S$ by conjugation, $g \cdot K = g K g^{-1}$, which is again a subgroup of order $p$. A subgroup $K$ is fixed exactly when $g K g^{-1} = K$ for all $g$, that is, when $K$ is normal. A normal subgroup of order $p$ meets $Z(G)$ in more than $e$ ([[grp.pgroups.normal-meets-centre]]), so, having prime order, it lies inside $Z(G)$; conversely a subgroup inside the centre is normal. So the fixed points are the subgroups of order $p$ of $Z = Z(G)$.

Count those. $Z$ is abelian, so $\Omega = \lbrace z \in Z : z^p = e \rbrace$ is a subgroup: it contains $e$, and $(zw)^p = z^p w^p$ and $(z^{-1})^p = (z^p)^{-1}$. Its order is a power of $p$ by [[grp.cosets.lagrange]], say $p^d$. And $d \ge 1$: $Z$ has an element $z_0 \ne e$ ([[grp.pgroups.centre-nontrivial]]) of order $p^j$ with $j \ge 1$, and $z_0^{p^{j-1}}$ has order $p$ ([[grp.foundations.order-of-power]]) and lies in $\Omega$. Every subgroup of order $p$ of $Z$ lies in $\Omega$, and $\Omega$ has $p^d - 1$ elements of order $p$, each in exactly one subgroup of order $p$ and $p - 1$ to each. So $Z$ has

$$\frac{p^d - 1}{p - 1} = 1 + p + \dots + p^{d-1} \equiv 1 \pmod p$$

subgroups of order $p$. By [[grp.actions.fixed-point-congruence]], $|S|$ is congruent to this number, hence to $1$, modulo $p$. $\blacksquare$

*What else a reader might find.* The same holds for subgroups of order $p^k$ for each $k \le n$ ([[grp.pgroups.counting-subgroups]]), and for subgroups of order $p$ in any finite group whose order $p$ divides, a statement of the lesson on Cauchy's theorem. Among groups of order $p^n$ the count is at most $(p^n - 1)/(p - 1)$, since there are at most $p^n - 1$ elements of order $p$, and it equals that bound exactly when every element other than $e$ has order $p$, that is, for the groups of exponent $p$. The elementary abelian group $C_p^n$ is one, where the count is the number of lines in a vector space of dimension $n$ over $\mathbb{F}_p$; the unitriangular group of order $27$ in the table, which is not abelian, is another, with $13 = (27 - 1)/2$. For $p = 2$ a group attaining it is abelian, because a group in which every square is $e$ is abelian ([[grp.foundations.exponent-two-abelian]]); so non-abelian groups attain the bound only for odd $p$.

**Techniques.** [[tech.act-by-conjugation-on-subgroups]], [[tech.count-fixed-points-mod-p]], [[tech.interpret-the-fixed-points]].

**Where else.** [[grp.sylow.counting]], where the Sylow subgroups are counted modulo $p$ by letting one of them act by conjugation; [[x.grp.actions.fixed-point-congruence.08]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.fixed-point-congruence.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $P$ be a subgroup of $GL_n(\mathbb{F}_p)$ whose order is a power of $p$. Prove that there is an invertible matrix $Q$ such that $Q^{-1} A Q$ is upper triangular with every diagonal entry $1$, for every $A \in P$.

<details>
<summary>Solution</summary>

Besides the group theory cited, the solution uses linear algebra that has no id in this library: the quotient $V/L$ of a vector space by a subspace and its dimension, and the matrix of a linear map in a basis, whose $j$-th column holds the coordinates of the image of the $j$-th basis vector.

Write $V = \mathbb{F}_p^n$. It is enough to find a basis $v_1, \dots, v_n$ of $V$ such that, for every $A \in P$ and every $j$, $A v_j - v_j$ lies in the span of $v_1, \dots, v_{j-1}$: then $Q$ with columns $v_1, \dots, v_n$ works, because the $j$-th column of $Q^{-1} A Q$ gives the coordinates of $A v_j$ in that basis. The proof is by induction on $n$, for all such $P$ at once.

*$n = 1$.* $GL_1(\mathbb{F}_p)$ has order $p - 1$, prime to $p$, so $P$ is trivial by [[grp.cosets.lagrange]], and any basis works.

*Step.* Let $n \ge 2$. By Exercise 7(a) there is $v_1 \ne 0$ with $A v_1 = v_1$ for all $A \in P$. Let $L$ be the line spanned by $v_1$. Each $A \in P$ carries $L$ to itself, so it induces a linear map $\bar A$ of the quotient space $V / L$, $\bar A (u + L) = Au + L$, well defined because $A(L) \subseteq L$; $\bar A$ is invertible with inverse induced by $A^{-1}$, and $A \mapsto \bar A$ is a homomorphism from $P$ to the invertible linear maps of $V/L$. After choosing a basis of $V/L$, which has dimension $n - 1$, its image $\bar P$ is a subgroup of $GL_{n-1}(\mathbb{F}_p)$ whose order divides $|P|$ ([[grp.homs.first-isomorphism]] and [[grp.cosets.lagrange]]), so a power of $p$. By the induction hypothesis there are $u_2, \dots, u_n \in V$ such that $u_2 + L, \dots, u_n + L$ is a basis of $V/L$ and $\bar A(u_j + L) - (u_j + L)$ lies in the span of $u_2 + L, \dots, u_{j-1} + L$ for every $A$ and $j$.

Lifting, $A u_j - u_j$ lies in the span of $u_2, \dots, u_{j-1}$ and $L$, that is of $v_1, u_2, \dots, u_{j-1}$. And $v_1, u_2, \dots, u_n$ is a basis of $V$: these are $n$ vectors, and a vanishing combination $c_1 v_1 + \sum c_j u_j = 0$ gives $\sum c_j (u_j + L) = 0$ in $V/L$, so every $c_j$ with $j \ge 2$ is $0$, and then $c_1 = 0$. With $A v_1 - v_1 = 0$, the basis $v_1, u_2, \dots, u_n$ has the property required. $\blacksquare$

**Techniques.** [[tech.count-fixed-points-mod-p]], [[tech.work-in-a-quotient]].

**Where else.** The upper unitriangular matrices have order $p^{n(n-1)/2}$, the largest power of $p$ dividing $|GL_n(\mathbb{F}_p)|$ ([[grp.linear.order-of-gl]]), so this exercise proves directly that every $p$-subgroup of $GL_n(\mathbb{F}_p)$ lies in a conjugate of that Sylow subgroup ([[grp.sylow.sylow-of-gl]], [[grp.sylow.containment]]); the flag stabilised is read off in [[tech.stabilise-a-flag]].

</details>

## Techniques in this lesson

**[[tech.count-fixed-points-mod-p]]: when a $p$-group acts on a finite set, the number of fixed points is congruent to the size of the set modulo $p$.** This lesson proves it (Proof A and Proof B) and uses it in the corollary on fixed points, the binomial congruence, the normaliser congruence, in the two proofs for the cluster on $p$-groups, and in Exercises 1, 2, 5, 6, 7, 8, 10, 12, 13, 15 and 16. Where else: [[grp.actions.cauchy]], where a cyclic group of order $p$ turns tuples; [[grp.sylow.counting]]; [[grp.pgroups.counting-subgroups]].

**[[tech.orbit-sizes-divide-the-order]]: the set is a sum of divisors of the group order.** Used in Exercise 2, where the possible orbit sizes are listed before any congruence is taken, and in Exercise 4, whose missing step is that the orbit sizes other than $1$ are divisors of $p^n$ greater than $1$, hence multiples of $p$. Where else: [[x.grp.actions.orbit-stabiliser.04]]; [[grp.actions.class-equation]].

**[[tech.interpret-the-fixed-points]]: say what a fixed point means in the group.** A fixed coset $gH$ under $H$ means $g$ normalises $H$; an element fixed by conjugation is central; a subgroup fixed by conjugation is normal. Used in the proof of the normaliser congruence, in the proof on normal subgroups, and in Exercises 8, 9 and 15. Where else: [[grp.pgroups.centre-nontrivial.proof-class-equation]]; [[grp.sylow.counting]]; [[grp.sylow.conjugacy]].

**[[tech.build-a-set-to-act-on]]: construct a set whose fixed points are the objects wanted.** Used in the proof of [[grp.actions.lucas-congruence]] and in Exercises 6 (strings), 12 ($p$-cycles) and 13 (subsets of a set laid out in rows). Where else: [[grp.actions.cauchy]] (tuples with product $e$); [[grp.sylow.existence]] (Wielandt's subsets).

**[[tech.act-on-subsets-of-fixed-size]]: let the group act by left multiplication on its subsets of one size.** Used in Exercise 14, where $G$ acts on its subsets of size $p^a$, their number is prime to $p$, and no subset is fixed unless $G$ has order $p^a$. Where else: [[grp.sylow.existence]] (Wielandt's proof, which looks for a stabiliser of order $p^a$); [[x.grp.actions.fixed-point-congruence.13]], which counts such subsets.

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act.** Used in the proof of the normaliser congruence, where $H$ alone acts on the cosets of $H$; in Proof B, where $Z$ acts on $X$ by the rule of $G$; in Exercise 10, where $\langle g \rangle$ and $H$ act by the rule of $G$; and in Exercise 11(c), where the action of $G$ is restricted to $N$. Where else: [[x.grp.actions.orbit-stabiliser.05]]; [[grp.sylow.conjugacy]].

**[[tech.act-by-conjugation-on-elements]]: let the group act on its elements by conjugation.** Used in the proof that a normal subgroup meets the centre and in Exercise 8, there restricted to a normal subgroup, and in Exercise 12, where a cyclic subgroup of $S_p$ acts by conjugation on the $p$-cycles and the fixed ones are those that commute with its generator. Where else: [[grp.actions.class-equation]]; [[grp.pgroups.centre-nontrivial.proof-class-equation]].

**[[tech.act-by-conjugation-on-subgroups]]: let the group act on a family of its subgroups by conjugation.** Used in Exercise 15 on the subgroups of order $p$. Where else: [[x.grp.actions.orbit-stabiliser.09]]; [[grp.sylow.counting]].

**[[tech.induct-through-the-centre]]: pick a central subgroup of order $p$ and pass to the quotient.** Used in Proof B. Where else: [[grp.pgroups.subgroups-of-every-order]]; [[grp.pgroups.counting-subgroups]].

**[[tech.work-in-a-quotient]]: let $G/N$ act on points that $N$ fixes.** Used in Proof B and Exercise 11 (the quotient acts on the points fixed by a normal subgroup) and in Exercise 16 (on a quotient vector space). Where else: [[grp.actions.quotient-acts-faithfully]]; [[grp.actions.cauchy]] (the abelian case, through a quotient).

**[[tech.ask-what-the-proof-used]]: reread a proof for what it needed.** Used in the comparison of the two proofs and in Exercise 11(d), which finds that Proof B needed a normal subgroup, not a central one. Where else: [[grp.actions.fixed-points-divisibility]], which is what Proof A used, with $k$ for $p$.

Exercise 3 uses none of these techniques; it says so in its solution, with what it does in their place.

## Connections

- **What the theorem uses.** Only the orbit equation ([[grp.actions.orbit-equation]]) and the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]), together with the arithmetic fact that the divisors of $p^n$ are powers of $p$. Proof B uses in addition the non-trivial centre of a $p$-group ([[grp.pgroups.centre-nontrivial]]), and quotient groups.
- **What it specialises.** The divisibility statement [[grp.actions.fixed-points-divisibility]]: whenever some $k$ divides every non-trivial orbit size, the fixed points are congruent in number to $|X|$ modulo $k$. For a $p$-group, $k = p$ always works; the example with scalars shows $k$ composite and the group not a $p$-group.
- **What uses it.** The normaliser congruence [[grp.actions.p-subgroup-normaliser-congruence]], and through it the growth of normalisers in $p$-groups ([[grp.pgroups.normalisers-grow]]); the proof given here that normal subgroups of $p$-groups meet the centre ([[grp.pgroups.normal-meets-centre]]); the rotation proof of Cauchy's theorem ([[grp.actions.cauchy]]), and the binomial congruence [[grp.actions.lucas-congruence]], which the lesson on Cauchy's theorem also uses; the count of Sylow subgroups modulo $p$ ([[grp.sylow.counting]]); and the count of subgroups of a $p$-group modulo $p$ ([[grp.pgroups.counting-subgroups]]).
- **What it is the same idea as.** The proof that a non-trivial $p$-group has non-trivial centre from the class equation ([[grp.pgroups.centre-nontrivial.proof-class-equation]]) is the congruence for the conjugation action, written out: there $|Z(G)| \equiv |G| \equiv 0$ modulo $p$.
- **What it is easily confused with.** Orbit counting ([[grp.actions.orbit-counting]]) also relates fixed points to orbits, but it counts orbits exactly, for any finite group, using the fixed points of each element. The congruence holds only for groups of prime power order, only modulo $p$ (not modulo $|G|$), and concerns the points fixed by the whole group, which need not exist even when every element fixes a point. Each of these limits is a false statement above with a witness. The converse holds in the strong sense of Exercise 14: a finite group for which every action satisfies the congruence is a $p$-group.

## Check record

**Attack, round 1.** On 5 December 2026 one attacker, given only this file, read the whole lesson and examined every unit. It re-derived the proofs and solutions and recomputed the concrete claims, by hand and by brute force: the pair, every row of the table of normalisers in $S_4$, the orbits of $C_4$ and $D_4$ on the colourings of a square with the fixed counts of $r^2$ and of a diagonal reflection, the binomial congruence for $p \le 7$ and $a \le 7$, Wilson's congruence for $p \le 13$, the table of Exercise 15, and the witnesses of Exercises 2, 5 and 9 and of the four false statements. It found all of these correct. It raised 13 objections: 1 error, 4 gaps, 3 unclear, 5 nits. The writer checked each one; 10 were accepted and fixed, and 3 (objections 5, 9 and 12) were answered with a reason and led to a clarifying change only. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[x.grp.actions.fixed-point-congruence.14]], error. The solution called $S_3$ with $p = 2$ on three cosets "the smallest witness" of the failure of the congruence for a group that is not a $p$-group; it is not the smallest in any natural sense. Accepted and fixed. A search over every group of order at most $6$ and every prime $p \le 7$, using that a witness can be cut down to one orbit and that the transitive actions are the actions on cosets, taking the list of these groups ($C_1$, $C_2$, $C_3$, $C_4$, $V_4$, $C_5$, $C_6$, $S_3$) as known, found: the fewest points is $2$, attained by many groups with $p$ odd; the smallest group giving a witness is $C_2$, acting on itself with $p$ odd; when $p$ must divide $|G|$ the smallest groups have order $6$, and both $C_6$ and $S_3$ fail with $p = 3$ on $2$ points and with $p = 2$ on $3$ points. The solution now states these exactly, and the script asserts them.
2. [[x.grp.actions.fixed-point-congruence.14]], gap. The proof cited Sylow's theorem, which belongs to a later cluster and is not in `assumes`. Accepted and fixed, by the argument the attacker proposed: $G$, of order $p^a m$, acts by left multiplication on its subsets of size $p^a$; their number is congruent to $m$ modulo $p$ by [[grp.actions.lucas-congruence]], and a fixed subset contains $Gx = G$, which is impossible when $m > 1$. The case $a = 0$ is now covered by the same argument. Sylow's theorem is mentioned only as a place where the same count reappears, and the solution says that it uses nothing from that cluster. The script asserts the count and the absence of fixed subsets for $S_3$, $C_6$, $D_6$ and $A_4$ with $p = 2, 3, 5$.
3. [[grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time]], gap. Step (iv) forms $G/Z$ without saying that $Z$ is normal. Accepted and fixed: step (i) now says that $g w g^{-1} = w$ for $w \in Z$, so $Z$ is normal and $G/Z$ is a group; [[grp.cosets.normal-subgroup]] and [[grp.cosets.centre]] were added to *Uses*.
4. [[x.grp.actions.fixed-point-congruence.16]], [[x.grp.actions.fixed-point-congruence.14]], [[x.grp.actions.fixed-point-congruence.12]], [[x.grp.actions.fixed-point-congruence.02]], [[x.grp.actions.fixed-point-congruence.05]] and the opening paragraph, gap. Results used but neither assumed nor proved. Accepted and fixed: `assumes` now lists [[grp.homs.first-isomorphism]] (Exercise 16), [[grp.permutations.order-from-cycle-type]] (Exercises 2, 5 and 12), [[grp.actions.two-forms-agree]] (an action from a homomorphism to a symmetric group, Exercises 2 and 5), [[grp.actions.fixed-points]] and [[grp.actions.orbit-representatives]], each with a reason, and the solutions cite them where they are used. Exercises 7 and 16 now say which facts of linear algebra they use, since those have no id in this library. Sylow's theorem is no longer used (objection 2).
5. [[grp.actions.fixed-points-divisibility.proof-orbit-equation]], gap. The statement allows $G$ infinite, and the objection asked whether orbit sizes may be read as indices then. Answered: [[grp.actions.orbit-stabiliser]] is stated for every group, finite or not, as a bijection from the cosets of $G_x$ to the orbit, and [[grp.actions.orbit-equation]] is itself stated for any group acting on a finite set, with indices; so the case of infinite $G$ was supported. The proof now says so, cites [[grp.actions.orbit-stabiliser]] and [[grp.actions.orbit-representatives]] in *Uses*, and the `assumes` reasons for both theorems no longer suggest that $G$ is finite.
6. [[x.grp.actions.fixed-point-congruence.01]], unclear. "The number of points fixed by every element of $G$" could be read element by element. Accepted and fixed: the statement now names $|\operatorname{Fix}_G(X)|$, the points fixed by all elements at once.
7. [[x.grp.actions.fixed-point-congruence.15]], unclear. The remark suggested that only elementary abelian groups attain the largest count of subgroups of order $p$, while the non-abelian unitriangular group of order $27$ in the same table attains it. Accepted and fixed: the remark now proves the bound, says that it is attained exactly by the groups of exponent $p$, gives both examples, and notes that for $p = 2$ only abelian groups attain it. The script asserts, for every group in the table, that the count reaches the bound exactly when every element other than $e$ has order $p$.
8. [[x.grp.actions.fixed-point-congruence.11]], unclear. Part (d) did not say why a normal subgroup other than $\lbrace e \rbrace$ and $G$ exists for every $n \ge 2$, which the strong induction needs. Accepted and fixed: (d) now takes it from step (i) of Proof B, a subgroup of order $p$ of the centre, and treats $n = 0$ and $n = 1$ separately. The comparison of the two proofs was aligned with (d): it now says that Proof B needs only normality, and that with strong induction any normal subgroup other than $\lbrace e \rbrace$ and $G$ will do.
9. [[grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets]], nit. The objection read $hgH = gH$ as $(hg)^{-1} g \in H$ and said that passing to $g^{-1} h g \in H$ needs $h \mapsto h^{-1}$. Answered: [[grp.cosets.coset-equality]] says $aH = bH$ exactly when $a^{-1} b \in H$, and with $a = g$, $b = hg$ this gives $g^{-1} h g \in H$ with no inversion. The proof now cites that unit (added to `assumes`), names $a$ and $b$, and remarks that the other reading gives an equivalent condition because $h \mapsto h^{-1}$ is a bijection of $H$. Exercise 9 cites the same unit for the same step.
10. [[grp.actions.false-elementwise-fixed-points-give-common-one]], nit. "Fixed points are forced only when $p$ does not divide $|X|$" overlooked statement 2 of the corollary. Accepted and fixed: the sentence now says that the congruence alone forces a fixed point only when $p \nmid |X|$, and that when $p \mid |X|$ it forces more only once one is known.
11. [[x.grp.actions.fixed-point-congruence.13]], nit. "Where else" called the set of Exercise 6 the same as the set here with $k = 1$; it is not. Accepted and fixed: it now points to [[grp.actions.lucas-congruence.proof-rotate-the-columns]] with $a = m$, $b = 1$, and calls Exercise 6 a similar rotation.
12. [[grp.actions.lucas-congruence.proof-rotate-the-columns]], nit. The id says columns while the heading and the proof rotate rows. Answered: the id is fixed by the cluster blueprint and unit ids are kept stable, so it was not renamed. Instead the heading and the proof now lay the objects out in columns and rotate each column, so that text and id agree; the proof's *Packaging* line notes that Exercise 13 lays the same set out in rows.
13. [[x.grp.actions.fixed-point-congruence.04]] and "Techniques in this lesson", nit. The missing step of Exercise 4 is the move of [[tech.orbit-sizes-divide-the-order]], yet the exercise was tagged with no technique. Accepted and fixed: Exercise 4 is tagged with it, and its solution says why [[tech.count-fixed-points-mod-p]] is the conclusion there rather than a tool; the section "Techniques in this lesson" now lists Exercise 4 under that technique and names Exercise 3 alone as using none.

**Changed after round 1.** The text of these units changed: [[grp.actions.fixed-points-divisibility.proof-orbit-equation]], [[grp.actions.lucas-congruence.proof-rotate-the-columns]], [[grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time]] (with the comparison of the two proofs), [[grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets]], [[grp.actions.false-elementwise-fixed-points-give-common-one]], and Exercises 1, 2, 4, 5, 7, 9, 11, 12, 13, 14, 15 and 16; so did the front matter (`assumes` and `techniques`) and the section "Techniques in this lesson". The solution of Exercise 14 was rewritten along the line the attacker proposed. All of this was re-read in round 2.

**Attack, round 2.** On 5 December 2026 a fresh attacker, given only this file, examined the units changed after round 1, the opening paragraph, the section "Techniques in this lesson" and this Check record. It re-derived every proof and solution in that scope and recomputed by script the binomial congruence for $p \le 11$ and $a \le 11$, its consequence for $p \le 5$, $k \le 3$, $m \le 7$, Wilson's congruence for $p \le 13$, the elements of order $3$ in $C_9 \rtimes C_3$ and in the unitriangular group modulo $3$; and by hand the witnesses of Exercises 2, 5, 9 and 14 and of the false statement on $V_4$. It found all of these correct, the rewritten solution of Exercise 14 correct (including $a = 0$), each fix claimed for round 1 present in the text, and the answers to objections 5, 9 and 12 accurate. It found no error and no gap, and raised 7 objections: 1 unclear, 6 nits. The writer checked each one, and all 7 were accepted and fixed. None is open and no unit is disputed.

**The objections of round 2, and what was done about each.**

1. [[x.grp.actions.fixed-point-congruence.09]], unclear. "Exactly one step is wrong" can be read as "exactly one step asserts something false"; then step (5), which is false for the witness in $S_4$, is wrong too, and "(5)" or "(4) and (5)" are defensible answers to a rule-marked question. Accepted and fixed: the exercise now says that exactly one step does not follow from the steps before it and the results of this lesson, and the answer says that (5) follows from (3) and (4) but is false because (4) is.
2. [[x.grp.actions.fixed-point-congruence.14]], nit. "At least two prime factors" is true of $4 = 2 \cdot 2$ when factors are counted with multiplicity, and the step to order $6$ then fails. Accepted and fixed: "at least two distinct prime factors".
3. [[grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time]] (the comparison of the two proofs) and [[x.grp.actions.fixed-point-congruence.11]], nit. (a) Exercise 11(d) said Proof B used centrality "in one place only, step (iii)", but step (i) also uses it, to see that $Z$ is normal. (b) The comparison said that Proof B needs only normality without noting that, for a subgroup of order $p$ of a $p$-group, normal and central coincide (Exercise 8). Accepted and fixed: 11(d) now names both places and says that step (i) needs centrality only for normality; the comparison now says that for order $p$ the weakening gains nothing, and that the gain is the freedom, under strong induction, to take a larger normal subgroup.
4. [[x.grp.actions.fixed-point-congruence.05]], nit. The four realisations use $C_{27}$, one of them through a $9$-cycle; a reader who takes "a group of order $27$" to be a given group, such as $C_3 \times C_3 \times C_3$, has no element of order $9$. Accepted and fixed: the solution now shows that every group of order $27$ realises $1$, $4$, $7$ and $10$, by acting on the cosets of a central subgroup of order $3$ and of a subgroup of order $9$, whose existence it proves from the non-trivial centre, and shows that such a coset action has no fixed coset. The script checks this on the five groups of order $27$, taking that list as known.
5. [[x.grp.actions.fixed-point-congruence.15]], nit. (a) The remark reused $d$, which (c) had defined by $|\Omega| = p^d$. (b) The remark cited [[grp.foundations.exponent-two-abelian]], which was not in `assumes`. Accepted and fixed: the remark now writes $p^n$, the order fixed in (c), and $C_p^n$; [[grp.foundations.exponent-two-abelian]] is in `assumes` with a reason.
6. The opening paragraph, nit. The definition of $\operatorname{Fix}_G(X)$ cited [[grp.actions.orbit-representatives]], which supplies the representatives $R'$, not that definition. Accepted and fixed: the citation was removed there; the proofs still cite it where $R'$ appears.
7. "Techniques in this lesson", nit. (a) Exercise 12 lets a subgroup of $S_p$ act on the $p$-cycles by conjugation, the move of [[tech.act-by-conjugation-on-elements]], and neither the exercise nor the section named it. (b) Proof B, where $Z$ acts by the rule of $G$, and Exercise 11(c), which restricts the action to $N$, make the move of [[tech.restrict-the-action-to-a-subgroup]], and the section did not list them. Accepted and fixed: Exercise 12 and Exercise 11 now tag those techniques, and the section lists Exercise 12 under the first and Proof B and Exercise 11(c) under the second.

**Changed after round 2.** The text of these units changed: [[grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time]] (the comparison paragraph only) and Exercises 5, 9, 11, 12, 14 and 15; so did the opening paragraph, `assumes` and the section "Techniques in this lesson". No third attacker has read the changed text.

**Script.** `checks/fixed_point_congruence.py` asserts, with the lesson's convention for products, the concrete claims of: the pair (the orbits of $C_3$ on the eight colourings and the two fixed ones; the five conjugacy classes and the centre of $D_4$, with the classes named in the text); the example on normalisers in $S_4$ (every entry of the table, the normaliser of $\langle (1\,2\,3) \rangle$ fixing $4$, and the three conjugates of $D_4$); the example on scalars (orbit sizes for $q^n = 7^2, 5^3, 3^2, 11^2$, and $49 = 1 + 8 \times 6$); the witnesses of the four false statements; and the answers to Exercises 2 (both witnesses and the residue arithmetic), 3 (orbits under $C_4$ and $D_4$, and the fixed counts of $r^2$ and of a reflection), 5 (the four realisations with $C_{27}$; and, for each of the five groups of order $27$, a central subgroup of order $3$ and a subgroup of order $9$ found as the solution finds them, whose coset actions have $9$ and $3$ points and no fixed coset, giving the counts $1$, $4$, $7$ and $10$ on $10$ points), 9 (that $(1\,3)H$ is fixed while $(1\,3)$ does not commute with $(1\,2\,3\,4)$, $C_{S_4}(H) = H$, $|N_{S_4}(H)| = 8$, two fixed cosets), 10 (the witness of (c)), 14 (every small witness named in the solution, and that they are the smallest, by a search over all groups of order at most $6$ and primes $p \le 7$; and, as instances of the proof, the count modulo $p$ of the subsets of size $p^a$ and the absence of fixed subsets for $S_3$, $C_6$, $D_6$ and $A_4$) and 15 (every entry of the table, by brute force in each group, and that the count reaches $(|G| - 1)/(p - 1)$ exactly for the groups of exponent $p$). It also tests, without earning a mark, instances of the binomial congruence (for $p \le 7$, $a \le 7$, and the three fixed subsets when $p = a = 3$, $b = 1$) and of Exercises 6 (for $p \le 7$, $a \le 5$), 7 (two $p$-subgroups of $GL_3(\mathbb{F}_2)$ and $GL_2(\mathbb{F}_3)$, and the non-example of (c)), 10 (parts (a), (b), (d) for $D_4$ on three sets), 12 (for $p \le 7$), 13 (for $p^k m \le 200$, and the three fixed subsets when $p^k = 4$, $m = 3$).
