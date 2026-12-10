---
id: lesson.grp.foundations.order-of-power
title: Orders of powers
cluster: grp.foundations
state: draft
assumes:
  - id: grp.foundations.order-of-element
    reason: The definition of |g| as the least positive exponent is used throughout, and the criterion that g^k = e exactly when |g| divides k wherever an exponent of g is shown to be a multiple of |g|, for instance in both proofs of the solutions of x^m = e and in Proof B of the divisibility of |G|.
  - id: grp.foundations.distinct-powers
    reason: For an element of order n, g^i = g^j exactly when n divides i - j, so it has exactly n different powers; one of infinite order has its powers pairwise different. Both proofs of the powers of a power and both proofs of the solutions of x^m = e count with the first, the proof for infinite order uses the second, and Proof A of the divisibility of |G| uses the equivalence in both directions to show that each cycle has exactly n elements; several exercises, among them 4(e) and 7(a), also use it.
  - id: grp.foundations.order-of-power
    reason: The formula |g^k| = n / gcd(n, k) is used in both proofs of the powers of a power and both proofs of the solutions of x^m = e, in the pair and the example of translation by 8 modulo 12, in the false statements on the order of a power, on the order of a root and on equal orders, and in many exercises; with k = -1 it gives |c^-1| = |c|, for finite order by the formula and for infinite order by its part 2, in the remark after the theorem on a unique involution and in Exercises 16(e) and 17(c).
  - id: grp.foundations.laws-of-exponents
    reason: Powers of powers and products of powers of one element are rewritten with the laws g^a g^b = g^(a+b) and (g^a)^b = g^(ab) throughout.
  - id: grp.foundations.cancellation
    reason: Proof A of the divisibility of |G| cancels x from g^i x = g^j x, and Proof B cancels the product of all the elements.
  - id: grp.foundations.translations-are-bijections
    reason: Proof B of the divisibility of |G| uses that x -> gx is a bijection of G, so that gx_1, ..., gx_N list every element once.
  - id: grp.foundations.generalised-associativity
    reason: Proof B of the divisibility of |G| writes a product of N factors without brackets and reorders it.
  - id: grp.foundations.order-of-conjugate
    reason: The proof that a unique involution is central uses that a conjugate has the same order; Exercise 16(c) uses that |xyx^-1| = |y|.
  - id: grp.foundations.finite-group-is-torsion
    reason: Proof A of the divisibility of |G|, Exercise 12(b) and the false statement on products of elements of finite order need every element of a finite group to have finite order.
  - id: grp.foundations.commuting-powers
    reason: For commuting elements (ab)^k = a^k b^k; used in Exercises 15, 16, 18 and 20, where the elements are powers of one element or commute by hypothesis.
  - id: grp.foundations.eg-orders-of-residues-mod-12
    reason: The first case of the pair takes the orders of the residues modulo 12 from this example's table; the pair recomputes the instances it quotes.
  - id: grp.foundations.eg-quarter-turn-and-shear
    reason: Witness 1 of the false statement on products of elements of finite order takes from it, without proof, that the quarter turn A has order 4 and the shear has infinite order.
  - id: grp.foundations.units-of-a-monoid
    reason: The remark closing the false statement on finite monoids uses that the invertible elements of a monoid form a group.
  - id: grp.foundations.units-mod-n-form-a-group
    reason: The pair and Exercises 7 and 11 work in the residues coprime to n under multiplication, which form a group.
  - id: grp.foundations.even-order-has-involution
    reason: Exercise 17(e) uses its parts 2 and 3, that a finite group has an involution exactly when its order is even, and then an odd number of them.
  - id: grp.zoo.s3
    reason: The witnesses to the false statements about products and about involutions, and Exercises 14 and 16, compute with permutations of three points.
  - id: grp.zoo.v4
    reason: Witness to the false statements that a central involution is unique and that x^m = e has gcd(m, |G|) solutions; Exercise 17(b).
  - id: grp.zoo.q8
    reason: Exercise 17(a) and the false statement on groups of order n use the quaternion group, its one element of order 2 and its six elements of order 4.
  - id: grp.zoo.d4
    reason: Exercise 10 uses a quarter turn and a reflection of the square to show a hypothesis is needed.
  - id: grp.zoo.dn
    reason: Exercise 19 finds pairs of involutions whose product has order n among the symmetries of a regular polygon, modelled as maps of the residues modulo n.
  - id: grp.zoo.circle
    reason: Exercise 8 computes orders of complex roots of unity.
  - id: grp.permutations.cycle-decomposition
    reason: The example of translation by 8 modulo 12 reads the cycles as the cycle decomposition of the eighth power of a 12-cycle.
techniques: [tech.bezout-on-exponents, tech.compare-sizes-to-force-equality, tech.partition-and-compare-sizes, tech.act-on-itself-by-translation, tech.evaluate-a-product-two-ways, tech.transport-structure-along-an-isomorphism, tech.ask-what-the-proof-used, tech.drop-a-hypothesis, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.realise-inside-a-concrete-group, tech.tabulate-and-guess, tech.compute-order-as-lcm, tech.fibres-are-cosets]
connections:
  - from: grp.cosets.lagrange
    rel: generalises
    to: grp.foundations.order-divides-group-order
    reason: The set of powers of g is a subgroup with |g| elements, so Lagrange's theorem for that subgroup gives that |g| divides |G|.
  - from: grp.foundations.order-divides-group-order.proof-cycles-of-translation
    rel: same-idea-as
    to: grp.cosets.lagrange
    reason: The cycles {x, gx, ..., g^(n-1)x} of the proof are the right cosets of the subgroup of powers of g; the proof is Lagrange's argument for that one subgroup, without the word coset.
  - from: grp.foundations.order-divides-group-order.proof-cycles-of-translation
    rel: specialises
    to: grp.actions.orbit-stabiliser
    reason: The cycles are the orbits of the powers of g acting on G by left multiplication; every stabiliser is trivial, so every orbit has |g| elements.
  - from: grp.foundations.subgroups-of-cyclic
    rel: uses
    to: grp.foundations.powers-of-a-power
    reason: In a cyclic group of order n the subgroup generated by g^k equals that generated by g^gcd(n, k), which gives one subgroup for each divisor of n.
  - from: grp.foundations.subgroups-of-cyclic
    rel: uses
    to: grp.foundations.roots-of-identity-among-powers
    reason: The subgroup of order d of a cyclic group of order n is the set of solutions of x^d = e, which this theorem finds and counts.
  - from: grp.foundations.generators-of-cyclic
    rel: uses
    to: grp.foundations.powers-of-a-power
    reason: Part 3 says that g^k has the same powers as g exactly when gcd(n, k) = 1, which is the list of generators of a cyclic group of order n.
  - from: grp.foundations.generators-of-cyclic
    rel: uses
    to: grp.foundations.order-of-power-infinite
    reason: Part 3 says that an element of infinite order has exactly two powers with the same powers as itself, so an infinite cyclic group has exactly two generators.
  - from: grp.foundations.unique-involution-central
    rel: same-idea-as
    to: grp.sylow.normal-iff-unique
    reason: Both say that what is alone of its kind is fixed by conjugation; here the kind is the order of an element, there the order of a subgroup.
  - from: grp.foundations.false-product-of-finite-orders-finite
    rel: contrasts-with
    to: grp.foundations.order-of-commuting-product
    reason: Without commuting the order of ab can be anything, even infinite; for commuting a and b it divides lcm(|a|, |b|).
checks:
  scripts: [checks/order_of_power.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 10 units changed or answered after round 1 (the front matter and introduction, the remark on a unique involution, one false statement, the proof by cycles, Exercises 4, 8, 9, 16, 17 and 20)"}
---

# Orders of powers

Throughout, $G$ is a group with identity $e$, written multiplicatively, and $g \in G$. Powers $g^k$ are defined for every integer $k$ and obey the laws of exponents $g^a g^b = g^{a+b}$ and $(g^a)^b = g^{ab}$ ([[grp.foundations.laws-of-exponents]]). From the lesson [[lesson.grp.foundations.order-of-element]] this lesson takes three main facts (others are cited where they are used): the criterion that $g^k = e$ exactly when $|g|$ divides $k$ ([[grp.foundations.order-of-element]]); that for an element of order $n$, $g^i = g^j$ exactly when $n$ divides $i - j$, so that it has exactly $n$ different powers, $e, g, \dots, g^{n-1}$, while an element of infinite order has its powers pairwise different ([[grp.foundations.distinct-powers]]); and the formula

$$|g^k| = \frac{n}{\gcd(n, k)} \qquad \text{when } |g| = n \text{ is finite}$$

([[grp.foundations.order-of-power]]), which that lesson proves in two ways, together with its part 2: if $g$ has infinite order and $k \ne 0$, then $g^k$ has infinite order. This lesson asks what else the exponent $k$ decides: which powers of $g^k$ there are, which powers of $g$ solve $x^m = e$, what happens for infinite order, and why $|g|$ divides $|G|$.

*The set of powers.* For $x \in G$ write $\langle x \rangle = \lbrace x^m : m \in \mathbb{Z} \rbrace$ for the set of all powers of $x$. A later lesson shows that this set is a subgroup, the subgroup generated by $x$ ([[grp.foundations.generated-subgroup]]); here only the set is used. By [[grp.foundations.distinct-powers]], $\langle x \rangle$ has exactly $|x|$ elements when $|x|$ is finite, and is infinite otherwise. One remark is used again and again: *a power of a power is a power.* If $y = x^a$, then $y^b = x^{ab}$ for every $b$, so $\langle y \rangle \subseteq \langle x \rangle$. In particular $\langle g^k \rangle \subseteq \langle g \rangle$ always, and any two powers of $g$ commute, since $g^a g^b = g^{a+b} = g^b g^a$.

*Arithmetic.* For integers $a, b$, not both $0$, $\gcd(a, b)$ is the greatest positive integer dividing both; it does not change when $a$ or $b$ is replaced by its negative, and $\gcd(a, 0)$ is $a$ for $a \ge 1$. Division with remainder and Bézout's identity (there are integers $u, v$ with $\gcd(a, b) = ua + vb$) are used without proof. Three consequences of Bézout's identity are used often, each with its one-line reason.

- **(E)** If $a$ divides $bc$ and $\gcd(a, b) = 1$, then $a$ divides $c$. *Reason:* from $1 = ua + vb$, $c = uac + vbc$ is a sum of two multiples of $a$.
- **(S)** If $c \ge 1$ then $\gcd(ca, cb) = c \gcd(a, b)$. *Reason:* with $t = \gcd(a, b) = ua + vb$, the number $ct$ divides $ca$ and $cb$, and every common divisor of $ca$ and $cb$ divides $u \cdot ca + v \cdot cb = ct$, so is at most $ct$.
- **(C)** If $d = \gcd(a, b)$ then $\gcd(a/d, b/d) = 1$. *Reason:* divide $d = ua + vb$ by $d$ to get $1 = u(a/d) + v(b/d)$; a common divisor of $a/d$ and $b/d$ divides $1$.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-orders-of-powers-mod-12-and-mod-13 check=attacked,script -->
**Pair (the multiples of $1$ modulo $12$ and the powers of $2$ modulo $13$).**

*First case.* In the residues modulo $12$ under addition, the identity is $0$ and the "power" $g^k$ of an element is the multiple $kg$. The residue $1$ has order $12$, and every residue $k$ is the multiple $k \cdot 1$. The orders were computed in [[grp.foundations.eg-orders-of-residues-mod-12]]: the residue $k$ has order the least $m \ge 1$ with $12 \mid mk$. For instance $8$ has multiples $8, 16 \equiv 4, 24 \equiv 0$, so it has order $3$, and its set of multiples is $\lbrace 0, 8, 4 \rbrace$; the residue $4$ has multiples $4, 8, 12 \equiv 0$, the same set.

*Second case.* In the units modulo $13$ under multiplication ([[grp.foundations.units-mod-n-form-a-group]]; every residue $1, \dots, 12$ is coprime to the prime $13$), take the powers of $2$. Each is twice the one before, reduced modulo $13$:

$$2^0, 2^1, \dots, 2^{11} \equiv 1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, \qquad 2^{12} \equiv 2 \cdot 7 = 14 \equiv 1 .$$

The twelve values are different, so $2$ has order $12$, and every unit modulo $13$ is a power of $2$. Orders found directly: $3 = 2^4$ has powers $3, 9, 27 \equiv 1$, so order $3$; $12 = 2^6$ squares to $144 \equiv 1$, so order $2$; $8 = 2^3$ has powers $8, 64 \equiv 12, 96 \equiv 5, 40 \equiv 1$, so order $4$. The powers of $9 = 2^8$ are $9, 81 \equiv 3, 27 \equiv 1$, the same set $\lbrace 1, 3, 9 \rbrace$ as the powers of $3 = 2^4$. The powers of $5 = 2^9$ are $5, 25 \equiv 12, 60 \equiv 8, 40 \equiv 1$, the same set as the powers of $8 = 2^3$.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| order of the residue $k$ modulo 12 | 1 | 12 | 6 | 4 | 3 | 12 | 2 | 12 | 3 | 4 | 6 | 12 |
| $2^k$ modulo 13 | 1 | 2 | 4 | 8 | 3 | 6 | 12 | 11 | 9 | 5 | 10 | 7 |
| order of $2^k$ modulo 13 | 1 | 12 | 6 | 4 | 3 | 12 | 2 | 12 | 3 | 4 | 6 | 12 |

*What do the two cases share? What decides the order of the $k$-th entry, and which entries have the same set of powers?*

<details>
<summary>What they share</summary>

In each case we start with an element of order $12$ (the residue $1$ or the unit $2$), and the $k$-th entry is its $k$-th power. The order of the $k$-th entry depends only on $k$, and in both rows it is $12 / \gcd(12, k)$: that is [[grp.foundations.order-of-power]]. The set of powers of the $k$-th entry depends only on $\gcd(12, k)$: $k = 4$ and $k = 8$ (both with $\gcd$ $4$) give the same set, as do $k = 3$ and $k = 9$ (both with $\gcd$ $3$). The entries whose powers are everything are those with $k = 1, 5, 7, 11$, coprime to $12$. Nothing about addition or multiplication was used: only that the element has order $12$. The rule sending $k$ to $2^k$ matches the two groups and turns sums into products (they are isomorphic, [[grp.foundations.isomorphic-groups]]), but the theorems below explain the agreement without it.

</details>

## Statements

<!-- unit: kind=theorem id=grp.foundations.powers-of-a-power check=attacked -->
**Theorem (the powers of a power).** Let $g \in G$ have finite order $n$, let $k$ be an integer and let $d = \gcd(n, k)$.

1. $\langle g^k \rangle = \langle g^d \rangle$, and this set has exactly $n/d$ elements.
2. For integers $j$ and $k$ the following are equivalent: $\langle g^j \rangle = \langle g^k \rangle$; $\gcd(n, j) = \gcd(n, k)$; $|g^j| = |g^k|$. So two powers of $g$ have the same set of powers exactly when they have the same order.
3. The following are equivalent: (a) $\gcd(n, k) = 1$; (b) $|g^k| = n$; (c) $g$ is a power of $g^k$; (d) $\langle g^k \rangle = \langle g \rangle$.
4. For every $x \in G$, of finite or infinite order, $\langle x^{-1} \rangle = \langle x \rangle$.

Part 3 says exactly which powers of $g$ can take the place of $g$: the $g^k$ with $k$ coprime to $n$. The lesson [[lesson.grp.foundations.generators-and-totient]] counts them. Part 4 needs no hypothesis on the order; the analogue of part 3 for infinite order is [[grp.foundations.order-of-power-infinite]].

<!-- unit: kind=theorem id=grp.foundations.roots-of-identity-among-powers check=attacked -->
**Theorem (the solutions of $x^m = e$ among the powers of $g$).** Let $g \in G$ have finite order $n$, let $m$ be an integer and let $d = \gcd(m, n)$. Among the $n$ powers of $g$ exactly $d$ satisfy $x^m = e$, namely

$$e, \; g^{n/d}, \; g^{2n/d}, \; \dots, \; g^{(d-1)n/d} ,$$

which are the powers of $g^{n/d}$, an element of order $d$. They are also exactly the powers $x$ of $g$ with $x^d = e$.

Two cases: if $\gcd(m, n) = 1$, the only power of $g$ with $x^m = e$ is $e$; if $m$ is a positive divisor of $n$, exactly $m$ powers of $g$ satisfy $x^m = e$. For $m = 0$ the formula gives $d = n$: every power satisfies $x^0 = e$. The theorem counts solutions among the powers of one element only; in the whole group the count can be different ([[grp.foundations.false-solutions-of-x-to-the-m-count-gcd]]).

<!-- unit: kind=theorem id=grp.foundations.order-of-power-infinite check=attacked -->
**Theorem (the powers of an element of infinite order).** Let $g \in G$ have infinite order and let $j, k$ be integers.

1. If $k \ne 0$, then $g^k$ has infinite order. (This is also part 2 of [[grp.foundations.order-of-power]].)
2. $\langle g^j \rangle = \langle g^k \rangle$ if and only if $j = k$ or $j = -k$.
3. In particular $g$ is a power of $g^k$ if and only if $k = 1$ or $k = -1$. So $g$ and $g^{-1}$ are the only powers of $g$ whose sets of powers are all of $\langle g \rangle$.

Set against part 3 of [[grp.foundations.powers-of-a-power]]: for finite order $n$ there are as many such powers as integers $k$ with $0 \le k < n$ coprime to $n$, which is more than two once $n = 5$ or $n \ge 7$.

<!-- unit: kind=theorem id=grp.foundations.order-divides-group-order check=attacked -->
**Theorem (the order of an element divides the order of the group).** Let $G$ be a finite group and $g \in G$. Then $|g|$ divides $|G|$, and $g^{|G|} = e$.

The two conclusions are equivalent by the criterion of [[grp.foundations.order-of-element]]. Finiteness of $G$ is needed for $|G|$ to be a number at all. The group axioms are used through cancellation; for a finite monoid the conclusion fails ([[grp.foundations.false-power-of-size-is-neutral-in-a-monoid]]). The proofs below use no cosets.

<!-- unit: kind=theorem id=grp.foundations.unique-involution-central check=attacked -->
**Theorem (a unique involution is central).** Let $G$ be a group, finite or infinite, that has exactly one involution $t$ (an element of order $2$). Then $xt = tx$ for every $x \in G$.

The proof uses only that $t$ is the one element of its order. Stated that way the theorem gains nothing: an element $c$ of order $d \ge 3$, or of infinite order, is never the only one of its order, since $c^{-1} \ne c$ (otherwise $c^2 = e$, and $|c|$ would be $1$ or $2$) and $|c^{-1}| = |c|$ by [[grp.foundations.order-of-power]] with $k = -1$ (for finite order $n$, $|c^{-1}| = n/\gcd(n, -1) = n$; for infinite order, its part 2). So orders $1$ and $2$ are the only cases, and order $1$ is the identity. The next case, an element alone with its inverse in its order, does not force commuting ([[grp.foundations.false-element-with-only-its-inverse-is-central]]).

## Proofs

<!-- unit: kind=proof id=grp.foundations.powers-of-a-power.proof-bezout of=grp.foundations.powers-of-a-power check=attacked -->
**Proof A: write each of $g^k$ and $g^d$ as a power of the other.**

*Idea.* Since $d$ divides $k$, $g^k$ is a power of $g^d$; Bézout's identity $d = un + vk$ makes $g^d = (g^k)^v$ a power of $g^k$. Elements that are powers of each other have the same set of powers.

*Part 1.* Since $d$ divides $k$, $g^k = (g^d)^{k/d}$ by the laws of exponents, so $g^k \in \langle g^d \rangle$, and a power of a power is a power: $\langle g^k \rangle \subseteq \langle g^d \rangle$. By Bézout's identity there are integers $u, v$ with $d = un + vk$. Then

$$g^d = g^{un} g^{vk} = (g^n)^u (g^k)^v = e^u (g^k)^v = (g^k)^v ,$$

so $g^d \in \langle g^k \rangle$ and $\langle g^d \rangle \subseteq \langle g^k \rangle$. Hence $\langle g^k \rangle = \langle g^d \rangle$. Its number of elements is $|g^d|$ by [[grp.foundations.distinct-powers]], and $|g^d| = n / \gcd(n, d) = n/d$ by [[grp.foundations.order-of-power]], since $d$ divides $n$ and so $\gcd(n, d) = d$.

*Part 2.* If $\gcd(n, j) = \gcd(n, k) = c$, part 1 gives $\langle g^j \rangle = \langle g^c \rangle = \langle g^k \rangle$. Conversely, if $\langle g^j \rangle = \langle g^k \rangle$ the two sets have the same number of elements, so by part 1 $n / \gcd(n, j) = n / \gcd(n, k)$, and the two $\gcd$s are equal. Finally $|g^j| = n/\gcd(n, j)$ and $|g^k| = n / \gcd(n, k)$ by [[grp.foundations.order-of-power]], so equal orders and equal $\gcd$s are the same condition.

*Part 3.* (a) and (b) are equivalent by [[grp.foundations.order-of-power]]. (a) implies (d) by part 1 with $d = 1$. (d) implies (c) because $g \in \langle g \rangle$. (c) implies (a): if $g$ is a power of $g^k$, then $\langle g \rangle \subseteq \langle g^k \rangle$, and $\langle g^k \rangle \subseteq \langle g \rangle$ always; so the two sets are equal, and counting with part 1 gives $n = n/\gcd(n, k)$, that is, $\gcd(n, k) = 1$.

*Part 4.* By the laws of exponents $(x^{-1})^m = x^{-m}$ for every integer $m$. As $m$ runs through the integers so does $-m$, so the powers of $x^{-1}$ are exactly the powers of $x$. $\blacksquare$

*Uses.* `grp.foundations.laws-of-exponents`, Bézout's identity, [[grp.foundations.distinct-powers]], [[grp.foundations.order-of-power]].
*Packaging.* Direct: two inclusions for part 1; the other parts follow by counting.

<!-- unit: kind=proof id=grp.foundations.powers-of-a-power.proof-count-the-powers of=grp.foundations.powers-of-a-power check=attacked -->
**Proof B of part 1: one inclusion and a count.**

*Idea.* $\langle g^k \rangle \subseteq \langle g^d \rangle$ is the easy inclusion. Both sets are finite and have the same number of elements, because $g^k$ and $g^d$ have the same order; so the inclusion is an equality.

*Proof.* As in Proof A, $g^k = (g^d)^{k/d}$, so $\langle g^k \rangle \subseteq \langle g^d \rangle$. By [[grp.foundations.distinct-powers]] the two sets have $|g^k|$ and $|g^d|$ elements. By [[grp.foundations.order-of-power]], $|g^k| = n/\gcd(n, k) = n/d$, and $|g^d| = n/\gcd(n, d) = n/d$, since $d$ divides $n$. A subset of a finite set with as many elements as the set is the whole set. So $\langle g^k \rangle = \langle g^d \rangle$, with $n/d$ elements. Parts 2, 3 and 4 then follow as in Proof A, which used only part 1, the formula for the order and counting. $\blacksquare$

*Uses.* `grp.foundations.laws-of-exponents`, [[grp.foundations.distinct-powers]], [[grp.foundations.order-of-power]].
*Packaging.* Direct: an inclusion between finite sets of equal size.

**Comparing the two proofs.** They are different ideas. Proof A builds the reverse inclusion by hand: it names an exponent $v$, from Bézout's identity, with $g^d = (g^k)^v$. Proof B names nothing; it lets a count force the reverse inclusion, and the count rests on the formula for $|g^k|$, whose own proofs use Bézout's identity, so Bézout is hidden rather than avoided. Proof A generalises in one direction that Proof B does not: it never used that $n$ is the *least* positive exponent, only that $g^n = e$. So for any $x$ and any $N$ with $x^N = e$, the sets $\langle x^k \rangle$ and $\langle x^{\gcd(N, k)} \rangle$ are equal. Proof B needs the exact order to count. Proof B is the pattern of many later arguments: prove the easy inclusion and compare sizes.

<!-- unit: kind=proof id=grp.foundations.roots-of-identity-among-powers.proof-count-multiples of=grp.foundations.roots-of-identity-among-powers check=attacked -->
**Proof A: solve $n \mid jm$ for $j$.**

*Idea.* Write the power as $g^j$ with $0 \le j < n$. Then $(g^j)^m = e$ means $n \mid jm$; cancelling the common factor $d$ leaves a coprime divisor, which must divide $j$. Count the multiples of $n/d$ below $n$.

*Proof.* By [[grp.foundations.distinct-powers]] every power of $g$ is $g^j$ for exactly one $j$ with $0 \le j \le n - 1$. Write $n = d n'$ and $m = d m'$; by (C), $\gcd(n', m') = 1$. (If $m = 0$ then $d = n$, $n' = 1$ and $m' = 0$, and $\gcd(1, 0) = 1$.) For such $j$, by the laws of exponents and the criterion of [[grp.foundations.order-of-element]],

$$(g^j)^m = e \iff g^{jm} = e \iff d n' \mid j d m' \iff n' \mid j m' \iff n' \mid j .$$

The third step divides by $d \ge 1$. The last step is (E) in one direction, since $\gcd(n', m') = 1$, and is immediate in the other. The $j$ with $0 \le j \le n - 1$ divisible by $n' = n/d$ are $j = i n/d$ for $i = 0, 1, \dots, d - 1$: there are $d$ of them, and the corresponding powers are $(g^{n/d})^i$. By [[grp.foundations.order-of-power]], $g^{n/d}$ has order $n/\gcd(n, n/d) = n/(n/d) = d$, so by [[grp.foundations.distinct-powers]] these $d$ elements are all the powers of $g^{n/d}$.

The same computation with $d$ in place of $m$ (which is allowed, since $\gcd(d, n) = d$) gives the same set, so the solutions of $x^m = e$ and of $x^d = e$ among the powers of $g$ coincide. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], [[grp.foundations.distinct-powers]], [[grp.foundations.order-of-power]], (C) and (E).
*Packaging.* Direct: the solution set is computed as a set of exponents.

<!-- unit: kind=proof id=grp.foundations.roots-of-identity-among-powers.proof-reduce-to-a-divisor of=grp.foundations.roots-of-identity-among-powers check=attacked -->
**Proof B: replace $m$ by $\gcd(m, n)$, then solve for a divisor.**

*Idea.* Every power of $g$ already satisfies $x^n = e$. So, by Bézout, $x^m = e$ forces $x^{\gcd(m, n)} = e$: the exponent may be replaced by a divisor $d$ of $n$, where the equation is solved by plain division.

*Step 1: the exponent can be replaced by $d$.* Let $x = g^j$ be a power of $g$. Then $x^n = (g^n)^j = e$. By Bézout's identity $d = um + vn$ for some integers $u, v$. If $x^m = e$, then

$$x^d = (x^m)^u (x^n)^v = e .$$

Conversely, if $x^d = e$ then $x^m = (x^d)^{m/d} = e$, since $d$ divides $m$. So among the powers of $g$, the solutions of $x^m = e$ are those of $x^d = e$.

*Step 2: a divisor of $n$.* Let $h = g^{n/d}$. Then $h^d = g^n = e$, so every power of $h$ solves $x^d = e$. Conversely let $x = g^j$ with $x^d = e$. By the criterion of [[grp.foundations.order-of-element]], $n$ divides $jd$: $jd = qn$ for some integer $q$. Dividing by $d$, $j = q (n/d)$, so $x = (g^{n/d})^q = h^q$. Hence the solutions are exactly the powers of $h$. By [[grp.foundations.order-of-power]] in the divisor case, $|h| = n/(n/d) = d$, so by [[grp.foundations.distinct-powers]] there are exactly $d$ of them, $e, h, \dots, h^{d-1}$, which are the elements listed in the statement. $\blacksquare$

*Uses.* `grp.foundations.laws-of-exponents`, Bézout's identity, [[grp.foundations.order-of-element]], [[grp.foundations.order-of-power]], [[grp.foundations.distinct-powers]].
*Packaging.* Direct, in two steps: a reduction, then the special case.

**Comparing the two proofs.** Proof A works with exponents throughout and needs the coprimality lemma (E) to cancel $m'$ from $n' \mid j m'$. Proof B avoids (E): it uses Bézout's identity on the *element* $x$, with the two relations $x^m = e$ and $x^n = e$, and after that only divides one integer by another. What Proof B shows that Proof A hides is the reason the answer depends on $\gcd(m, n)$ and not on $m$: inside the powers of $g$ the exponent $n$ is free, so $m$ may be traded for any number of the form $um + vn$. That move generalises: in any group whose elements all satisfy $x^N = e$, the equations $x^m = e$ and $x^{\gcd(m, N)} = e$ have the same solutions. Proof A shows where the solutions lie more directly: at the exponents that are multiples of $n/d$.

<!-- unit: kind=proof id=grp.foundations.order-of-power-infinite.proof-distinct-powers of=grp.foundations.order-of-power-infinite check=attacked -->
**Proof: an equation between powers of $g$ is an equation between exponents.**

*Idea.* When $g$ has infinite order, $g^a = g^b$ forces $a = b$ ([[grp.foundations.distinct-powers]]). So every statement about powers of $g$ becomes a statement about integers: $g^{km} = e$ means $km = 0$, and $g = g^{km}$ means $km = 1$.

*Part 1.* Let $k \ne 0$. If $(g^k)^m = e$ then $g^{km} = g^0$, so $km = 0$, and $m = 0$ because $k \ne 0$. So $g^k$ has no positive exponent: its order is infinite.

*Part 2.* If $j = k$ there is nothing to prove. If $j = -k$, then $\langle g^{-k} \rangle = \langle g^k \rangle$ by part 4 of [[grp.foundations.powers-of-a-power]] applied to $x = g^k$. Conversely suppose $\langle g^j \rangle = \langle g^k \rangle$. If $k = 0$ this set is $\lbrace e \rbrace$, so $g^j = e = g^0$ and $j = 0 = k$; likewise if $j = 0$ then $k = 0$. Otherwise $g^j \in \langle g^k \rangle$ and $g^k \in \langle g^j \rangle$: there are integers $a, b$ with $g^j = g^{ka}$ and $g^k = g^{jb}$. Since the powers of $g$ are pairwise different, $j = ka$ and $k = jb$, so $j = jab$, and $ab = 1$ because $j \ne 0$. The only integers with product $1$ are $a = b = 1$ and $a = b = -1$, so $j = k$ or $j = -k$.

*Part 3.* $g$ is a power of $g^k$ exactly when $\langle g \rangle \subseteq \langle g^k \rangle$; since $\langle g^k \rangle \subseteq \langle g \rangle$ always, this means $\langle g^k \rangle = \langle g^1 \rangle$, which by part 2 means $k = 1$ or $k = -1$. $\blacksquare$

*Uses.* [[grp.foundations.distinct-powers]] (part 2), `grp.foundations.laws-of-exponents`, part 4 of [[grp.foundations.powers-of-a-power]].
*Packaging.* Direct; part 2 splits into the case of a zero exponent and the general case.

This is the only proof given. Another packaging of the same idea: the map $m \mapsto g^m$ from the integers to $\langle g \rangle$ is a bijection that turns sums into products, so $\langle g^k \rangle$ corresponds to the set of multiples of $k$, and the multiples of $k$ are all the integers exactly when $k = \pm 1$. That is transport of structure along the bijection, and the computation is the one above.

<!-- unit: kind=proof id=grp.foundations.order-divides-group-order.proof-cycles-of-translation of=grp.foundations.order-divides-group-order check=attacked -->
**Proof A: the cycles of left multiplication by $g$.**

*Idea.* Apply $x \mapsto gx$ again and again. Starting from any $x$, the walk $x, gx, g^2 x, \dots$ returns to $x$ after exactly $n = |g|$ steps and visits $n$ different elements. Different walks never meet, so $G$ is cut into pieces of $n$ elements each.

*Proof.* Let $n = |g|$, which is finite by [[grp.foundations.finite-group-is-torsion]]. For $x \in G$ let $C(x) = \lbrace g^i x : i \in \mathbb{Z} \rbrace$, the *cycle* of $x$.

*Each cycle has exactly $n$ elements.* For integers $i, j$, cancelling $x$ on the right ([[grp.foundations.cancellation]]) shows that $g^i x = g^j x$ if and only if $g^i = g^j$, which by [[grp.foundations.distinct-powers]] holds if and only if $n$ divides $i - j$. So $x, gx, \dots, g^{n-1} x$ are $n$ different elements, and every $g^i x$ equals $g^r x$ where $r$ is the remainder of $i$ on division by $n$. Hence $C(x) = \lbrace x, gx, \dots, g^{n-1} x \rbrace$ has exactly $n$ elements. Also $x = g^0 x \in C(x)$.

*Two cycles that meet are equal.* Suppose $C(x)$ and $C(y)$ have an element in common, $g^i x = g^j y$. Multiplying on the left by $g^{-j}$ gives $y = g^{i-j} x$. Then every element of $C(y)$ is $g^l y = g^{l + i - j} x \in C(x)$, so $C(y) \subseteq C(x)$. By the same argument with $x$ and $y$ exchanged, using $x = g^{j-i} y$, $C(x) \subseteq C(y)$.

*Conclusion.* Every element lies in its own cycle, and two different cycles are disjoint. So the different cycles split $G$ into disjoint pieces, each with $n$ elements. If there are $c$ of them, $|G| = cn$. So $n$ divides $|G|$, and $g^{|G|} = (g^n)^c = e$. $\blacksquare$

*Uses.* [[grp.foundations.finite-group-is-torsion]], [[grp.foundations.cancellation]], [[grp.foundations.distinct-powers]], `grp.foundations.laws-of-exponents`.
*Packaging.* Direct: a partition into pieces of equal size.

The cycles are the cycles of the permutation $x \mapsto gx$ of $G$ ([[grp.foundations.translations-are-bijections]]); [[grp.foundations.eg-translation-by-8-modulo-12]] and [[grp.foundations.eg-cycles-of-left-multiplication-in-s3]] draw them.

<!-- unit: kind=proof id=grp.foundations.order-divides-group-order.proof-product-of-all-elements of=grp.foundations.order-divides-group-order check=attacked -->
**Proof B, for abelian groups only: multiply all the elements together.**

*Idea.* Multiplying every element of $G$ by $g$ only reorders $G$. In an abelian group the product of all the elements does not depend on the order of the factors, so the product $P$ of all elements equals the product of all the $gx$, which is $g^{|G|} P$.

*Scope.* This proves the theorem only when $G$ is abelian. Commutativity is used at the two places marked (i) and (ii).

*A preliminary fact.* In an abelian group, a product of finitely many factors does not depend on their order. By [[grp.foundations.generalised-associativity]] brackets can be dropped. Exchanging two neighbouring factors does not change the product: $\cdots (x_i x_{i+1}) \cdots = \cdots (x_{i+1} x_i) \cdots$, by associativity and $x_i x_{i+1} = x_{i+1} x_i$. Any reordering of a finite list is reached by a sequence of exchanges of neighbours (move the factor wanted first to the front one place at a time, then do the same with the rest of the list).

*Proof.* Let $G$ be finite and abelian, list its elements as $x_1, \dots, x_N$ with $N = |G|$, and put $P = x_1 x_2 \cdots x_N$. The map $x \mapsto gx$ is a bijection of $G$ ([[grp.foundations.translations-are-bijections]]), so $g x_1, \dots, g x_N$ is a list of all the elements of $G$, each once, in some order. (i) By the preliminary fact, their product is $P$:

$$P = (g x_1)(g x_2) \cdots (g x_N) .$$

(ii) By the preliminary fact again, the $N$ factors $g$ can be moved to the front:

$$(g x_1)(g x_2) \cdots (g x_N) = g^N x_1 x_2 \cdots x_N = g^N P .$$

So $P = g^N P$, that is $eP = g^N P$, and cancelling $P$ on the right ([[grp.foundations.cancellation]]) gives $g^N = e$. By the criterion of [[grp.foundations.order-of-element]], $|g|$ divides $N$. $\blacksquare$

*Uses.* [[grp.foundations.generalised-associativity]], [[grp.foundations.translations-are-bijections]], [[grp.foundations.cancellation]], [[grp.foundations.order-of-element]], and that $G$ is abelian.
*Packaging.* Direct: one product evaluated in two ways.

**Comparing the two proofs.** Proof A proves $|g| \mid |G|$ first and deduces $g^{|G|} = e$; Proof B proves $g^{|G|} = e$ first and deduces the divisibility. Proof A works in every finite group. Proof B needs commutativity at both marked steps: in $S_3$ the product of the six elements depends on the order in which they are taken, so step (i) has no meaning there, and step (ii) moves factors past one another. The theorem is still true for non-abelian groups; only this argument fails. What each shows: Proof A shows the structure behind the number, a partition of $G$ into cycles of length $|g|$, which are the right cosets of $\langle g \rangle$; that is the argument of Lagrange's theorem ([[grp.cosets.lagrange]]) and of the orbit–stabiliser theorem for a free action ([[grp.actions.orbit-stabiliser]]), and it is the proof that generalises. Proof B is the classical number-theoretic proof of Euler's theorem (Exercise 11, in the units modulo $n$, which form an abelian group), and it also introduces the product of all the elements of an abelian group, a quantity worth knowing for its own sake: Wilson's theorem ([[grp.foundations.wilson-theorem]]) computes it in the units modulo a prime.

<!-- unit: kind=proof id=grp.foundations.unique-involution-central.proof-conjugate-has-the-same-order of=grp.foundations.unique-involution-central check=attacked -->
**Proof: a conjugate of the involution is an involution.**

*Idea.* Conjugating by $x$ keeps orders. So $x t x^{-1}$ is again an involution, and there is only one.

*Proof.* Let $x \in G$. By [[grp.foundations.order-of-conjugate]], $|x t x^{-1}| = |t| = 2$, so $x t x^{-1}$ is an involution. Since $t$ is the only involution of $G$, $x t x^{-1} = t$. Multiplying on the right by $x$ gives $xt = tx$. $\blacksquare$

*Uses.* [[grp.foundations.order-of-conjugate]].
*Packaging.* Direct.

Only one idea is given. Any proof has to produce an involution from $t$ and $x$ and compare it with $t$, and the conjugate is the natural one; the same argument is set as Exercise 11 of [[lesson.grp.foundations.order-of-element]]. The proof uses nothing about $t$ except that it is the only element of its order, which is why the statement generalises, but only formally (see the statement).

## Examples and false neighbours

<!-- unit: kind=example id=grp.foundations.eg-powers-of-an-element-of-order-100 check=attacked,script -->
**Example (an element of order 100).** Let $|g| = 100$.

- $g^{35}$: $\gcd(100, 35) = 5$, so $|g^{35}| = 100/5 = 20$, and $\langle g^{35} \rangle = \langle g^5 \rangle$ by [[grp.foundations.powers-of-a-power]]. Explicitly, $5 = 3 \cdot 35 - 100$, so $g^5 = (g^{35})^3 (g^{100})^{-1} = (g^{35})^3$.
- The $k$ with $0 \le k \le 99$ and $|g^k| = 10$: we need $\gcd(100, k) = 10$, that is $k = 10r$ with $0 \le r \le 9$ and $\gcd(10r, 100) = 10 \gcd(r, 10) = 10$ by (S), so $\gcd(r, 10) = 1$: $r = 1, 3, 7, 9$, and $k = 10, 30, 70, 90$. All four have the same set of powers, $\langle g^{10} \rangle$, with $10$ elements.
- The powers $x$ of $g$ with $x^{15} = e$: $\gcd(15, 100) = 5$, so by [[grp.foundations.roots-of-identity-among-powers]] they are the five powers of $g^{20}$: $e, g^{20}, g^{40}, g^{60}, g^{80}$.
- The $k$ with $0 \le k \le 99$ for which $g$ is a power of $g^k$: those coprime to $100$, that is, odd and not divisible by $5$. Among $0, \dots, 99$ there are $50$ odd numbers, of which $10$ are divisible by $5$, so there are $40$.

<!-- unit: kind=example id=grp.foundations.eg-translation-by-8-modulo-12 check=attacked,script -->
**Example (the cycles of translation by 8 modulo 12).** In the residues modulo $12$ under addition, let $g = 8$, of order $3$ (pair above). The cycles of Proof A of [[grp.foundations.order-divides-group-order]] are the sets $\lbrace x, x + 8, x + 16 \rbrace$ reduced modulo $12$:

$$\lbrace 0, 8, 4 \rbrace, \quad \lbrace 1, 9, 5 \rbrace, \quad \lbrace 2, 10, 6 \rbrace, \quad \lbrace 3, 11, 7 \rbrace .$$

Four cycles of three elements each: $12 = 4 \cdot 3$. The same picture read as permutations: the map $x \mapsto x + 1$ is a single cycle through all twelve residues, a $12$-cycle $\sigma$, and $x \mapsto x + 8$ is its power $\sigma^8$. The cycle decomposition of $\sigma^8$ ([[grp.permutations.cycle-decomposition]]) consists of the four $3$-cycles above. In general, for $1 \le k \le n$, translation by $k$ modulo $n$ splits the residues into $\gcd(n, k)$ cycles of length $n / \gcd(n, k)$: every cycle has as many elements as the order of the residue $k$, which is $n/\gcd(n, k)$ by [[grp.foundations.order-of-power]], and the cycles partition the $n$ residues.

<!-- unit: kind=example id=grp.foundations.eg-cycles-of-left-multiplication-in-s3 check=attacked,script -->
**Example (the cycles in $S_3$, which is not abelian).** Permutations of $\lbrace 1, 2, 3 \rbrace$ compose right to left. Let $c = (1\,2\,3)$, of order $3$, and $a = (1\,2)$, of order $2$. The elements of $S_3$ are $e, c, c^2, a, ca, c^2 a$, where $ca = (1\,3)$ and $c^2 a = (2\,3)$.

- The cycles of $x \mapsto cx$: $\lbrace e, c, c^2 \rbrace$ and $\lbrace a, ca, c^2 a \rbrace$. Two cycles of length $3$; $6 = 2 \cdot 3$.
- The cycles of $x \mapsto ax$: $\lbrace e, a \rbrace$, $\lbrace c, ac \rbrace$ and $\lbrace c^2, a c^2 \rbrace$, where $ac = (2\,3)$ and $ac^2 = (1\,3)$. Three cycles of length $2$; $6 = 3 \cdot 2$.

Proof A works here although $S_3$ is not abelian. Proof B does not apply; the two products $c \cdot a = (1\,3)$ and $a \cdot c = (2\,3)$ show that already a product of two elements depends on the order of the factors.

<!-- unit: kind=example id=grp.foundations.eg-powers-of-two-in-the-rationals check=attacked -->
**Example (the powers of $2$ in the non-zero rationals).** In the non-zero rationals under multiplication, $2$ has infinite order: $2^k > 1$ for $k \ge 1$, by induction ($2^{k+1} = 2 \cdot 2^k > 2^k$). So by [[grp.foundations.order-of-power-infinite]] every power $2^k$ with $k \ne 0$ has infinite order, and $2$ is a power of $2^k$ only for $k = 1$ and $k = -1$: the powers of $1/2$ are the powers of $2$, while the powers of $4$ are the $4^m = 2^{2m}$, which miss $2$. Directly: $2 = 4^m$ would mean $2^{2m - 1} = 1$, impossible since $2m - 1 \ne 0$. In the integers under addition the same theorem says that the multiples of $k$ are all the integers only for $k = \pm 1$.

<!-- unit: kind=false-statement id=grp.foundations.false-order-of-power-is-quotient check=attacked,script -->
**False: "if $|g| = n$, then every power $g^k$ with $0 < k < n$ also has order $n$."**

A related false formula, $|g^k| = n/k$, is treated in [[grp.foundations.false-order-of-power-is-n-over-k]].

*Why it is tempting.* For $n$ prime it is true, and the first examples of finite order (residues modulo a prime, rotations by $2\pi/p$) have prime order. It also looks like a consequence of the minimality of $n$.

*Witness.* The residue $1$ modulo $4$ under addition has order $4$, and its multiple $2$ has order $2$, since $2 + 2 \equiv 0$. This is the smallest witness: for $n = 1$ there is no such $k$, and for $n = 2, 3$, which are prime, the statement holds.

*Where the argument fails.* The tempting argument: if $(g^k)^m = e$ then $n \mid km$; since $0 < k < n$, $n$ does not divide $k$, so $n$ divides $m$. The last step is (E) with $\gcd(n, k) = 1$, and that hypothesis is missing. "$n \mid km$ and $n \nmid k$ imply $n \mid m$" holds for all integers $k$ and $m$ exactly when $n = 1$ or $n$ is prime (for $n = 1$ it holds because $1 \nmid k$ never happens). By [[grp.foundations.order-of-power]] the statement holds for a given $n$ exactly when every $k$ with $0 < k < n$ is coprime to $n$, that is, when $n = 1$ or $n$ is prime.

<!-- unit: kind=false-statement id=grp.foundations.false-order-of-root check=attacked,script -->
**False: "if $k \ge 1$ and $g^k$ has order $m$, then $g$ has order $km$."**

*Why it is tempting.* It reverses the true rule "if $|g| = km$ then $|g^k| = m$" (Exercise 8 of [[lesson.grp.foundations.order-of-element]]), and it holds whenever $k$ divides $|g|$.

*Witness.* The residue $1$ modulo $3$ under addition has order $3$; its double $2$ also has order $3$. With $k = 2$ and $m = 3$, the statement would give $|1| = 6$.

*Where the argument fails.* From $|g^k| = m$ one gets $g^{km} = (g^k)^m = e$, so $|g|$ is finite and divides $km$, by the criterion of [[grp.foundations.order-of-element]]; the step from "$g^{km} = e$" to "$|g| = km$" is the error of [[grp.foundations.false-kth-power-trivial-means-order-k]]. The truth: with $n = |g|$, $m = n / \gcd(n, k)$, so $n = m \gcd(n, k)$, which equals $km$ exactly when $\gcd(n, k) = k$, that is, when $k$ divides $n$.

<!-- unit: kind=false-statement id=grp.foundations.false-same-order-same-power check=attacked,script -->
**False: "if $g^j$ and $g^k$ have the same order, then $g^j = g^k$ or $g^j = g^{-k}$."**

*Why it is tempting.* It holds for every $j, k$ when $|g|$ is $1, 2, 3, 4$ or $6$, which covers most of the small examples one computes first; and $g^k$ and $g^{-k}$ always have the same order.

*Witness.* The residue $1$ modulo $5$ under addition: $1$ and $2$ both have order $5$, but $2$ is neither $1$ nor $-1 \equiv 4$.

*Where the argument fails.* Equal orders give $\gcd(5, j) = \gcd(5, k)$, which by part 2 of [[grp.foundations.powers-of-a-power]] gives equal *sets of powers*, $\langle g^j \rangle = \langle g^k \rangle$. Inside that set there can be more than two elements of the top order: as many as there are $r$ with $0 \le r < d$ coprime to $d$, where $d$ is the common order (Exercise 9). That number is at most $2$ exactly when $d$ is $1, 2, 3, 4$ or $6$. For two elements that are not powers of one element even the sets of powers can differ: in [[grp.zoo.v4]] the three involutions have the same order and three different sets of powers.

<!-- unit: kind=false-statement id=grp.foundations.false-order-of-product-divides-lcm check=attacked,script -->
**False: "$|ab|$ divides the least common multiple of $|a|$ and $|b|$."**

*Why it is tempting.* It is true when $ab = ba$, and in the residues modulo $n$ under addition every pair commutes.

*Witness.* In $S_3$ ([[grp.zoo.s3]]), with composition right to left, $a = (1\,2)$ and $b = (2\,3)$ have order $2$, and $ab$ sends $1 \mapsto a(b(1)) = a(1) = 2$, $2 \mapsto a(3) = 3$, $3 \mapsto a(2) = 1$, so $ab = (1\,2\,3)$, of order $3$. The least common multiple is $2$, and $3$ does not divide $2$.

*Where the argument fails.* With $L$ the least common multiple, the tempting argument says $(ab)^L = a^L b^L = e$. The first equality regroups $abab \cdots ab$ as $aa \cdots a \, bb \cdots b$, which needs $ab = ba$ ([[grp.foundations.commuting-powers]]). Here $(ab)^2 = (1\,3\,2) \ne e = a^2 b^2$.

<!-- unit: kind=false-statement id=grp.foundations.false-product-of-finite-orders-finite check=attacked,script -->
**False: "if $a$ and $b$ have finite order, then so does $ab$."**

*Why it is tempting.* In a finite group it is true, since every element has finite order ([[grp.foundations.finite-group-is-torsion]]); and for commuting $a, b$ it is true, since $(ab)^{|a||b|} = e$.

*Witness 1 (matrices).* In $GL_2(\mathbb{R})$ let

$$A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad C = \begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix} .$$

$A$ has order $4$ ([[grp.foundations.eg-quarter-turn-and-shear]]). For $C$:

$$C^2 = \begin{pmatrix} -1 & -1 \\ 1 & 0 \end{pmatrix}, \qquad C^3 = C^2 C = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} ,$$

and $C, C^2 \ne I$, so $C$ has order $3$. But

$$AC = \begin{pmatrix} 0 \cdot 0 + (-1)(-1) & 0 \cdot 1 + (-1)(-1) \\ 1 \cdot 0 + 0 \cdot (-1) & 1 \cdot 1 + 0 \cdot (-1) \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} ,$$

the shear of [[grp.foundations.eg-quarter-turn-and-shear]], which has infinite order. The matrices $A$, $C$ and $AC$ have integer entries and determinant $1$, so the same happens inside $GL_2(\mathbb{Z})$.

*Witness 2 (the line).* The bijections $s(x) = -x$ and $r(x) = 1 - x$ of the real line, under composition, each have order $2$, and $sr(x) = s(1 - x) = x - 1$, a translation; its $k$-th power is $x \mapsto x - k$, which is the identity only for $k = 0$.

*At the other extreme,* $|a a^{-1}| = |e| = 1$ whatever $|a|$ is. So nothing in general can be said about $|ab|$ from $|a|$ and $|b|$ alone: Exercise 19 shows that two elements of order $2$ can have a product of any order.

*Where the argument fails.* The tempting argument raises $ab$ to the power $|a||b|$ and splits $(ab)^{|a||b|}$ as $a^{|a||b|} b^{|a||b|}$; that splitting needs $ab = ba$. Without it the powers of $ab$ are words $abab \cdots ab$ in which the relations $a^4 = e$ and $b^3 = e$ never get a chance to act.

<!-- unit: kind=false-statement id=grp.foundations.false-element-of-group-order check=attacked,script -->
**False: "a group of order $n$ has an element of order $n$", and the equivalent "a group of order $n$ has an element of each order dividing $n$".**

*Why it is tempting.* [[grp.foundations.order-divides-group-order]] says that every order divides $n$, and it is natural to expect every divisor to occur. For the residues modulo $n$ under addition both statements are true.

*Witness.* $S_3$ has order $6$, and its elements have orders $1, 2, 2, 2, 3, 3$ (the identity, three transpositions, two $3$-cycles): no element of order $6$. The smallest witness to both statements is the group of order $4$ in which every element squares to $e$ ([[grp.zoo.v4]]), treated in [[grp.foundations.false-order-divisible-by-four-gives-order-four]]; the quaternion group [[grp.zoo.q8]] of order $8$ has elements of orders $1, 2, 4$ only. Every group of order $1$, $2$ or $3$ satisfies both: in a group of prime order $p$, an element other than $e$ has order dividing $p$ and different from $1$, so of order $p$.

*Where the argument fails.* The theorem is one direction only: it restricts the orders that occur, it does not produce elements. A group of order $n$ with an element of order $n$ consists of the powers of that element (a cyclic group, [[lesson.grp.foundations.cyclic-groups]]), and most groups are not of that kind. What is true for prime divisors is Cauchy's theorem ([[grp.actions.cauchy]]).

<!-- unit: kind=false-statement id=grp.foundations.false-power-of-size-is-neutral-in-a-monoid check=attacked,script -->
**False: "in a finite monoid $M$ with neutral element $e$, $x^{|M|} = e$ for every $x \in M$"** (the group axioms dropped from [[grp.foundations.order-divides-group-order]]).

*Why it is tempting.* The statement mentions only products and the neutral element, which a monoid has.

*Witness.* $M = \lbrace 0, 1 \rbrace$ under ordinary multiplication, with neutral element $1$. Then $|M| = 2$ and $0^2 = 0 \ne 1$. Indeed $0$ has no positive exponent at all.

*Where the argument fails.* In Proof A, the step "$g^i x = g^j x$ implies $g^i = g^j$" cancels $x$, and the map $x \mapsto 0 \cdot x$ is not injective: it sends both elements to $0$, so the "cycles" do not have equal sizes. In Proof B, cancelling the product $P = 0 \cdot 1 = 0$ from $P = 0^2 P$ is impossible. Both proofs use cancellation, which the inverses of a group provide. Inside a finite monoid the statement does hold for the invertible elements, with $|M|$ replaced by their number, because they form a group ([[grp.foundations.units-of-a-monoid]]).

<!-- unit: kind=false-statement id=grp.foundations.false-every-involution-is-central check=attacked,script -->
**False: "every involution commutes with every element"** ("exactly one" dropped from [[grp.foundations.unique-involution-central]]).

*Why it is tempting.* An involution is its own inverse, and $t x t$ looks as if it ought to simplify to $x$.

*Witness.* In $S_3$, $a = (1\,2)$ and $b = (2\,3)$ are involutions with $ab = (1\,2\,3)$ and $ba = (1\,3\,2)$, so $ab \ne ba$.

*Where the argument fails.* The proof shows that $x t x^{-1}$ is an involution; when there are several, it can be another one. Here $a b a^{-1} = (1\,3)$, a third involution.

<!-- unit: kind=false-statement id=grp.foundations.false-central-involution-is-unique check=attacked,script -->
**False: "an involution that commutes with every element is the only involution"** (the converse of [[grp.foundations.unique-involution-central]]).

*Why it is tempting.* The theorem connects the two properties, and in the quaternion group [[grp.zoo.q8]] they go together.

*Witness.* In [[grp.zoo.v4]], which is abelian, every element commutes with every element, and there are three involutions. A non-abelian witness: in the symmetries of a square ([[grp.zoo.d4]]) the half turn commutes with every symmetry, and the four reflections are further involutions.

*Where the argument fails.* Commuting with everything says that $x t x^{-1} = t$ for every $x$: conjugation fixes $t$. It says nothing about involutions that are not conjugates of $t$.

<!-- unit: kind=false-statement id=grp.foundations.false-element-with-only-its-inverse-is-central check=attacked,script -->
**False: "if $c$ and $c^{-1}$ are the only elements of their order, then $c$ commutes with every element."**

*Why it is tempting.* It is the next case after [[grp.foundations.unique-involution-central]], whose proof seems to need only that few elements have the order of $c$.

*Witness.* In $S_3$ the elements of order $3$ are exactly $c = (1\,2\,3)$ and $c^{-1} = (1\,3\,2)$. With $a = (1\,2)$, $ca = (1\,3)$ and $ac = (2\,3)$, so $ca \ne ac$.

*Where the argument fails.* The argument gives that $x c x^{-1}$ has order $3$, so $x c x^{-1} \in \lbrace c, c^{-1} \rbrace$. With two candidates, conjugation can swap them: $a c a^{-1} = (1\,3\,2) = c^{-1}$. What survives is that the set $\lbrace c, c^{-1} \rbrace$ is carried to itself by every conjugation.

<!-- unit: kind=false-statement id=grp.foundations.false-solutions-of-x-to-the-m-count-gcd check=attacked,script -->
**False: "in a finite group $G$, exactly $\gcd(m, |G|)$ elements satisfy $x^m = e$"** ("among the powers of $g$" dropped from [[grp.foundations.roots-of-identity-among-powers]]).

*Why it is tempting.* It is the theorem for the powers of one element, and it is true when $G$ consists of the powers of one element, as for the residues modulo $n$.

*Witness.* In [[grp.zoo.v4]], of order $4$, all four elements satisfy $x^2 = e$, while $\gcd(2, 4) = 2$. In $S_3$ the identity and the three transpositions satisfy $x^2 = e$: four solutions, against $\gcd(2, 6) = 2$.

*Where the argument fails.* The proof wrote every element as $g^j$ for one fixed $g$, which needs an element whose powers are all of $G$. In general the count is not $\gcd(m, |G|)$. A theorem of Frobenius, not proved here, says that it is always a multiple of $\gcd(m, |G|)$; both witnesses agree ($4$ is a multiple of $2$).

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** An element $g$ has order $60$.

(a) Find the orders of $g^{14}$, $g^{-25}$, $g^{45}$, $g^{59}$ and $g^{0}$.
(b) Find every $k$ with $0 \le k \le 59$ such that $g^k$ has the same set of powers as $g^{25}$.

<details>
<summary>Solution</summary>

(a) By $|g^k| = 60/\gcd(60, k)$: $\gcd(60, 14) = 2$, so $|g^{14}| = 30$; $\gcd(60, -25) = \gcd(60, 25) = 5$, so $|g^{-25}| = 12$; $\gcd(60, 45) = 15$, so $|g^{45}| = 4$; $\gcd(60, 59) = 1$, so $|g^{59}| = 60$; $\gcd(60, 0) = 60$, so $|g^0| = 1$.

(b) By part 2 of [[grp.foundations.powers-of-a-power]], $\langle g^k \rangle = \langle g^{25} \rangle$ exactly when $\gcd(60, k) = \gcd(60, 25) = 5$. Such $k$ are multiples of $5$, $k = 5r$ with $0 \le r \le 11$, and $\gcd(60, 5r) = 5 \gcd(12, r)$ by (S), so we need $\gcd(12, r) = 1$: $r = 1, 5, 7, 11$. **Answer:** $k = 5, 25, 35, 55$. As a check, $g^{-25} = g^{35}$ is on the list.

**Techniques.** None from the registry. The solution applies [[grp.foundations.order-of-power]] and part 2 of [[grp.foundations.powers-of-a-power]] directly.

**Where else.** The same computations in [[grp.foundations.eg-powers-of-an-element-of-order-100]] and in Exercise 1 of [[lesson.grp.foundations.order-of-element]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** For $n = 12, 18, 30, 100$, let $g$ have order $n$. For how many $k$ with $0 \le k \le n - 1$ is $g$ a power of $g^k$? List these $k$ for $n = 12$ and $n = 18$.

<details>
<summary>Solution</summary>

By part 3 of [[grp.foundations.powers-of-a-power]], $g$ is a power of $g^k$ exactly when $\gcd(n, k) = 1$. So we count the $k$ in $0, \dots, n - 1$ coprime to $n$ ($k = 0$ never counts, since $\gcd(n, 0) = n > 1$).

- $n = 12 = 2^2 \cdot 3$: $k$ not divisible by $2$ or $3$: $1, 5, 7, 11$. **Four.**
- $n = 18 = 2 \cdot 3^2$: $1, 5, 7, 11, 13, 17$. **Six.**
- $n = 30 = 2 \cdot 3 \cdot 5$: $1, 7, 11, 13, 17, 19, 23, 29$. **Eight.**
- $n = 100$: odd and not divisible by $5$; as in [[grp.foundations.eg-powers-of-an-element-of-order-100]], $50 - 10 = 40$. **Forty.**

**Techniques.** None from the registry. The solution applies part 3 of the theorem and counts.

**Where else.** These counts are values of Euler's function, studied in [[lesson.grp.foundations.generators-and-totient]] ([[grp.foundations.generators-of-cyclic]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** An element $g$ has order $24$. List the powers $x$ of $g$ with (a) $x^9 = e$; (b) $x^{16} = e$; (c) $x^{-10} = e$.

<details>
<summary>Solution</summary>

By [[grp.foundations.roots-of-identity-among-powers]], with $d = \gcd(m, 24)$ the solutions are the $d$ powers of $g^{24/d}$.

(a) $\gcd(9, 24) = 3$: the powers of $g^8$, namely $e, g^8, g^{16}$.
(b) $\gcd(16, 24) = 8$: the powers of $g^3$, namely $e, g^3, g^6, g^9, g^{12}, g^{15}, g^{18}, g^{21}$.
(c) $\gcd(-10, 24) = 2$: the powers of $g^{12}$, namely $e, g^{12}$.

A check on (a): $(g^8)^9 = g^{72} = (g^{24})^3 = e$, while for instance $(g^4)^9 = g^{36} = g^{12} \ne e$.

**Techniques.** None from the registry. The solution applies the theorem directly.

**Where else.** [[grp.foundations.eg-powers-of-an-element-of-order-100]]; in a cyclic group these sets are the subgroups ([[grp.foundations.subgroups-of-cyclic]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.04 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 4.** True or false? Here $g$ is an element of a group. Give a proof or a witness.

(a) If $|g|$ is finite, then $|g^k|$ divides $|g|$ for every integer $k$.
(b) If $|g^6| = 5$, then $|g|$ is one of $5, 10, 15, 30$.
(c) If $|g^2| = |g|$, then $|g|$ is finite and odd.
(d) If $|g| = 12$, then $g^4$ and $g^8$ have the same set of powers.
(e) If $|g| = 10$, then $g^2$ and $g^4$, which have the same order, are equal or inverse to each other.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True. (e) False.

(a) With $n = |g|$, $|g^k| = n/\gcd(n, k)$, and $n = \gcd(n, k) \cdot |g^k|$.

(b) $g^{30} = (g^6)^5 = e$, so $n = |g|$ is finite and divides $30$. Then $5 = n/\gcd(n, 6)$. Going through the divisors $n$ of $30$: $n/\gcd(n, 6)$ is $1$ for $n = 1, 2, 3, 6$ and $5$ for $n = 5, 10, 15, 30$. All four values occur, for $g$ the residue $1$ modulo $n$.

(c) Witness: the integer $1$ under addition has infinite order, and so does $2 = 2 \cdot 1$ ([[grp.foundations.order-of-power-infinite]]); so $|g^2| = |g|$ holds for $g = 1$, while $|g|$ is not finite. If $|g|$ is assumed finite, the conclusion holds: with $n = |g|$, $n/\gcd(n, 2) = n$ forces $\gcd(n, 2) = 1$, so $n$ is odd. So the version "if $|g|$ is finite and $|g^2| = |g|$, then $|g|$ is odd" is true.

(d) $\gcd(12, 4) = 4 = \gcd(12, 8)$, so part 2 of [[grp.foundations.powers-of-a-power]] applies. Directly: $g^8 = (g^4)^2$ and $g^4 = g^{16} = (g^8)^2$.

(e) Witness: the residue $1$ modulo $10$. Then $2$ and $4$ both have order $5$, and $-2 \equiv 8$, so $4$ is neither $2$ nor $-2$. In general, $g^4 = g^{\pm 2}$ would need $10 \mid 2$ or $10 \mid 6$ by [[grp.foundations.distinct-powers]].

**Techniques.** [[tech.test-against-infinite-groups]], in (c).

**Where else.** [[grp.foundations.false-same-order-same-power]] for (e); [[grp.foundations.false-every-element-has-finite-order]] for the test in (c).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.05 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 5.** The lines below, put in the right order, prove: *if $g$ has infinite order and $k$ is an integer, then $g$ is a power of $g^k$ if and only if $k = 1$ or $k = -1$.* Two lines do not belong. Give the order, and name the two lines.

- **A.** So $km = 1$. The only pairs of integers with product $1$ are $1, 1$ and $-1, -1$, so $k = 1$ or $k = -1$.
- **B.** Since $g$ has infinite order, $g^k$ has infinite order for every $k \ne 0$.
- **C.** Suppose that $g$ is a power of $g^k$: $g = (g^k)^m$ for some integer $m$.
- **D.** Since $g$ has infinite order, its only exponent is $0$; so $km - 1 = 0$.
- **E.** By the laws of exponents $(g^k)^m = g^{km}$, so $g^{km} = g$ and, multiplying by $g^{-1}$, $g^{km - 1} = e$.
- **F.** Since $km = 1$, the integers $k$ and $m$ are coprime, so $g^k$ has the same powers as $g$ by the case of finite order.
- **G.** Conversely, if $k = 1$ then $g = (g^k)^1$, and if $k = -1$ then $g = (g^k)^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** C, E, D, A, G. Line G may also come first. Lines B and F do not belong.

B is true (part 1 of [[grp.foundations.order-of-power-infinite]]) but the proof never uses it: knowing that $g^k$ has infinite order does not decide whether $g$ is among its powers (for $k = 2$ it is not). F appeals to [[grp.foundations.powers-of-a-power]], whose hypothesis is that $g$ has *finite* order $n$, and its condition is $\gcd(n, k) = 1$, not a statement about $k$ and $m$.

*Marking rule.* The verdict is right if C, E, D, A appear in this order, G appears first or last, and B and F are named as not belonging.

**Techniques.** None from the registry. The proof turns an equation between powers into an equation between exponents.

**Where else.** [[grp.foundations.order-of-power-infinite.proof-distinct-powers]]; [[grp.foundations.subgroups-of-infinite-cyclic]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.06 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 6.** An element $g$ satisfies $|g^4| = 15$ and $|g^6| = 10$. Find $|g|$, and show that the two conditions determine it.

<details>
<summary>Solution</summary>

**Answer.** $|g| = 60$.

$g^{60} = (g^4)^{15} = e$, so $n = |g|$ is finite and divides $60$. By [[grp.foundations.order-of-power]], $n = 15 \gcd(n, 4)$ and $n = 10 \gcd(n, 6)$.

From the first, $\gcd(n, 4) \in \lbrace 1, 2, 4 \rbrace$ gives $n \in \lbrace 15, 30, 60 \rbrace$; checking, $\gcd(15, 4) = 1$, $\gcd(30, 4) = 2$ and $\gcd(60, 4) = 4$, so all three satisfy it. From the second, $\gcd(n, 6) \in \lbrace 1, 2, 3, 6 \rbrace$ gives $n \in \lbrace 10, 20, 30, 60 \rbrace$; checking, $10/\gcd(10, 6) = 5$, $20/\gcd(20, 6) = 10$, $30/\gcd(30, 6) = 5$ and $60/\gcd(60, 6) = 10$, so only $20$ and $60$ satisfy it. The only common value is $n = 60$. The residue $1$ modulo $60$ shows that the value occurs: $4$ has order $15$ and $6$ has order $10$ there.

Neither condition alone determines $n$: the residue $1$ modulo $15$ satisfies the first, and the residue $1$ modulo $20$ the second.

**Techniques.** None from the registry. The solution inverts the formula for the order of a power case by case.

**Where else.** [[grp.foundations.false-order-of-root]] (one condition does not determine $|g|$); Exercise 4(b).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** In the units modulo $17$ under multiplication:

(a) Show that $3$ has order $16$, and deduce that every unit modulo $17$ is a power of $3$.
(b) For each divisor $d$ of $16$, list the units of order $d$.
(c) List the units $x$ with $x^{12} = 1$.
(d) List the units whose set of powers equals the set of powers of $9$.

<details>
<summary>Solution</summary>

(a) Modulo $17$: $3^2 = 9$, $3^4 = 81 \equiv 13$, $3^8 \equiv 13^2 = 169 \equiv 16 \equiv -1$, so $3^{16} \equiv 1$. The order of $3$ divides $16$; if it were less than $16$ it would divide $8$, but $3^8 \not\equiv 1$. So $|3| = 16$. Its $16$ powers are different ([[grp.foundations.distinct-powers]]), and there are exactly $16$ units, so every unit is a power of $3$.

The powers, using $3^{k+8} \equiv -3^k$: $3^0, \dots, 3^7 \equiv 1, 3, 9, 10, 13, 5, 15, 11$ and $3^8, \dots, 3^{15} \equiv 16, 14, 8, 7, 4, 12, 2, 6$.

(b) $|3^k| = 16/\gcd(16, k)$.

- Order $16$: $k$ odd: $3, 10, 5, 11, 14, 7, 12, 6$.
- Order $8$: $\gcd(16, k) = 2$, $k = 2, 6, 10, 14$: $9, 15, 8, 2$.
- Order $4$: $k = 4, 12$: $13, 4$.
- Order $2$: $k = 8$: $16$.
- Order $1$: $k = 0$: $1$.

The counts $8 + 4 + 2 + 1 + 1 = 16$ account for every unit.

(c) $\gcd(12, 16) = 4$, so by [[grp.foundations.roots-of-identity-among-powers]] the solutions are the four powers of $3^{16/4} = 3^4 \equiv 13$: $1, 13, 16, 4$ (that is, the units of order $1$, $2$ or $4$).

(d) $9 = 3^2$, and $\langle 3^k \rangle = \langle 3^2 \rangle$ exactly when $\gcd(16, k) = 2$, by [[grp.foundations.powers-of-a-power]]: the units of order $8$, namely $2, 8, 9, 15$.

**Techniques.** None from the registry. The solution writes every unit as a power of one element and reads everything off the exponent.

**Where else.** The pair of this lesson does the same modulo $13$; that such an element exists modulo every prime is [[grp.foundations.primitive-root-mod-p]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** In the non-zero complex numbers under multiplication, let $n \ge 1$ and $\zeta_n = e^{2 \pi i / n}$. You may use that $e^{i\theta} = 1$ exactly when $\theta$ is an integer multiple of $2\pi$, that $(e^{i\theta})^m = e^{im\theta}$ for every real $\theta$ and every integer $m$, and that a non-zero polynomial of degree $N$ has at most $N$ complex roots.

(a) Find the order of $e^{2\pi i k / n}$ for an integer $k$.
(b) List the $k$ with $0 \le k \le 11$ for which $e^{2\pi i k / 12}$ has order $12$.
(c) Find the orders of $e^{2\pi i \cdot 14/35}$ and $e^{-2\pi i \cdot 6/8}$.
(d) How many complex numbers $z$ satisfy both $z^{18} = 1$ and $z^{12} = 1$?

<details>
<summary>Solution</summary>

(a) $\zeta_n^m = e^{2\pi i m/n}$ equals $1$ exactly when $m/n$ is an integer, that is, when $n \mid m$. So $|\zeta_n| = n$. Since $e^{2\pi i k/n} = \zeta_n^k$, its order is $n / \gcd(n, k)$ by [[grp.foundations.order-of-power]].

(b) $\gcd(12, k) = 1$: $k = 1, 5, 7, 11$.

(c) $e^{2\pi i \cdot 14/35} = \zeta_{35}^{14}$, of order $35/\gcd(35, 14) = 35/7 = 5$. And $e^{-2\pi i \cdot 6/8} = \zeta_8^{-6}$, of order $8/\gcd(8, 6) = 4$.

(d) **Six.** The polynomial $z^{18} - 1$, of degree $18$, has at most $18$ complex roots (the fact allowed in the statement), and the $18$ different powers $\zeta_{18}^j$, $0 \le j \le 17$, are roots; so the solutions of $z^{18} = 1$ are exactly the powers of $\zeta_{18}$. Among these, by [[grp.foundations.roots-of-identity-among-powers]] with $n = 18$ and $m = 12$, exactly $\gcd(12, 18) = 6$ satisfy $z^{12} = 1$: the powers of $\zeta_{18}^3 = \zeta_6$, the sixth roots of unity.

**Techniques.** None from the registry. The solution identifies the roots of unity with the powers of one element and applies the theorems of this lesson.

**Where else.** [[grp.zoo.circle]]; the units modulo a prime in Exercise 7; [[grp.foundations.primitive-root-mod-p]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $g$ have finite order $n$, and let $d$ be a positive divisor of $n$.

(a) Prove that $|g^k| = d$ if and only if $k = r \cdot (n/d)$ for an integer $r$ with $\gcd(r, d) = 1$.
(b) Deduce that the number of $k$ with $0 \le k \le n - 1$ and $|g^k| = d$ equals the number of $r$ with $0 \le r \le d - 1$ and $\gcd(r, d) = 1$. For a positive integer $d$ that does not divide $n$, what is the number of $k$ with $0 \le k \le n - 1$ and $|g^k| = d$, and does the equality still hold?
(c) For $n = 36$ and $d = 9$, list these $k$.

<details>
<summary>Solution</summary>

Put $c = n/d$, a positive integer, so $n = dc$.

(a) By [[grp.foundations.order-of-power]], $|g^k| = d$ if and only if $n / \gcd(n, k) = d$, that is, $\gcd(n, k) = c$.

Suppose $\gcd(n, k) = c$. Then $c$ divides $k$, so $k = rc$ for an integer $r$, and by (S), $c = \gcd(dc, rc) = c \gcd(d, r)$, so $\gcd(d, r) = 1$.

Conversely, if $k = rc$ with $\gcd(r, d) = 1$, then by (S) $\gcd(n, k) = \gcd(dc, rc) = c \gcd(d, r) = c$, so $|g^k| = n/c = d$. $\blacksquare$

(b) The $k$ with $0 \le k \le n - 1$ that are multiples of $c$ are $k = rc$ with $0 \le r \le d - 1$, one for each such $r$. By (a), $|g^k| = d$ exactly for those $r$ coprime to $d$. If $d$ does not divide $n$, the count is $0$: no power of $g$ has order $d$, since every $|g^k|$ divides $n$ ([[grp.foundations.order-of-power]]). So the equality fails, because at least one $r$ with $0 \le r \le d - 1$ is coprime to $d$ ($r = 1$, since $d \ge 2$: the case $d = 1$ does not arise here, because $1$ divides $n$).

(c) $c = 36/9 = 4$, and the $r$ with $0 \le r \le 8$ coprime to $9$ are $1, 2, 4, 5, 7, 8$. **Answer:** $k = 4, 8, 16, 20, 28, 32$. For instance $k = 12$ is excluded: $\gcd(36, 12) = 12$ and $|g^{12}| = 3$.

**Techniques.** None from the registry. The solution solves the equation $\gcd(n, k) = n/d$ with the rule (S).

**Where else.** The count in (b) is Euler's function of $d$, and gives [[grp.foundations.elements-of-order-d-in-cyclic]]; [[tech.count-elements-by-order]] builds on it.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** (a) Let $a, b$ be elements of a group with $|a| = 5$ and $a^3 b = b a^3$. Prove that $ab = ba$.
(b) State and prove the general statement behind (a), for an element $a$ of finite order $n$ and an exponent $k$.
(c) Show that the hypothesis on $k$ in (b) cannot be dropped: find $a, b$ with $|a| = 4$, $a^2 b = b a^2$ and $ab \ne ba$.

<details>
<summary>Solution</summary>

*A preliminary.* If $xb = bx$, then $x^m b = b x^m$ for every integer $m$. For $m \ge 0$ by induction: $x^{m+1} b = x^m (x b) = x^m b x = b x^m x = b x^{m+1}$. Multiplying $xb = bx$ on both sides by $x^{-1}$ gives $b x^{-1} = x^{-1} b$, and the case $m < 0$ follows by applying the first case to $x^{-1}$.

(a) Since $a^5 = e$, $a = a^6 = (a^3)^2$, a power of $a^3$. By the preliminary with $x = a^3$, $b$ commutes with $(a^3)^2 = a$.

(b) *Statement.* If $|a| = n$ is finite, $\gcd(n, k) = 1$ and $a^k b = b a^k$, then $ab = ba$. *Proof.* By part 3 of [[grp.foundations.powers-of-a-power]], $a$ is a power of $a^k$: explicitly, $1 = un + vk$ gives $a = (a^n)^u (a^k)^v = (a^k)^v$. By the preliminary with $x = a^k$, $b$ commutes with $(a^k)^v = a$. $\blacksquare$

(c) In the symmetries of a square ([[grp.zoo.d4]]), as permutations of the corners $1, 2, 3, 4$ (composition right to left), let $a = (1\,2\,3\,4)$, a quarter turn of order $4$, and $b = (2\,4)$, a reflection. Then $a^2 = (1\,3)(2\,4)$, and $a^2 b = (1\,3) = b a^2$. But $ab = (1\,2)(3\,4)$ and $ba = (1\,4)(2\,3)$. Here $\gcd(4, 2) = 2$, and $a$ is not a power of $a^2$.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** [[grp.foundations.commuting-coprime-orders]]; [[grp.products.crt]]; unique $k$-th roots for $k$ coprime to $|G|$, in [[lesson.grp.foundations.exponents]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** For $n \ge 2$ let $\varphi(n)$ be the number of integers $k$ with $1 \le k \le n - 1$ and $\gcd(k, n) = 1$.

(a) Prove that $a^{\varphi(n)} \equiv 1 \pmod n$ for every integer $a$ with $\gcd(a, n) = 1$.
(b) Prove that $a^p \equiv a \pmod p$ for every prime $p$ and every integer $a$.
(c) Find the remainder of $3^{100}$ on division by $7$.
(d) Find the last two digits of $7^{2026}$.

<details>
<summary>Solution</summary>

(a) The residues modulo $n$ coprime to $n$ form a group under multiplication modulo $n$, with $\varphi(n)$ elements ([[grp.foundations.units-mod-n-form-a-group]]). The residue $\bar a$ of $a$ lies in it, since $\gcd(\bar a, n) = \gcd(a, n) = 1$ (a common divisor of $a$ and $n$ divides $a - qn$, and conversely). By [[grp.foundations.order-divides-group-order]], $\bar a^{\varphi(n)} = \bar 1$, which is the congruence. $\blacksquare$

(b) If $p$ does not divide $a$, then $\gcd(a, p) = 1$ and $\varphi(p) = p - 1$, so (a) gives $a^{p-1} \equiv 1$, and multiplying by $a$ gives $a^p \equiv a$. If $p$ divides $a$, both sides are $\equiv 0$. $\blacksquare$

(c) $3^6 \equiv 1 \pmod 7$ by (b) in the form $a^{p-1} \equiv 1$. $100 = 6 \cdot 16 + 4$, so $3^{100} \equiv 3^4 = 81 \equiv 4$. **Answer: $4$.**

(d) We need $7^{2026}$ modulo $100$. Here $7^2 = 49$ and $7^4 = 2401 \equiv 1 \pmod{100}$, so $7$ has order $4$ modulo $100$ (indeed $7, 49 \not\equiv 1$); this is consistent with (a), since $\varphi(100) = 40$ and $4$ divides $40$. Then $2026 = 4 \cdot 506 + 2$, so $7^{2026} \equiv 7^2 = 49$. **Answer: $49$.**

**Techniques.** None from the registry. The solution applies the theorem to the group of units modulo $n$.

**Where else.** Wilson's theorem ([[grp.foundations.wilson-theorem]]), in the same group; [[grp.cosets.lagrange]], which gives the theorem for every subgroup.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $p$ be a prime.

(a) Let $g$ have finite order $n$. Prove that $|g^p| = n$ if $p$ does not divide $n$, and $|g^p| = n/p$ if $p$ divides $n$.
(b) Prove that if $g$ has finite order $n > 1$ and $p$ is a prime dividing $n$, then $g^{n/p}$ has order $p$. Deduce that every finite group with more than one element has an element of prime order.
(c) Does every group with more than one element have an element of prime order?

<details>
<summary>Solution</summary>

(a) The positive divisors of $p$ are $1$ and $p$, so $\gcd(n, p)$ is $p$ if $p \mid n$ and $1$ otherwise. By [[grp.foundations.order-of-power]], $|g^p| = n/\gcd(n, p)$. $\blacksquare$

(b) $n/p$ is a positive divisor of $n$, so $|g^{n/p}| = n / (n/p) = p$ by the divisor case of [[grp.foundations.order-of-power]]. If $G$ is finite with an element $g \ne e$, then $g$ has finite order $n$ by [[grp.foundations.finite-group-is-torsion]], with $n > 1$ since $g \ne e$; $n$ has a prime divisor $p$, and $g^{n/p}$ has order $p$. $\blacksquare$

(c) No. In the integers under addition every element other than $0$ has infinite order. What the argument needs is one non-identity element of finite order, not finiteness of the group.

The prime found in (b) is not chosen in advance: it is some prime dividing the order of some element. Cauchy's theorem ([[grp.actions.cauchy]]) gives an element of order $p$ for *every* prime $p$ dividing $|G|$, which is much harder.

**Techniques.** [[tech.test-against-infinite-groups]], in (c).

**Where else.** [[grp.foundations.false-every-element-has-finite-order]]; [[grp.actions.cauchy]]; [[grp.zoo.z]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.13 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 13.** Supply the missing step (3) in this proof that $|g|$ divides $|G|$ for a finite group $G$ and $g \in G$. Write $n = |g|$ and, for $x \in G$, $C(x) = \lbrace g^i x : i \in \mathbb{Z} \rbrace$.

> (1) For each $x$, the elements $x, gx, \dots, g^{n-1} x$ are different and are all of $C(x)$: $g^i x = g^j x$ gives $g^i = g^j$ by cancelling $x$ on the right, so $n$ divides $i - j$; and every $g^i x$ equals $g^r x$ with $r$ the remainder of $i$ on division by $n$.
> (2) So every $C(x)$ has exactly $n$ elements, and $x \in C(x)$.
> (3) ...
> (4) Hence the different sets $C(x)$ cover $G$ and no two of them overlap; if there are $c$ of them, $|G| = cn$.
> (5) So $n$ divides $|G|$.

<details>
<summary>Solution</summary>

*Missing step.* (3) If $C(x)$ and $C(y)$ have an element in common, then $C(x) = C(y)$. *Reason:* from $g^i x = g^j y$, multiplying on the left by $g^{-j}$, $y = g^{i-j} x$; so every $g^l y = g^{l + i - j} x$ lies in $C(x)$, giving $C(y) \subseteq C(x)$; and $x = g^{j - i} y$ gives $C(x) \subseteq C(y)$ in the same way.

*Marking rule.* Accept any step that proves that two of the sets $C(x)$ are equal or disjoint, with a reason, for example "if $y \in C(x)$ then $C(y) = C(x)$" together with its proof, since any common element $z$ then gives $C(x) = C(z) = C(y)$. A bare assertion without a reason, or a step that shows only $C(y) \subseteq C(x)$ without the reverse inclusion or a count, is not enough: step (4) needs the sets to be equal or disjoint.

**Techniques.** [[tech.partition-and-compare-sizes]]; [[tech.act-on-itself-by-translation]].

**Where else.** [[grp.cosets.lagrange]]; [[grp.cosets.coset]], where the same step shows that two cosets are equal or disjoint; [[grp.actions.orbit]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.14 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 14.** The following argument claims: *if $|a| = m$ and $|b| = n$ are finite and coprime, then $|ab|$ is infinite or a multiple of $mn$.* Exactly one step is wrong. Which, and why? Is the claim true?

> (1) Suppose $(ab)^k = e$ for some $k \ge 1$; we show that $mn$ divides $k$.
> (2) Then $a^k b^k = e$.
> (3) So $a^k = b^{-k}$; call this element $z$. It is a power of $a$ and a power of $b$.
> (4) By [[grp.foundations.order-of-power]], $|z|$ divides $|a| = m$ and $|z|$ divides $|b| = n$.
> (5) Since $\gcd(m, n) = 1$, $|z| = 1$, that is $z = e$. So $a^k = e$ and $b^k = e$.
> (6) Hence $m \mid k$ and $n \mid k$, and since $\gcd(m, n) = 1$, $mn \mid k$.

<details>
<summary>Solution</summary>

**Answer.** Step (2) is wrong. $(ab)^k$ is the product $abab \cdots ab$; rewriting it as $a^k b^k$ moves every $a$ past the $b$'s before it, which needs $ab = ba$ ([[grp.foundations.commuting-powers]]). The claim is false.

*Witness.* In $S_3$ (composition right to left) let $a = (1\,2)$, of order $2$, and $b = (1\,2\,3)$, of order $3$. Then $ab$ sends $1 \mapsto a(2) = 1$, $2 \mapsto a(3) = 3$, $3 \mapsto a(1) = 2$, so $ab = (2\,3)$, of order $2$, which is not a multiple of $6$. At step (2): $(ab)^2 = e$ but $a^2 b^2 = b^2 = (1\,3\,2) \ne e$.

The other steps are correct. (4): $z = a^k$ has order dividing $m$, and $z = (b^{-1})^k$, a power of $b^{-1}$, which has order $n$. (6): $k = mq$ and $n \mid mq$ give $n \mid q$ by (E). For commuting $a$ and $b$ the argument is correct, and with $(ab)^{mn} = a^{mn} b^{mn} = e$ it gives $|ab| = mn$ ([[grp.foundations.commuting-coprime-orders]]).

*Marking rule.* The answer must name step (2) and say that it needs $a$ and $b$ to commute.

**Techniques.** [[tech.search-the-small-groups-first]], for the witness.

**Where else.** [[grp.foundations.false-order-of-product-divides-lcm]]; [[grp.foundations.false-inverse-of-product-keeps-the-order]]; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.15 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 15.** The following argument claims: *if $ab = ba$, with $|a| = m$ and $|b| = n$ finite, then $|ab|$ is the least common multiple $L$ of $m$ and $n$.* Exactly one step is wrong. Which, and why? Is the claim true?

> (1) Since $ab = ba$, $(ab)^k = a^k b^k$ for every $k \ge 1$.
> (2) $(ab)^L = a^L b^L = e$, since $m$ and $n$ divide $L$. So $|ab|$ is finite and divides $L$.
> (3) Conversely, let $k \ge 1$ with $(ab)^k = e$. Then $a^k b^k = e$, so $a^k = b^{-k}$.
> (4) The element $a^k$ is a power of $a$, and $b^{-k}$ is a power of $b$. An element that is a power of $a$ and also a power of $b$ is $e$. So $a^k = e = b^{-k}$.
> (5) Hence $m \mid k$ and $n \mid k$, so $L \mid k$.
> (6) By (2) and (5), $|ab| = L$.

<details>
<summary>Solution</summary>

**Answer.** Step (4) is wrong: the powers of $a$ and the powers of $b$ can share elements other than $e$. The claim is false.

*Witness.* Take $b = a$ with $|a| = 2$, for instance the residue $1$ modulo $2$ under addition. Then $ab = a^2 = e$ has order $1$, while $L = 2$. Another: $b = a^{-1}$ with $|a| = 3$, where $ab = e$ and $L = 3$.

Steps (1), (2), (3) and (5) are correct, so what the argument proves is that $|ab|$ divides $L$, and that $|ab| = L$ whenever the powers of $a$ and the powers of $b$ have only $e$ in common; step (4) is exactly that extra hypothesis. With it the statement is [[grp.foundations.order-of-commuting-product]].

*Marking rule.* The answer must name step (4) and say that a power of $a$ can equal a power of $b$ without being $e$, with an example or the reason.

**Techniques.** [[tech.compute-order-as-lcm]], whose move states the hypothesis step (4) assumes.

**Where else.** [[grp.foundations.order-of-commuting-product]]; [[grp.permutations.order-from-cycle-type]], where the cycles are disjoint and the hypothesis holds.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.16 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 16.** True or false? Give a proof or a witness.

(a) If $a$ and $b$ have finite order and $ab = ba$, then $|ab| \le |a| \, |b|$.
(b) If $|a| = |b| = 2$, then $|ab| \le 2$.
(c) $|abc| = |cab|$ for all elements $a, b, c$ of a group.
(d) $|abc| = |cba|$ for all elements $a, b, c$ of a group.
(e) Some group has exactly one element of order $3$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True. (d) False. (e) False.

(a) Let $N = |a| \, |b|$. Since $ab = ba$, $(ab)^N = a^N b^N$ ([[grp.foundations.commuting-powers]]), and $a^N = (a^{|a|})^{|b|} = e$, $b^N = e$. So $N$ is a positive exponent of $ab$, and $|ab| \le N$.

(b) In $S_3$, $a = (1\,2)$ and $b = (2\,3)$ have order $2$ and $ab = (1\,2\,3)$ has order $3$.

(c) $cab = c (abc) c^{-1}$, a conjugate of $abc$, so the two have the same order by [[grp.foundations.order-of-conjugate]].

(d) In $S_3$ let $a = (1\,2)$, $b = (2\,3)$ and $c = (ab)^{-1} = (1\,3\,2)$. Then $abc = e$ has order $1$. And $cba$ sends $1 \mapsto c(b(2)) = c(3) = 2$, $2 \mapsto c(b(1)) = c(1) = 3$, $3 \mapsto c(b(3)) = c(2) = 1$, so $cba = (1\,2\,3)$, of order $3$. (Of the rearrangements of $abc$, only the cyclic ones, $bca$ and $cab$, are conjugate to it for every choice of $a, b, c$; for particular elements another rearrangement can be conjugate to it too, as every rearrangement is in an abelian group. The other two non-cyclic rearrangements, $acb$ and $bac$, are cyclic rearrangements of $cba$, so they are conjugate to $cba$: with the same $a, b, c$ both have order $3$ while $abc = e$.)

(e) If $|c| = 3$ then $c^{-1} \ne c$ (else $c^2 = e$) and $|c^{-1}| = 3/\gcd(3, -1) = 3$ by [[grp.foundations.order-of-power]] with $k = -1$: elements of order $3$ come in pairs.

**Techniques.** [[tech.search-the-small-groups-first]], for (b) and (d); [[tech.transport-structure-along-an-isomorphism]], for (c).

**Where else.** [[grp.foundations.false-order-of-product-divides-lcm]]; Exercise 12 of [[lesson.grp.foundations.order-of-element]], which pairs each element with its inverse; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.17 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 17.** For each part, find a group with the stated property, or show that none exists.

(a) A group that is not abelian and has exactly one involution.
(b) A group with an involution that commutes with every element and is not the only involution.
(c) A group with exactly one element of order $4$.
(d) A group with exactly three involutions, none of which commutes with every element.
(e) A finite group with exactly two involutions.

<details>
<summary>Solution</summary>

(a) The quaternion group [[grp.zoo.q8]]: elements $\pm 1, \pm i, \pm j, \pm k$ with $i^2 = j^2 = k^2 = -1$, $ij = k$ and $ji = -k$. It is not abelian since $ij \ne ji$. Its element $-1$ has order $2$; each of $\pm i, \pm j, \pm k$ squares to $-1 \ne 1$, and its fourth power is $(-1)^2 = 1$, so it has order $4$. So $-1$ is the only involution, and by [[grp.foundations.unique-involution-central]] it commutes with everything.

(b) [[grp.zoo.v4]]: abelian, so every element commutes with all, and it has three involutions.

(c) None. If $|c| = 4$, then $c^{-1} \ne c$ (else $c^2 = e$) and $|c^{-1}| = 4/\gcd(4, -1) = 4$ by [[grp.foundations.order-of-power]] with $k = -1$, as in Exercise 16(e).

(d) $S_3$: its involutions are the three transpositions, and each fails to commute with some element: $(1\,2)(2\,3) = (1\,2\,3)$ but $(2\,3)(1\,2) = (1\,3\,2)$; $(1\,3)(1\,2) = (1\,2\,3)$ but $(1\,2)(1\,3) = (1\,3\,2)$; so $(1\,2)$, $(2\,3)$ and $(1\,3)$ each fail.

(e) None. A finite group of odd order has no involution, since an involution has order $2$, which would have to divide $|G|$ by [[grp.foundations.order-divides-group-order]] (this is also part 2 of [[grp.foundations.even-order-has-involution]]). A finite group of even order has an odd number of involutions, by part 3 of [[grp.foundations.even-order-has-involution]]. So the number of involutions is never $2$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.foundations.false-central-involution-is-unique]]; [[grp.foundations.false-every-involution-is-central]]; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.18 form=prove marking=judged level=3 check=attacked -->
**Exercise 18.** Let $g$ have order $mn$, where $m, n \ge 1$ and $\gcd(m, n) = 1$.

(a) Prove that there are powers $x$ and $y$ of $g$ with $g = xy$, $|x| = m$ and $|y| = n$.
(b) Prove that $x$ and $y$ in (a) are unique among the powers of $g$.
(c) For $|g| = 12 = 3 \cdot 4$, find $x$ and $y$ as powers of $g$.
(d) Show that the hypothesis $\gcd(m, n) = 1$ is needed in (a).

<details>
<summary>Solution</summary>

(a) By Bézout, $1 = um + vn$ for some integers $u, v$. Put $x = g^{vn}$ and $y = g^{um}$. Then $xy = g^{vn + um} = g$. By [[grp.foundations.order-of-power]], $|x| = mn / \gcd(mn, vn)$, and $\gcd(mn, vn) = n \gcd(m, v)$ by (S). A common divisor of $m$ and $v$ divides $um + vn = 1$, so $\gcd(m, v) = 1$ and $|x| = mn/n = m$. In the same way $\gcd(n, u) = 1$ and $|y| = n$. (If $v = 0$ then $m = 1$, $\gcd(1, 0) = 1$, and $x = e$ has order $1 = m$, as the formula says.) $\blacksquare$

(b) Let $g = xy$ with $x, y$ powers of $g$, $|x| = m$, $|y| = n$. Powers of $g$ commute, so $g^{vn} = x^{vn} y^{vn}$ ([[grp.foundations.commuting-powers]]). Since $y^n = e$, $y^{vn} = e$; since $x^m = e$, $x^{vn} = x^{1 - um} = x$. So $x = g^{vn}$, and likewise $y = g^{um}$: both are determined by $g$. $\blacksquare$

(c) $1 = (-1) \cdot 3 + 1 \cdot 4$, so $u = -1$, $v = 1$: $x = g^{4}$, of order $12/4 = 3$, and $y = g^{-3} = g^9$, of order $12/\gcd(12, 9) = 4$. Check: $g^4 g^9 = g^{13} = g$.

(d) Let $|g| = 4$ and $m = n = 2$. The powers of $g$ of order dividing $2$ are $e$ and $g^2$, and every product of two of them is $e$ or $g^2$, never $g$.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** [[grp.foundations.commuting-coprime-orders]]; [[grp.products.crt]]; [[grp.abelian.primary-decomposition]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.19 form=explore marking=judged level=3 check=attacked -->
**Exercise 19.** Let $a$ and $b$ be involutions of some group. What can the order of $ab$ be?

(a) Compute $|ab|$ for all pairs of involutions in $S_3$ and in the symmetries of a square.
(b) State a conjecture.
(c) Prove it.
(d) What else can be said about $ab$ and $ba$?

<details>
<summary>Solution</summary>

(a) In $S_3$ the involutions are $(1\,2), (1\,3), (2\,3)$. For $a = b$, $ab = e$ of order $1$; for $a \ne b$ the product is a $3$-cycle, of order $3$ (for instance $(1\,2)(2\,3) = (1\,2\,3)$). In the symmetries of a square the involutions are the half turn $h$ and four reflections. Products: $a = b$ gives order $1$; $h$ times a reflection is another reflection (order $2$); two reflections in perpendicular lines give $h$ (order $2$); two reflections in lines at $45$ degrees give a quarter turn (order $4$). Observed orders: $1, 2, 3, 4$.

(b) *Conjecture.* Every positive integer, and infinity, occur as $|ab|$ for suitable involutions $a, b$ of a suitable group.

(c) *Order $1$:* $a = b$, any involution. *Order $2$:* two different involutions of the symmetries of a rectangle ([[grp.zoo.v4]]); their product is the third involution. *Order $n \ge 3$:* consider the bijections of the residues modulo $n$ given by $a(x) = -x$ and $b(x) = 1 - x$, under composition. Then $a(a(x)) = x$ and $a \ne \mathrm{id}$, since $a(1) = -1 \not\equiv 1$ when $n \ge 3$; $b(b(x)) = 1 - (1 - x) = x$ and $b(0) = 1 \ne 0$. So both are involutions. And $ab(x) = a(1 - x) = x - 1$, so $(ab)^k(x) = x - k$, which is the identity exactly when $n \mid k$: $|ab| = n$. *Infinite order:* the same formulas on the integers give $(ab)^k(x) = x - k$, the identity only for $k = 0$. These maps are the symmetries of a regular $n$-gon in disguise ([[grp.zoo.dn]]), and on the integers the infinite dihedral group ([[grp.zoo.infinite-dihedral]]).

(d) $ba = b^{-1} a^{-1} = (ab)^{-1}$, so $|ba| = |ab|$ and the two are inverse to each other. Moreover $a (ab) a^{-1} = a a b a = ba = (ab)^{-1}$: conjugating by $a$ inverts $ab$. The relations $a^2 = b^2 = e$ and nothing else therefore describe a group made of the powers of $r = ab$ and the products $r^i a$, a dihedral group. A reader might also find: if $|ab|$ is odd, then $a$ and $b$ are conjugate ($b = r^{-(n+1)/2}\, a \, r^{(n+1)/2}$ in the models above), which can be checked in $S_3$.

**Techniques.** [[tech.realise-inside-a-concrete-group]]; [[tech.tabulate-and-guess]].

**Where else.** [[grp.foundations.false-product-of-finite-orders-finite]]; [[grp.zoo.dn]]; [[grp.zoo.infinite-dihedral]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-power.20 form=explore marking=judged level=3 check=attacked -->
**Exercise 20.** Let $g$ have finite order $n$ and let $k$ be an integer. For which powers $x$ of $g$ does the equation $y^k = x$ have a solution $y$ among the powers of $g$, and how many solutions does it have? Work out $n = 12$, $k = 8$ first, then state and prove the general answer.

<details>
<summary>Solution</summary>

*The case $n = 12$, $k = 8$.* For $y = g^j$, $y^8 = g^{8j}$. As $j$ runs through $0, \dots, 11$, $8j$ modulo $12$ runs through $0, 8, 4, 0, 8, 4, \dots$: the values are $e, g^8, g^4$, each reached by four $j$. For example $g^4$ is reached by $j = 2, 5, 8, 11$ (indeed $8 \cdot 2 = 16 \equiv 4$).

*General answer.* Let $d = \gcd(n, k)$. The equation $y^k = x$ has a solution among the powers of $g$ exactly when $x$ is a power of $g^d$; there are $n/d$ such $x$, and each has exactly $d$ solutions.

*Proof.* The $k$-th powers of the powers of $g$ are the $g^{jk} = (g^k)^j$, which make up $\langle g^k \rangle$; this equals $\langle g^d \rangle$ and has $n/d$ elements by [[grp.foundations.powers-of-a-power]]. Now fix $x = y_0^k$ with $y_0$ a power of $g$. Powers of $g$ commute, so for a power $y$ of $g$, $(y y_0^{-1})^k = y^k y_0^{-k}$ ([[grp.foundations.commuting-powers]]), and $y^k = x$ exactly when $(y y_0^{-1})^k = e$, that is, when $y y_0^{-1}$ is one of the $d$ powers $z$ of $g$ with $z^k = e$ ([[grp.foundations.roots-of-identity-among-powers]]). So the solutions are the $d$ elements $z y_0$, which are different by cancellation. $\blacksquare$

As a check, $(n/d) \cdot d = n$: every power of $g$ is a solution for exactly one $x$. Two cases stand out. If $\gcd(n, k) = 1$, every power of $g$ has exactly one $k$-th root among the powers of $g$. If $k \ge 1$ divides $n$, exactly $n/k$ powers of $g$ are $k$-th powers, each with $k$ roots; for $k = 2$ and $n$ even, half the powers of $g$ are squares. A reader might go on to compare with the whole group: in [[grp.zoo.v4]] the only square is $e$, with four square roots.

**Techniques.** [[tech.fibres-are-cosets]], in the step that all solutions are $z y_0$.

**Where else.** [[grp.homs.first-isomorphism]], where every fibre of a homomorphism is a coset of the kernel; [[grp.foundations.subgroups-of-cyclic]].

</details>

## Techniques in this lesson

**[[tech.bezout-on-exponents]]: write $1$, or a $\gcd$, as a combination and raise an element to it.** Used here in Proof A of [[grp.foundations.powers-of-a-power]] (to write $g^d$ as a power of $g^k$), in Proof B of [[grp.foundations.roots-of-identity-among-powers]] (to trade $m$ for $\gcd(m, n)$), and in Exercises 10 and 18. Where else: [[grp.foundations.commuting-coprime-orders]], [[grp.products.crt]], [[grp.abelian.primary-decomposition]].

**[[tech.compare-sizes-to-force-equality]]: prove one inclusion and count.** Used in Proof B of [[grp.foundations.powers-of-a-power]]. Where else: [[grp.foundations.subgroup]], [[grp.products.internal-direct-product]], [[grp.sylow.order-pq]].

**[[tech.partition-and-compare-sizes]]: cut a finite set into pieces of equal size.** Used in Proof A of [[grp.foundations.order-divides-group-order]] and in Exercise 13. Where else: [[grp.cosets.lagrange]], [[grp.cosets.index-multiplicative]], [[grp.cosets.product-formula]].

**[[tech.act-on-itself-by-translation]]: let the group permute its own elements by left multiplication.** Used in Proof A of [[grp.foundations.order-divides-group-order]], whose cycles are those of $x \mapsto gx$, and in Exercise 13. Where else: [[grp.permutations.cayley]], [[grp.cosets.lagrange]], [[grp.sylow.existence]].

**[[tech.evaluate-a-product-two-ways]]: compute one product in two ways.** Used in Proof B of [[grp.foundations.order-divides-group-order]], where the product of all elements is computed as $P$ and as $g^{|G|} P$. Where else: [[grp.foundations.group]], [[grp.foundations.exponent-two-abelian]], [[grp.homs.homomorphism]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a property across conjugation.** Used in the proof of [[grp.foundations.unique-involution-central]] and in Exercise 16(c). Where else: [[grp.actions.stabilisers-conjugate]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.homs.characteristic-subgroup]].

**[[tech.ask-what-the-proof-used]]: mark where each hypothesis enters.** Used in the comparisons: Proof B of [[grp.foundations.order-divides-group-order]] uses commutativity at two marked steps, and Proof A of [[grp.foundations.powers-of-a-power]] uses only $g^n = e$, not that $n$ is least. Where else: [[grp.actions.orbit-stabiliser]], [[grp.actions.fixed-point-congruence]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** Used in [[grp.foundations.false-power-of-size-is-neutral-in-a-monoid]], [[grp.foundations.false-every-involution-is-central]] and [[grp.foundations.false-solutions-of-x-to-the-m-count-gcd]], and in Exercises 10(c) and 18(d). Where else: [[grp.foundations.false-every-element-has-finite-order]], [[grp.foundations.false-one-sided-cancellation-suffices]].

**[[tech.search-the-small-groups-first]]: try $V_4$, $S_3$, $D_4$, $Q_8$.** Used for the witnesses of the false statements and in Exercises 14, 16 and 17. Where else: [[grp.zoo.counterexamples]], [[grp.zoo.s3]], [[grp.zoo.q8]].

**[[tech.test-against-infinite-groups]]: check a statement in the integers.** Used in Exercises 4(c) and 12(c). Where else: [[grp.zoo.z]], [[grp.zoo.q-and-q-mod-z]], [[grp.zoo.infinite-dihedral]].

**[[tech.realise-inside-a-concrete-group]]: model elements as maps $x \mapsto \pm x + c$.** Used in Exercise 19 and in Witness 2 of [[grp.foundations.false-product-of-finite-orders-finite]]. Where else: [[grp.zoo.dn]], [[grp.zoo.f20]], [[grp.permutations.cayley]].

**[[tech.tabulate-and-guess]]: compute small cases and look for the pattern.** Used in Exercise 19(a) and (b). Where else: [[grp.foundations.totient-sum]], [[grp.classification.order-up-to-15]].

**[[tech.compute-order-as-lcm]]: the order of a product of commuting elements.** Met in Exercise 15, whose flawed step is the hypothesis this move needs. Where else: [[grp.permutations.order-from-cycle-type]], [[grp.foundations.order-of-commuting-product]].

**[[tech.fibres-are-cosets]]: the solutions of $y^k = x$ are one solution times the solutions of $y^k = e$.** Used in Exercise 20. Where else: [[grp.homs.first-isomorphism]], [[grp.actions.orbit-stabiliser]].

## Connections

The theorems here all rest on the formula for $|g^k|$ ([[grp.foundations.order-of-power]]) and on the count of distinct powers ([[grp.foundations.distinct-powers]]), from the lesson [[lesson.grp.foundations.order-of-element]].

*What uses them.* The theorem on the powers of a power is the heart of the subgroups of a cyclic group ([[grp.foundations.subgroups-of-cyclic]]): the subgroup generated by $g^k$ depends only on $\gcd(n, k)$, and the subgroup of order $d$ is the set of solutions of $x^d = e$ found in [[grp.foundations.roots-of-identity-among-powers]]. Part 3 of the powers of a power and part 3 of [[grp.foundations.order-of-power-infinite]] are the lists of generators of a finite and of an infinite cyclic group ([[grp.foundations.generators-of-cyclic]]). Exercise 9 counts the elements of each order, which [[grp.foundations.elements-of-order-d-in-cyclic]] and the counting criterion for cyclic groups ([[lesson.grp.foundations.cyclic-by-counting]]) use.

*What generalises them.* [[grp.foundations.order-divides-group-order]] is the case of Lagrange's theorem ([[grp.cosets.lagrange]]) for the subgroup of powers of $g$. Proof A is Lagrange's argument for that one subgroup, without the word coset: its cycles are the right cosets of $\langle g \rangle$, and they are the orbits of the powers of $g$ acting on $G$ by left multiplication, so the proof is also an instance of the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]) for an action in which every stabiliser is trivial. Exercise 11 specialises the theorem to the units modulo $n$, which gives Euler's and Fermat's theorems.

*Same idea.* [[grp.foundations.unique-involution-central]] and the fact that a Sylow subgroup is normal exactly when it is the only one of its order ([[grp.sylow.normal-iff-unique]]) both say that what is alone of its kind is fixed by conjugation.

*Easily confused with.* The order of a product: for commuting elements it divides the least common multiple ([[grp.foundations.order-of-commuting-product]]); without commuting it can be anything ([[grp.foundations.false-order-of-product-divides-lcm]], [[grp.foundations.false-product-of-finite-orders-finite]]). The count of solutions of $x^m = e$ among the powers of one element against the count in the whole group ([[grp.foundations.false-solutions-of-x-to-the-m-count-gcd]]). Having the same order against having the same powers ([[grp.foundations.false-same-order-same-power]]).

## Check record

**Independent mathematics review, 10 December 2026.** Re-derived the arguments and checked the concrete examples in SageMath. The opening examples use a chosen generator of order $12$. The two false assertions about which element orders occur in a group of order $n$ are equivalent: an element of order $n$ generates the group, and its powers realize every divisor of $n$.

**State.** Written on 5 December 2026 and attacked twice, both times on 5 December 2026, by a second agent given only the lesson file. *Round 1* read the whole lesson, front matter included. It re-derived the rules (E), (S) and (C), every proof (both proofs of the powers of a power, both proofs of the solutions of $x^m = e$, the proof for infinite order, both proofs that $|g|$ divides $|G|$, and the proof that a unique involution is central) and the solutions of all twenty exercises, checked the edge cases $k = 0$, $m = 0$, negative exponents, $u = 0$ or $v = 0$ in Exercise 18, $d = 1$ in Exercise 9 and $k = 0$ in Exercise 20, and recomputed every concrete claim in Python (all agreed: every number, list, table entry, permutation product, matrix product and witness). It found no false claim in a proof, solution or computation; one sentence of a remark was false for $n = 1$ (objection 11). It raised eleven objections, about warrants, well-posedness and wording: three gaps in units and one in the front matter, two unclear passages and five nits. Ten were resolved by a fix to the text; one (objection 7) was answered without changing the unit, though the description of the cited result in the introduction and in `assumes` was made complete. *Round 2* examined only the ten units changed or answered after round 1: the front matter (the `assumes` reasons) and the introduction, the statement of [[grp.foundations.unique-involution-central]] and the remark after it, [[grp.foundations.false-order-of-power-is-quotient]], the proof [[grp.foundations.order-divides-group-order.proof-cycles-of-translation]] (judging the answer to round-1 objection 7), and Exercises 4, 8, 9, 16, 17 and 20. It re-derived the rules (E), (S) and (C), the proof by cycles, the proof that a unique involution is central and every solution in those exercises, and recomputed their concrete claims in Python; all agreed. It judged every round-1 fix to resolve its objection and found no mathematical error, and raised ten objections, about incomplete or untrue descriptions in the front matter and introduction and about wording: one gap (front matter), four unclear passages (three in the front matter and introduction, one in this Check record) and five nits. All ten were resolved by a fix to the text. In total twenty-one objections have been raised in two rounds; none is open, and no unit is disputed. Every unit is marked `attacked`; units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. There will be no third round, so the units changed in the round-2 fix have not been re-attacked: the front matter (`assumes`: three new entries, for [[grp.foundations.eg-orders-of-residues-mod-12]], [[grp.foundations.eg-quarter-turn-and-shear]] and [[grp.foundations.units-of-a-monoid]], and the reasons for [[grp.foundations.order-of-element]], [[grp.foundations.distinct-powers]] and [[grp.foundations.order-of-power]] reworded) and the introduction (the facts taken from the earlier lesson, now with part 2 of [[grp.foundations.order-of-power]]); [[grp.foundations.false-order-of-power-is-quotient]] (its opening sentence); Exercise 8 (the facts allowed in the statement); Exercise 9 (one parenthesis in the solution of (b)); Exercise 16 (one sentence added to the remark in (d), whose claim the script asserts); and this Check record.


**Script.** `checks/order_of_power.py` asserts the concrete claims of the pair (the powers of $2$ modulo $13$, every order in both rows of the table, and the equal sets of powers quoted); of the examples on an element of order $100$, translation by $8$ modulo $12$ (with the cycles of the $8$-th power of a $12$-cycle) and the cycles of left multiplication in $S_3$; of the witnesses to the false statements (the residues modulo $4$, $3$ and $5$; the involutions of $V_4$; the products in $S_3$; the matrices $A$, $C$ and $AC$ with the shear's powers for $-50 \le m \le 50$, and the reflections of the line at sample points; the orders in $S_3$, $V_4$ and $Q_8$; the monoid $\lbrace 0, 1 \rbrace$; the half turn and reflections of the square; the solution counts of $x^2 = e$ in $V_4$ and $S_3$); and the answers to Exercises 1, 2, 3, 4, 6, 7, 8 (the roots of unity represented by residues modulo $n$, together with a floating-point check of the orders in (a)–(c)), 14, 15, 16 and 17. It also tests, as instances only, which do not earn the mark `script`: Exercise 10 (the witness of part (c) in the symmetries of a square, and part (b) for every pair of elements of $S_4$ with $a$ of order $3$ or $4$ and every $k$ coprime to $|a|$), Exercise 11 (parts (c) and (d), and part (a) for $n \le 60$), the statement in the comparison of the proofs of [[grp.foundations.order-divides-group-order]] that in $S_3$ the product of all six elements depends on their order; [[grp.foundations.powers-of-a-power]], [[grp.foundations.roots-of-identity-among-powers]] and the formula of Exercise 9 in the residues modulo $n$ for every $n \le 40$; the characterisations "$n = 1$ or prime" in [[grp.foundations.false-order-of-power-is-quotient]] and "$n \in \lbrace 1, 2, 3, 4, 6 \rbrace$" in [[grp.foundations.false-same-order-same-power]] for $n \le 60$; [[grp.foundations.order-divides-group-order]] in $S_4$, $Q_8$ and the units modulo $n$ for $n \le 40$; the splitting of Exercise 18 for every coprime $m, n$ with $mn \le 60$; the constructions of Exercise 19 for $3 \le n \le 30$; and the answer of Exercise 20 for $n \le 30$. It also asserts, under the unit [[grp.foundations.false-order-of-power-is-quotient]], that "$n \mid km$ and $n \nmid k$ imply $n \mid m$" holds for all $k$ and $m$ exactly when $n = 1$ or $n$ is prime, for $n \le 60$, and, among the instances of Exercise 9, that for $d$ not dividing $n$ the count is $0$ while some $r$ with $0 \le r \le d - 1$ is coprime to $d$. The general proofs, the theorems and the exercises not marked `script` are checked by no script.

**Objections from the first attack.**

1. `grp.foundations.unique-involution-central`, gap. The remark after the statement justified $|c^{-1}| = |c|$ by [[grp.foundations.order-of-conjugate]], but $c^{-1}$ is not in general a conjugate of $c$; and it treated only order $d \ge 3$, leaving out infinite order. Fixed: the remark now covers "order $d \ge 3$, or infinite order", and justifies $|c^{-1}| = |c|$ by [[grp.foundations.order-of-power]] with $k = -1$ ($n/\gcd(n, -1) = n$ for finite order, part 2 for infinite order); the `assumes` reasons for both results were updated.
2. `x.grp.foundations.order-of-power.16`, gap. The solution of (e) used the same wrong warrant for $|c^{-1}| = 3$. Fixed: it now cites [[grp.foundations.order-of-power]] with $k = -1$, $3/\gcd(3, -1) = 3$; the `assumes` reason for [[grp.foundations.order-of-conjugate]] now names only Exercise 16(c).
3. `x.grp.foundations.order-of-power.17`, gap. Part (c) borrowed the faulty warrant of Exercise 16(e); part (e) attributed "a group of odd order has no involution" to [[grp.foundations.even-order-has-involution]], which the `assumes` reason described as giving only the odd count for even order. Fixed: (c) now cites [[grp.foundations.order-of-power]] with $k = -1$. In (e) the odd case is now derived from this lesson's [[grp.foundations.order-divides-group-order]] (an involution has order $2$, which would divide an odd $|G|$), and the even case cites part 3 of [[grp.foundations.even-order-has-involution]]. The cited result does state both facts (its parts 2 and 3, in [[lesson.grp.foundations.order-of-element]]), so the old warrant was sound; what was wrong was the `assumes` reason, which now names both parts.
4. `lesson.grp.foundations.order-of-power` (front matter `assumes`), gap. Proof A of [[grp.foundations.order-divides-group-order]], Exercise 12(b) and the false statement on products of elements of finite order use [[grp.foundations.finite-group-is-torsion]], which was not in `assumes`. Fixed: added, with that reason.
5. `x.grp.foundations.order-of-power.04`, unclear. The verdict "False" for (c), "if $|g^2| = |g|$ then $|g|$ is odd", rested on reading "infinity is not odd" as making the conclusion false; a reader who takes "odd" to presuppose finite order would say "True". Fixed: (c) now reads "then $|g|$ is finite and odd" (still False, with the integers as witness), and the solution states as a remark that the version with $|g|$ assumed finite is true.
6. `x.grp.foundations.order-of-power.16`, unclear. In (d), "only the cyclic rearrangements of $abc$ are conjugate to it" read as a universal claim, which is false for particular elements (in an abelian group every rearrangement equals $abc$). Fixed: the remark now says that only the cyclic rearrangements are conjugate to $abc$ for every choice of $a, b, c$, and that for particular elements another rearrangement can be.
7. `grp.foundations.order-divides-group-order.proof-cycles-of-translation`, nit. The step "$g^i = g^j$ if and only if $n$ divides $i - j$" was credited to [[grp.foundations.distinct-powers]], which as this lesson described it says only that $e, g, \dots, g^{n-1}$ are $n$ different elements; Exercise 13, step (1), repeats the step. Answered: part 1 of [[grp.foundations.distinct-powers]], as stated in [[lesson.grp.foundations.order-of-element]], is exactly the equivalence "$g^i = g^j$ if and only if $n \mid i - j$", so the citation is right and the proof and Exercise 13 stand. The fault was in this lesson's description of the result; the introduction and the `assumes` reason now state the equivalence.
8. `x.grp.foundations.order-of-power.09`, nit. The set-up fixed $d$ as a divisor of $n$ and then (b) asked about a $d$ that does not divide $n$; the answer never said that the equality fails. Fixed: (b) now asks, for a positive integer $d$ that does not divide $n$, for the count and whether the equality still holds; the answer is $0$, so the equality fails, since some $r$ with $0 \le r \le d - 1$ is coprime to $d$. The script asserts this for $n \le 40$ among the instances.
9. `x.grp.foundations.order-of-power.20`, nit. "If $k$ divides $n$, exactly $n/k$ powers of $g$ are $k$-th powers, each with $k$ roots" is meaningless for negative $k$. Fixed: "If $k \ge 1$ divides $n$".
10. `x.grp.foundations.order-of-power.08`, nit. The solution of (d) used that a polynomial of degree $18$ has at most $18$ complex roots, which the statement did not allow. Fixed: the statement now allows that a non-zero polynomial of degree $N$ has at most $N$ complex roots, and the solution says it uses that fact.
11. `grp.foundations.false-order-of-power-is-quotient`, nit. "'$n \mid km$ and $n \nmid k$ imply $n \mid m$' holds for every $k$ exactly when $n$ is prime" is false for $n = 1$, where it holds vacuously. Fixed: "for all integers $k$ and $m$ exactly when $n = 1$ or $n$ is prime", with the reason for $n = 1$; the script now asserts this for $n \le 60$.

**Objections from the second attack.**

1. `lesson.grp.foundations.order-of-power`, unclear. The `assumes` reason for [[grp.foundations.order-of-element]] said that every proof uses the criterion "$g^k = e$ exactly when $|g|$ divides $k$", which is untrue: both proofs of the powers of a power, the proof for infinite order, Proof A of the divisibility of $|G|$ and the proof on a unique involution do not. Fixed: the reason now says that the definition of $|g|$ is used throughout and the criterion wherever an exponent of $g$ is shown to be a multiple of $|g|$, with two instances named, and no longer claims a complete list.
2. `lesson.grp.foundations.order-of-power`, unclear. The `assumes` reason for [[grp.foundations.order-of-power]] said the formula is used "in most false statements" (only three of eleven use it) and named only Proof B of the powers of a power, though Proof A uses it too. Fixed: the reason now names both proofs of the powers of a power and of the solutions of $x^m = e$, the pair and the example of translation by $8$, the three false statements on the order of a power, on the order of a root and on equal orders, and "many exercises".
3. `lesson.grp.foundations.order-of-power`, unclear. The introduction said that the lesson takes "three facts" from [[lesson.grp.foundations.order-of-element]], but the remark after [[grp.foundations.unique-involution-central]] also uses part 2 of [[grp.foundations.order-of-power]] (the infinite case), and Exercise 17(e) uses [[grp.foundations.even-order-has-involution]]. Fixed: the introduction now says "three main facts (others are cited where they are used)" and states part 2 of [[grp.foundations.order-of-power]] after the formula.
4. `lesson.grp.foundations.order-of-power`, gap. Units used as warrants were missing from `assumes`: [[grp.foundations.eg-quarter-turn-and-shear]] (Witness 1 of [[grp.foundations.false-product-of-finite-orders-finite]] takes from it that $A$ has order $4$ and the shear infinite order), [[grp.foundations.eg-orders-of-residues-mod-12]] (the pair's orders modulo $12$) and [[grp.foundations.units-of-a-monoid]] (the closing remark of the monoid false statement). Fixed: all three added to `assumes`, each with the use it serves; section 4 of the format asks `assumes` to list what the default route takes as known, and does not exclude examples.
5. `lesson.grp.foundations.order-of-power`, nit. The `assumes` reason for [[grp.foundations.distinct-powers]] described Proof A of the divisibility of $|G|$ as using the equivalence only "to find $n$ different elements in each cycle", though it also uses the other direction to show that the cycle has no further elements, and it left out other uses. Fixed: the reason now says the proof uses the equivalence in both directions to show that each cycle has exactly $n$ elements, and adds both proofs of the powers of a power, both proofs of the solutions of $x^m = e$ and Exercises 4(e) and 7(a), "among" several exercises.
6. `grp.foundations.false-order-of-power-is-quotient`, nit. The opening sentence spoke of "this blueprint entry", authoring jargon the reader has never met. Fixed: "A related false formula, $|g^k| = n/k$, is treated in [[grp.foundations.false-order-of-power-is-n-over-k]]."
7. `x.grp.foundations.order-of-power.09`, nit. In (b), the parenthesis "($r = 1$ if $d \ge 2$, and $r = 0$ if $d = 1$ …)" covers the case $d = 1$, which cannot occur for a $d$ that does not divide $n$. Fixed: "($r = 1$, since $d \ge 2$: the case $d = 1$ does not arise here, because $1$ divides $n$)". The letter $d$ is kept for the non-divisor, since the text says explicitly that it no longer divides $n$, and $e$ is the identity in this lesson.
8. `x.grp.foundations.order-of-power.08`, nit. The list of facts allowed in the statement omitted the law $(e^{i\theta})^m = e^{im\theta}$, which the solution of (a) uses to write $\zeta_n^m = e^{2\pi i m/n}$. Fixed: the statement now also allows that $(e^{i\theta})^m = e^{im\theta}$ for every real $\theta$ and every integer $m$.
9. `x.grp.foundations.order-of-power.16`, nit. The remark in (d) says that only the cyclic rearrangements are conjugate to $abc$ for every choice of $a, b, c$, but the witness covers $cba$ only, not the other non-cyclic rearrangements $acb$ and $bac$. Fixed: a sentence now says that $acb$ and $bac$ are cyclic rearrangements of $cba$, hence conjugate to it, so with the same $a, b, c$ both have order $3$ while $abc = e$. The script asserts $|acb| = |bac| = 3$ for these elements.
10. `lesson.grp.foundations.order-of-power` (this Check record), unclear. The State paragraph said that round 1 "found no false claim", while round-1 objection 11 records a sentence that was false for $n = 1$. Fixed: the paragraph now says that round 1 found no false claim in a proof, solution or computation, and that one sentence of a remark was false for $n = 1$.
