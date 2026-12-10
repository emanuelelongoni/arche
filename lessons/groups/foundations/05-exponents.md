---
id: lesson.grp.foundations.exponents
title: Powers, the laws of exponents and commuting elements
cluster: grp.foundations
state: draft
assumes:
  - id: grp.foundations.laws-of-exponents
    reason: Every proof computes with integer powers by a^m a^n = a^(m+n), (a^m)^n = a^(mn) and (a^n)^-1 = a^-n; the theorem on commuting powers takes (ab)^n = a^n b^n for commuting a, b from statement 4 there.
  - id: grp.foundations.cancellation
    reason: Cancelling a factor, by multiplying by its inverse on one side or on both, is used in the discussion of the pair, in the consequence of the shifted law (both proofs), in the proofs of the square law, of exponent two (Proof A), of three consecutive exponents and of the cube law, and in the solutions of Exercises 2(d), 9, 11 and 20(a), where 20(a) cancels on the right only.
  - id: grp.foundations.inverse-of-product
    reason: Proof B for groups of exponent two uses (ab)^-1 = b^-1 a^-1, and so do the discussion of the pair ((ab)^-1 = b^-1 a^-1 = ba), the regrouping proof of the shifted law for n of at most 0, the chain tu = (tu)^-1 = u^-1 t^-1 = ut in the false statement on involutions, the remark that the law at 6 in S_3 is the reversal rule in the false statement on one exponent law, and the solutions of Exercises 2(c), 10(a), 11, 16 and 19(b).
  - id: grp.foundations.generalised-associativity
    reason: The regrouping proof of the shifted law reads the word abab...ab with its brackets moved.
  - id: grp.foundations.integer-powers
    reason: The definition of a^n for every integer n, used throughout; the example on multiples in Z/12 and Exercise 2 read it in additive notation, where a^n is the multiple na.
  - id: grp.foundations.powers-in-a-monoid
    reason: Exercise 3 and the solution of Exercise 19(a) use the powers with exponents of at least 0 in a monoid and their laws.
  - id: grp.foundations.eg-residues-under-addition
    reason: The example on multiples in Z/12 and Exercises 1(c) and 2(e) compute in the residues modulo 12 under addition.
  - id: grp.foundations.distinct-powers
    reason: The solution of Exercise 12 uses that an element of order k has exactly k distinct powers, so that the subgroup of its powers has k elements.
  - id: grp.foundations.even-order-has-involution
    reason: The remark after the solution of Exercise 12 uses that a group of even order has an involution.
  - id: grp.foundations.order-of-conjugate
    reason: Its first statement, (x g x^-1)^k = x g^k x^-1 for every integer k, is used by Proof B of the theorem on commuting powers, by the conjugation proof of the shifted law, by the example of the relation that forces b^31 = e and by Exercises 6, 7 and 14. Its third statement, that conjugate elements have the same order, is cited in the comparison after the proofs of the shifted law, to say that ab and ba have the same order.
  - id: grp.foundations.order-of-element
    reason: The cube law is stated with elements of order 3, its proof uses that g^3 = e forces the order of g to divide 3, the false statement on commuting powers uses a^k = e for a of order k, and Exercises 7, 12, 13, 14 and 17 use orders of elements.
  - id: grp.foundations.involution
    reason: The theorem on groups of exponent two is stated also as "every element other than e is an involution".
  - id: grp.cosets.centre
    reason: The cube law concludes that every cube lies in the centre; Exercise 17 uses the centre of a group, and Exercise 20(b) shows that X^2 is not in the centre of the Heisenberg group over F_3.
  - id: grp.zoo.s3
    reason: The pair, the example on exponent laws in S_3, the five false statements on involutions, on commuting powers (its cheapest witness), on one exponent law, on two consecutive exponents and on the transitivity of commuting, and Exercises 4, 8, 10, 16 and 18 compute with the permutations of three points, composed right to left.
  - id: grp.zoo.units-mod-n
    reason: The pair computes in the units modulo 8 and Exercise 1 in the units modulo 7, under multiplication.
  - id: grp.zoo.s4
    reason: The second witness to the false statement that commuting is transitive, and Exercise 15.
  - id: grp.zoo.a4
    reason: The smaller witness to the weaker form, without the condition on elements of order 3, of the false statement that the cube law for one pair makes the pair commute, and Exercise 18.
  - id: grp.zoo.f20
    reason: The witness to the false statement that the cube law for one pair makes the pair commute in a group with no element of order 3 is the group of the maps x -> ux + t of the residues modulo 5, which has order 20.
  - id: grp.zoo.d4
    reason: The witness to the false statement that commuting powers make commuting elements, one witness to the false statement that one exponent law forces commutativity, the search reported in the false statement on the cube law for one pair, and Exercises 16 and 18.
  - id: grp.zoo.q8
    reason: Exercises 16 and 18, and the search reported in the false statement on the cube law for one pair, compute in the quaternion group.
  - id: grp.zoo.heisenberg-p
    reason: The witness to the false cube law, and to the false statement on two consecutive exponents, is the Heisenberg group over F_3, realised as the upper unitriangular 3 by 3 matrices. Exercise 16 takes its product with a cyclic group of order 2, Exercise 17 shows that it is the smallest witness to the false cube law, and Exercise 20(b) computes X^2 Y and Y X^2 in it.
  - id: grp.zoo.v4
    reason: The solution of Exercise 15 uses that e and the three products of two disjoint transpositions in S_4 commute with one another, a copy of the Klein four-group.
  - id: grp.zoo.c7-c3
    reason: Only a pointer. The solution of Exercise 14(d) names the group of order 21 it builds as a model of this group; nothing about it is used.
  - id: grp.foundations.order-divides-group-order
    reason: Only a pointer, to a unit of the next lesson. The solution of Exercise 12 gets that the order of an element divides the order of the group from Lagrange's theorem and the count of distinct powers, and names this unit as the same fact stated in the next lesson; nothing in it is used.
  - id: grp.foundations.powers-of-a-power
    reason: Only a pointer, to a unit of the next lesson. The false statement that commuting powers make commuting elements proves inline the one case it needs (if a has finite order k and m is coprime to k, then a is a power of a^m) and names this unit as the full account; nothing in it is used.
  - id: grp.zoo.cn
    reason: Exercise 4 uses the cyclic group of order 2, and Exercise 16 the cyclic group of order 3 (in the product with Q_8) and the cyclic group of order 2 (in the product with the Heisenberg group over F_3).
  - id: grp.products.direct-product
    reason: The solution of Exercise 16 tests a conjecture on the direct product of Q_8 and a cyclic group of order 3, with componentwise multiplication, and then on the direct product of the Heisenberg group over F_3 and a cyclic group of order 2.
  - id: grp.cosets.centraliser
    reason: Exercise 5 shows that the elements commuting with a fixed element are closed under products and inverses, and names that set as the centraliser.
  - id: grp.cosets.lagrange
    reason: The witness to the false statement on the cube law for one pair has order 20, so it has no element of order 3. The solutions of Exercises 12, 13 and 17 use that the order of an element of a finite group divides the order of the group, and Exercise 17 also uses [G:K] = [G:H][H:K].
  - id: grp.actions.cauchy
    reason: The solutions of Exercises 13 and 17 use that every prime dividing the order of a finite group is the order of some element.
  - id: grp.cosets.quotient-by-centre-cyclic
    reason: The solution of Exercise 17 uses that a group whose quotient by its centre is cyclic is abelian.
  - id: grp.pgroups.order-p-squared
    reason: The solution of Exercise 17 uses that a group of order 9 is abelian.
techniques:
  - tech.evaluate-a-product-two-ways
  - tech.transport-structure-along-an-isomorphism
  - tech.check-on-generators
  - tech.bezout-on-exponents
  - tech.compare-sizes-to-force-equality
  - tech.rewrite-to-a-normal-form
  - tech.realise-inside-a-concrete-group
  - tech.expand-one-plus-nilpotent-binomially
  - tech.drop-a-hypothesis
  - tech.ask-what-the-proof-used
  - tech.search-the-small-groups-first
  - tech.tabulate-and-guess
  - tech.fibres-are-cosets
  - tech.rule-out-cyclic-central-quotient
connections:
  - from: grp.foundations.square-law-abelian
    rel: specialises
    to: grp.foundations.shifted-power-law
    reason: For n = 2 the shifted law says that (ab)^2 = a^2 b^2 holds exactly when ba = ab, which is the square law for one pair.
  - from: grp.foundations.cube-law
    rel: uses
    to: grp.foundations.shifted-power-law
    reason: The case n = 3 of the shifted law turns the cube law into (ab)^2 = b^2 a^2 for all a, b, the first step of the proof.
  - from: grp.foundations.cube-law
    rel: same-idea-as
    to: grp.foundations.three-consecutive-powers
    reason: Both compare the law at exponents n and n + 1 to get a b^n = b^n a; the cube law first derives the law at exponent 4 from the law at exponent 3 instead of assuming it.
  - from: grp.foundations.exponent-two-abelian
    rel: specialises
    to: grp.foundations.square-law-abelian
    reason: If every square is e then both sides of (ab)^2 = a^2 b^2 are e for every pair, so the square law applies; this is Proof A.
  - from: grp.foundations.commuting-powers
    rel: uses
    to: grp.foundations.order-of-conjugate
    reason: Proof B reads ab = ba as a b a^-1 = b and applies (x g x^-1)^k = x g^k x^-1 with x = a and g = b.
  - from: grp.foundations.commuting-powers
    rel: illuminates
    to: grp.cosets.centraliser
    reason: Proof B shows that the elements commuting with a are the elements fixed by conjugation by a, a map that respects products and inverses; so they are closed under products and inverses (Exercise 5), which is why the centraliser is a subgroup.
  - from: grp.foundations.exponent-two-order
    rel: uses
    to: grp.foundations.exponent-two-abelian
    reason: The doubling argument for a finite group in which every square is e needs H together with aH to be a subgroup for a subgroup H and an element a outside it, which uses that the group is abelian.
  - from: grp.foundations.false-exponent-three-abelian
    rel: specialises
    to: grp.foundations.false-cube-law-abelian
    reason: A group in which every cube is e satisfies the cube law with both sides equal to e, so the claim that such groups are abelian is the false cube-law claim restricted to them; the Heisenberg group over F_3 refutes both.
checks:
  scripts: [checks/exponents.py]
  attack: {date: 2026-12-05, objections: 14, open: 0, note: "two rounds: round 1 read the whole lesson, front matter included (6 objections); round 2 the 8 items changed in round 1, front matter included (8 objections)"}
---

# Powers, the laws of exponents and commuting elements

Throughout, $G$ is a group with identity $e$, written multiplicatively. For $a \in G$ and every integer $n$ the power $a^n$ is defined in [[grp.foundations.integer-powers]], and the laws of exponents hold ([[grp.foundations.laws-of-exponents]], in [[lesson.grp.foundations.first-consequences]]): $a^m a^n = a^{m+n}$, $(a^m)^n = a^{mn}$ and $(a^n)^{-1} = a^{-n}$ for all integers $m, n$, and $(ab)^n = a^n b^n$ whenever $ab = ba$. These are used below without further comment. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$.

This lesson is about the last of those laws. It asks what $(ab)^n = a^n b^n$ needs, what survives of it when $a$ and $b$ do not commute, and when a law of this kind, holding for every pair of elements, forces the whole group to be abelian.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-transpositions-and-units-mod-8 check=attacked,script -->
**Squaring a product, twice.**

*Case 1: two transpositions of $S_3$.* Let $a = (1\,2)$ and $b = (1\,3)$, permutations of the set with elements $1, 2, 3$ ([[grp.zoo.s3]]). To find $ab$, follow each point through $b$ first and then through $a$: $1 \mapsto 3 \mapsto 3$, $3 \mapsto 1 \mapsto 2$, $2 \mapsto 2 \mapsto 1$. So $ab = (1\,3\,2)$, and

$$(ab)^2 = (1\,3\,2)(1\,3\,2) = (1\,2\,3).$$

On the other side $a^2 = b^2 = e$, so $a^2 b^2 = e$. Here $(ab)^2 \ne a^2 b^2$.

*Case 2: two units modulo $8$.* The residues $1, 3, 5, 7$ modulo $8$ form a group under multiplication ([[grp.zoo.units-mod-n]]). Let $a = 3$ and $b = 5$. Then $ab = 15 \equiv 7$ and $(ab)^2 = 49 \equiv 1$, while $a^2 = 9 \equiv 1$ and $b^2 = 25 \equiv 1$, so $a^2 b^2 \equiv 1$. Here $(ab)^2 = a^2 b^2$.

**Prompt.** Write both sides as words in the letters $a$ and $b$: $(ab)^2 = abab$ and $a^2b^2 = aabb$. In which positions do the two words differ? What decides, in each case, whether the two products are equal? In Case 1, compare $(ab)^2$ with $ba$.

<details>
<summary>What the two cases share</summary>

The words $abab$ and $aabb$ have the same first letter and the same last letter, and differ in the middle: $ba$ against $ab$. Multiplying an equation on the left by $a^{-1}$ and on the right by $b^{-1}$ can be undone by multiplying by $a$ and $b$ ([[grp.foundations.cancellation]]), so $abab = aabb$ holds exactly when $ba = ab$. In Case 2 multiplication of residues is commutative, so equality was bound to hold. In Case 1 the two products differ: $ab = (1\,3\,2)$, while $ba$ is $(1\,2\,3)$ ($1 \mapsto 2 \mapsto 2$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 3 \mapsto 1$). In fact $(ab)^2 = (1\,2\,3) = ba$: the square of $ab$ is the product in the other order, because $ab$ has order $3$, so $(ab)^2 = (ab)^{-1} = b^{-1}a^{-1} = ba$.

Case 2 shows one more thing. There every element squares to $1$, and the group is commutative. That is not a coincidence: [[grp.foundations.exponent-two-abelian]]. In Case 1 not every square is $e$; the square of $(1\,3\,2)$ is $(1\,2\,3)$.

</details>

## Statements

The definition of integer powers and the laws of exponents are units of the previous lesson: [[grp.foundations.integer-powers]] and [[grp.foundations.laws-of-exponents]]. The statement that conjugation carries powers to powers, $(x g x^{-1})^k = x g^k x^{-1}$ for every integer $k$, is statement 1 of [[grp.foundations.order-of-conjugate]] in [[lesson.grp.foundations.order-of-element]]. The units below are new.

<!-- unit: kind=theorem id=grp.foundations.commuting-powers check=attacked -->
**Theorem (powers of commuting elements commute).** Let $a, b \in G$ with $ab = ba$. Then for all integers $m$ and $n$:

1. $a^m b^n = b^n a^m$;
2. $(ab)^n = a^n b^n$.

Statement 2 is statement 4 of [[grp.foundations.laws-of-exponents]], repeated so that what is known about a commuting pair stands in one place. Statement 1 for all $m$ and $n$ contains $ab = ba$ as its case $m = n = 1$, so its converse is true. The converse for one fixed exponent $m$, with $n = 1$, is true for $m = 1$ and $m = -1$ and false in general, for instance for $m = 0$ and for $m = 2$: [[grp.foundations.false-commuting-powers-give-commuting]].

<!-- unit: kind=theorem id=grp.foundations.shifted-power-law check=attacked -->
**Lemma (the shifted law).** Let $a, b \in G$. For every integer $n$,

$$(ab)^n = a\,(ba)^{n-1}\,b .$$

Consequently $(ab)^n = a^n b^n$ if and only if $(ba)^{n-1} = a^{n-1} b^{n-1}$.

In the second condition the product on the left is $ba$, but the powers on the right are in the order $a$, then $b$.

<!-- unit: kind=theorem id=grp.foundations.square-law-abelian check=attacked -->
**Theorem (the square law).** For $a, b \in G$, $(ab)^2 = a^2 b^2$ if and only if $ab = ba$. Hence $G$ is abelian if and only if $(ab)^2 = a^2 b^2$ for all $a, b \in G$.

<!-- unit: kind=theorem id=grp.foundations.exponent-two-abelian check=attacked -->
**Theorem (exponent two forces commutativity).** Suppose that $x^2 = e$ for every $x \in G$. Equivalently, every element of $G$ other than $e$ has order $2$, that is, is an involution ([[grp.foundations.involution]]). Then $G$ is abelian.

The two forms of the hypothesis agree: $x^2 = e$ holds for $x = e$, and for $x \ne e$ it says that the order of $x$ is $2$, since $x^1 = x \ne e$.

<!-- unit: kind=theorem id=grp.foundations.three-consecutive-powers check=attacked -->
**Theorem (three consecutive exponents).** Let $a, b \in G$ and let $n$ be an integer. If $(ab)^k = a^k b^k$ for $k = n$, $k = n + 1$ and $k = n + 2$, then $ab = ba$.

Consequently, if for some integer $n$ the three laws $(ab)^k = a^k b^k$, $k = n, n+1, n+2$, hold for all $a, b \in G$, then $G$ is abelian. The theorem is about one pair: only the three equations for that pair are used. Two consecutive exponents do not suffice: [[grp.foundations.false-two-consecutive-powers]].

<!-- unit: kind=theorem id=grp.foundations.cube-law check=attacked -->
**Theorem (the cube law).** Suppose that $(ab)^3 = a^3 b^3$ for all $a, b \in G$. Then:

1. $(ab)^2 = b^2 a^2$ for all $a, b \in G$;
2. $(ab)^4 = a^4 b^4$ for all $a, b \in G$;
3. every cube lies in the centre ([[grp.cosets.centre]]): $x^3 g = g x^3$ for all $x, g \in G$;
4. if moreover no element of $G$ has order $3$, then $G$ is abelian.

Only statement 4 concludes that $G$ is abelian, and it needs both hypotheses. The hypothesis on all pairs cannot be weakened to one pair: for one pair, even in a group with no element of order $3$, the law at $3$ does not make the pair commute ([[grp.foundations.false-cube-law-for-one-pair]]). Without the condition on elements of order $3$, even the law for all pairs leaves pairs that do not commute, and statement 4 fails ([[grp.foundations.false-cube-law-abelian]]).

## Proofs

<!-- unit: kind=proof id=grp.foundations.commuting-powers.proof-move-one-factor-at-a-time of=grp.foundations.commuting-powers check=attacked -->
**Proof A of the theorem on commuting powers: move one factor at a time.**

*Idea.* Move $a$ past the copies of $b$ one at a time to get $a b^n = b^n a$. Then $b^n$ and $a$ are a commuting pair, and the same argument moves $b^n$ past the copies of $a$.

*Step 1: $a b^n = b^n a$ for every integer $n$.* For $n \ge 0$ use induction on $n$. For $n = 0$ both sides are $a$. If $a b^n = b^n a$ for some $n \ge 0$, then

$$a b^{n+1} = (a b^n) b = (b^n a) b = b^n (a b) = b^n (b a) = b^{n+1} a ,$$

using $b^{n+1} = b^n b$ (the laws of exponents) at both ends, the induction hypothesis in the second step and $ab = ba$ in the fourth. For $n = -k$ with $k \ge 1$, multiply the equation $a b^k = b^k a$ on the left and on the right by $b^{-k}$:

$$b^{-k} a b^{k} b^{-k} = b^{-k} b^{k} a b^{-k} .$$

Since $b^k b^{-k} = b^{-k} b^k = e$, this reads $b^{-k} a = a b^{-k}$.

*Step 2.* Fix $n$ and put $c = b^n$. Step 1 says $ac = ca$. So $c$ and $a$ form a commuting pair, and Step 1 applied to that pair, with $c$ in the place of $a$ and $a$ in the place of $b$, gives $c a^m = a^m c$ for every integer $m$. That is $b^n a^m = a^m b^n$, statement 1.

Statement 2 is statement 4 of [[grp.foundations.laws-of-exponents]], proved in Step 5 of [[grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one]]. $\blacksquare$

*Uses.* [[grp.foundations.laws-of-exponents]].
*Packaging.* Induction on $n \ge 0$, a reflection to negative $n$, then the result applied to a second pair.

<!-- unit: kind=proof id=grp.foundations.commuting-powers.proof-conjugation-fixes-powers of=grp.foundations.commuting-powers check=attacked -->
**Proof B of the theorem on commuting powers: conjugation by $a$ fixes $b$, so it fixes $b^n$.**

*Idea.* The equation $ab = ba$ says that conjugating $b$ by $a$ leaves it unchanged. Conjugation carries powers to powers, so it leaves every power of $b$ unchanged too.

Multiplying $ab = ba$ on the right by $a^{-1}$ gives $a b a^{-1} = b$, and multiplying that on the right by $a$ gives back $ab = ba$; so the two equations are equivalent. By statement 1 of [[grp.foundations.order-of-conjugate]], with $x = a$ and $g = b$, for every integer $n$

$$a b^n a^{-1} = (a b a^{-1})^n = b^n ,$$

and multiplying on the right by $a$ gives $a b^n = b^n a$. Put $c = b^n$. Then $ca = ac$, which is equivalent to $c a c^{-1} = a$, and the same statement with $x = c$ and $g = a$ gives $c a^m c^{-1} = (c a c^{-1})^m = a^m$ for every integer $m$. Multiplying on the right by $c$: $b^n a^m = a^m b^n$. Statement 2 is cited as in Proof A. $\blacksquare$

*Uses.* [[grp.foundations.order-of-conjugate]] (statement 1), [[grp.foundations.laws-of-exponents]].
*Packaging.* Direct; the induction is inside the cited statement.

**Comparing the two proofs.** Proof A works with letters: it needs only the definition of powers and the hypothesis, and it shows each exchange. Proof B works with a map: the elements that commute with $a$ are exactly the elements $x$ with $a x a^{-1} = x$, the fixed points of conjugation by $a$, and conjugation respects products and inverses. So anything built from $b$ by products and inverses is fixed as well. Proof B therefore gives more for no extra work: $a$ commutes with every product of elements that commute with $a$ and of their inverses (Exercise 5). That is the reason the elements commuting with $a$ form a subgroup, the centraliser ([[grp.cosets.centraliser]]). Both proofs rest on an induction over the exponent; in Proof B it sits inside the cited statement on conjugates. They are two ideas in the sense of this library, because Proof B's step, "a map that respects products fixes whatever is built from its fixed points", is the one that generalises.

<!-- unit: kind=proof id=grp.foundations.shifted-power-law.proof-regroup-the-word of=grp.foundations.shifted-power-law check=attacked -->
**Proof A of the shifted law: regroup the word.**

*Idea.* For $n \ge 1$ the word $abab\cdots ab$ with $2n$ letters is $a$, then $n - 1$ copies of $ba$, then $b$. For $n \le 0$ there is no word to regroup, and inverses do the work.

*$n \ge 1$.* $(ab)^n$ is the product of $n$ copies of $ab$, that is, of the $2n$ letters $a, b, a, b, \ldots, a, b$ in this order. By generalised associativity ([[grp.foundations.generalised-associativity]]) the letters may be grouped as the first letter $a$, then the $n - 1$ pairs $ba$, then the last letter $b$. So $(ab)^n = a (ba)^{n-1} b$.

*$n = 0$.* By the reversal rule ([[grp.foundations.inverse-of-product]]), $(ba)^{-1} = a^{-1} b^{-1}$, so $a (ba)^{-1} b = a a^{-1} b^{-1} b = e = (ab)^0$.

*$n = -k$ with $k \ge 1$.* By the reversal rule and the case $n = k$ already proved,

$$(ab)^{-k} = \big((ab)^k\big)^{-1} = \big(a (ba)^{k-1} b\big)^{-1} = b^{-1} (ba)^{-(k-1)} a^{-1} = b^{-1} (ba)^{-k} (ba) a^{-1} = b^{-1} (ba)^{-k} b ,$$

where the fourth step writes $-(k-1) = -k + 1$ and uses $x^{-k+1} = x^{-k} x$. On the other side, $a (ba)^{-k-1} b = a (ba)^{-1} (ba)^{-k} b = a a^{-1} b^{-1} (ba)^{-k} b = b^{-1} (ba)^{-k} b$. The two agree.

*The consequence.* By the laws of exponents $a^n = a\,a^{n-1}$ and $b^n = b^{n-1} b$, so $(ab)^n = a^n b^n$ reads $a (ba)^{n-1} b = a \, a^{n-1} b^{n-1} \, b$. Cancelling $a$ on the left and $b$ on the right ([[grp.foundations.cancellation]]) gives $(ba)^{n-1} = a^{n-1} b^{n-1}$; multiplying that on the left by $a$ and on the right by $b$ gives the equation back. $\blacksquare$

*Uses.* [[grp.foundations.generalised-associativity]], [[grp.foundations.inverse-of-product]], [[grp.foundations.laws-of-exponents]], [[grp.foundations.cancellation]].
*Packaging.* Direct, in three cases on the sign of $n$.

<!-- unit: kind=proof id=grp.foundations.shifted-power-law.proof-conjugate-by-a of=grp.foundations.shifted-power-law check=attacked -->
**Proof B of the shifted law: $ab$ is a conjugate of $ba$.**

*Idea.* Conjugating $ba$ by $a$ gives $ab$. Conjugation carries powers to powers, so the $(n-1)$-th powers of $ba$ and $ab$ are conjugate by $a$ too.

First, $a (ba) a^{-1} = (ab)(a a^{-1}) = ab$. By statement 1 of [[grp.foundations.order-of-conjugate]], with $x = a$ and $g = ba$, for every integer $n$

$$a (ba)^{n-1} a^{-1} = (ab)^{n-1} .$$

Multiply both sides on the right by $ab$. The left side becomes $a (ba)^{n-1} a^{-1} a b = a (ba)^{n-1} b$, and the right side becomes $(ab)^{n-1} (ab) = (ab)^n$ by the laws of exponents. The consequence follows as in Proof A. $\blacksquare$

*Uses.* [[grp.foundations.order-of-conjugate]] (statement 1), [[grp.foundations.laws-of-exponents]], [[grp.foundations.cancellation]].
*Packaging.* Direct, with no case split.

**Comparing the two proofs.** Proof A is what one sees on paper, but only for $n \ge 1$; for $n \le 0$ it has to argue again with inverses. Proof B treats every $n$ at once, because the cases on the sign were settled once, in the statement on conjugates. Proof B also shows the reason behind the identity: $ab$ and $ba$ are conjugate, by $a$. So all their powers are conjugate, which is why $ab$ and $ba$ always have the same order (statement 3 of [[grp.foundations.order-of-conjugate]]). Proof A shows instead which letters are cancelled in the consequence, and it is the form used in the proofs below.

<!-- unit: kind=proof id=grp.foundations.square-law-abelian.proof-cancel-outer-factors of=grp.foundations.square-law-abelian check=attacked -->
**Proof of the square law.**

*Idea.* $(ab)^2 = abab$ and $a^2 b^2 = aabb$ share their outer letters; cancel them.

Let $a, b \in G$. If $abab = aabb$, multiplying on the left by $a^{-1}$ and on the right by $b^{-1}$ ([[grp.foundations.cancellation]]) gives $ba = ab$. Conversely, if $ab = ba$ then $abab = a(ba)b = a(ab)b = aabb$. So $(ab)^2 = a^2b^2$ exactly when $ab = ba$. The second sentence follows by applying the first to every pair. This is the case $n = 2$ of [[grp.foundations.shifted-power-law]]. $\blacksquare$

*Uses.* [[grp.foundations.cancellation]].
*Packaging.* Direct, both directions.

<!-- unit: kind=proof id=grp.foundations.exponent-two-abelian.proof-expand-the-square of=grp.foundations.exponent-two-abelian check=attacked -->
**Proof A that exponent two forces commutativity: expand the square.**

*Idea.* Under the hypothesis, $(ab)^2$ and $a^2 b^2$ are both $e$; by the square law the pair commutes.

Let $a, b \in G$. The hypothesis, applied to the three elements $ab$, $a$ and $b$, gives $(ab)^2 = e$ and $a^2 = b^2 = e$. So $abab = e = aabb$. Cancelling $a$ on the left and $b$ on the right gives $ba = ab$ ([[grp.foundations.square-law-abelian]]). As $a$ and $b$ were arbitrary, $G$ is abelian. $\blacksquare$

*Uses.* [[grp.foundations.square-law-abelian]], [[grp.foundations.cancellation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.foundations.exponent-two-abelian.proof-inversion-is-the-identity-map of=grp.foundations.exponent-two-abelian check=attacked -->
**Proof B that exponent two forces commutativity: inversion does nothing and reverses products.**

*Idea.* Under the hypothesis every element is its own inverse. Taking inverses reverses the order of a product, and here taking inverses changes nothing; so the order of a product does not matter.

For $x \in G$, multiplying $x^2 = e$ on the left by $x^{-1}$ gives $x = x^{-1}$. Let $a, b \in G$. Then

$$ab = (ab)^{-1} = b^{-1} a^{-1} = ba ,$$

using $x = x^{-1}$ for $x = ab$, then the reversal rule ([[grp.foundations.inverse-of-product]]), then $x = x^{-1}$ for $x = b$ and for $x = a$. $\blacksquare$

*Uses.* [[grp.foundations.inverse-of-product]].
*Packaging.* A chain of equalities.

**Comparing the two proofs.** Both use the hypothesis for exactly three elements: $a$, $b$ and $ab$. So each proves more than the theorem states: if $a$, $b$ and $ab$ all square to $e$, then $ab = ba$ (Exercise 10). The condition on $ab$ cannot be dropped ([[grp.foundations.false-involutions-commute]]). Proof A goes through the square law, so it belongs with the exponent laws, and the same expansion and cancellation start the proofs of the theorem on three exponents and of the cube law. Proof B goes through inversion. It shows that a group is abelian exactly when $x \mapsto x^{-1}$ respects products (Exercise 11), and here inversion is the identity map, which respects products. The two ideas are different: one cancels letters, the other compares two maps of $G$ to itself.

<!-- unit: kind=proof id=grp.foundations.three-consecutive-powers.proof-compare-consecutive-identities of=grp.foundations.three-consecutive-powers check=attacked -->
**Proof of the theorem on three consecutive exponents.**

*Idea.* Evaluate $(ab)^{n+1}$ in two ways, with the law at $n$ and with the law at $n + 1$; cancelling gives $b^n a = a b^n$. The laws at $n + 1$ and $n + 2$ give $b^{n+1} a = a b^{n+1}$ in the same way, and these two equations together give $ba = ab$.

By the laws of exponents and the law at $n$,

$$(ab)^{n+1} = (ab)^n (ab) = a^n b^n a b .$$

By the law at $n + 1$ and the laws of exponents, $(ab)^{n+1} = a^{n+1} b^{n+1} = a^n a b^n b$. So $a^n b^n a b = a^n a b^n b$. Cancelling $a^n$ on the left and $b$ on the right ([[grp.foundations.cancellation]]) gives

$$b^n a = a b^n . \qquad (1)$$

The same three steps with $n + 1$ in place of $n$, using the laws at $n + 1$ and $n + 2$, give

$$b^{n+1} a = a b^{n+1} . \qquad (2)$$

Now

$$b^n (ba) = b^{n+1} a = a b^{n+1} = (a b^n) b = (b^n a) b = b^n (ab) ,$$

by the laws of exponents, then $(2)$, then the laws of exponents, then $(1)$. Cancelling $b^n$ on the left gives $ba = ab$. The second sentence of the theorem follows by applying the first to every pair. $\blacksquare$

*Uses.* [[grp.foundations.laws-of-exponents]], [[grp.foundations.cancellation]].
*Packaging.* Direct.

The proof uses nothing about $a$ and $b$ except the three equations, so it works for any integer $n$, negative or not. With only two consecutive exponents it stops at $(1)$: every $b^n$ commutes with $a$, and no more ([[grp.foundations.false-two-consecutive-powers]]).

<!-- unit: kind=proof id=grp.foundations.cube-law.proof-squares-anticommute-then-fourth-powers of=grp.foundations.cube-law check=attacked -->
**Proof of the cube law.**

*Idea.* The shifted law turns the cube law into $(ab)^2 = b^2 a^2$, with the order reversed; applying this twice gives the law at exponent $4$. The laws at $3$ and $4$ make $b^3$ commute with $a$, as in the theorem on three consecutive exponents. Without elements of order $3$, cubing is an injective map that respects products, and it sends $ab$ and $ba$ to the same element.

*Statement 1.* Let $x, y \in G$. By the hypothesis $(xy)^3 = x^3 y^3$, and by [[grp.foundations.shifted-power-law]] with $n = 3$ this is equivalent to $(yx)^2 = x^2 y^2$. Given $a, b \in G$, take $x = b$ and $y = a$: $(ab)^2 = b^2 a^2$.

*Statement 2.* Apply statement 1 to the pair $a, b$ and then to the pair $b^2, a^2$:

$$(ab)^4 = \big((ab)^2\big)^2 = (b^2 a^2)^2 = (a^2)^2 (b^2)^2 = a^4 b^4 ,$$

where the first and last steps are the laws of exponents.

*Statement 3.* Evaluate $(ab)^4$ in two ways. By the laws of exponents and the hypothesis, $(ab)^4 = (ab)^3 (ab) = a^3 b^3 a b$. By statement 2 and the laws of exponents, $(ab)^4 = a^4 b^4 = a^3 a b^3 b$. So $a^3 b^3 ab = a^3 a b^3 b$, and cancelling $a^3$ on the left and $b$ on the right gives $b^3 a = a b^3$. Here $a$ and $b$ were arbitrary, so every cube $b^3$ commutes with every element $a$: it lies in $Z(G)$.

*Statement 4.* Let $f : G \to G$ be the map $f(x) = x^3$. By the hypothesis, $f(xy) = f(x) f(y)$ for all $x, y$, and $f(y^{-1}) = (y^{-1})^3 = (y^3)^{-1} = f(y)^{-1}$ by the laws of exponents.

*$f$ is injective.* Suppose $f(x) = f(y)$. Then $f(x y^{-1}) = f(x) f(y)^{-1} = e$, so $(xy^{-1})^3 = e$. The order of $xy^{-1}$ therefore divides $3$ ([[grp.foundations.order-of-element]]), so it is $1$ or $3$. No element has order $3$, so it is $1$: $xy^{-1} = e$ and $x = y$.

*$f$ does not separate $ab$ from $ba$.* Let $a, b \in G$. By the hypothesis $f(ab) = a^3 b^3$ and $f(ba) = b^3 a^3$, and by statement 3 $a^3$ commutes with $b^3$. So $f(ab) = f(ba)$, and since $f$ is injective, $ab = ba$. $\blacksquare$

*Uses.* [[grp.foundations.shifted-power-law]], [[grp.foundations.laws-of-exponents]], [[grp.foundations.cancellation]], [[grp.foundations.order-of-element]], [[grp.cosets.centre]] (the definition only).
*Packaging.* Direct; statement 4 by injectivity of a map.

Statement 4 is often argued with the element $a b a^{-1} b^{-1}$ instead: $f$ sends it to $a^3 b^3 a^{-3} b^{-3}$, which is $e$ because the cubes are central, so by injectivity $a b a^{-1} b^{-1} = e$. That is the same idea. Statement 3 is the first step of the proof of the theorem on three consecutive exponents, with $n = 3$; the cube law supplies the law at $4$ from the law at $3$ by statement 2, and has no law at $5$ to finish with. No proof of statement 3 by a different idea is known to the writer of this lesson.

## Examples and false neighbours

<!-- unit: kind=example id=grp.foundations.eg-multiples-in-z12 check=attacked,script -->
**Example (multiples in $\mathbb{Z}/12$).** In the residues modulo $12$ under addition ([[grp.foundations.eg-residues-under-addition]]) the power $a^n$ is written $na$, a *multiple* of $a$ ([[grp.foundations.integer-powers]]). The multiples $k \cdot 5$ for $k = 0, 1, \ldots, 11$ are

$$0,\ 5,\ 10,\ 3,\ 8,\ 1,\ 6,\ 11,\ 4,\ 9,\ 2,\ 7 ,$$

every residue once. Negative multiples use the inverse: $(-1)\cdot 5 = -5 = 7$, and $(-3) \cdot 5 = 3 \cdot 7 = 21 = 9$, which is the law $(-n)a = n(-a)$. Since $12 \cdot 5 = 0$, multiples can be reduced: $7 \cdot 5 = 35 = 11$, and also $7 \cdot 5 = (7 - 12) \cdot 5 = 5 \cdot 7 = 35 = 11$.

The law $(ab)^n = a^n b^n$ becomes $n(a + b) = na + nb$. It holds for every pair, for instance $3(x + y) = 3x + 3y$ for all residues $x, y$, because addition of residues is commutative: statement 2 of [[grp.foundations.commuting-powers]] with nothing to check.

<!-- unit: kind=example id=grp.foundations.eg-relation-forces-b-to-the-31 check=attacked,script -->
**Example (a relation forces $b^{31} = e$).** Let $a, b \in G$ with $a b a^{-1} = b^2$ and $a^5 = e$. Then $b^{31} = e$.

Conjugation by $a$ squares $b$; conjugating five times raises $b$ to the power $2^5 = 32$, and conjugating five times by $a$ is conjugating by $a^5 = e$. In detail, we show $a^j b a^{-j} = b^{2^j}$ for every $j \ge 0$ by induction on $j$. For $j = 0$ both sides are $b$. If it holds for $j$, then

$$a^{j+1} b a^{-(j+1)} = a \big(a^j b a^{-j}\big) a^{-1} = a\, b^{2^j} a^{-1} = (a b a^{-1})^{2^j} = (b^2)^{2^j} = b^{2^{j+1}} ,$$

using the laws of exponents, the induction hypothesis, statement 1 of [[grp.foundations.order-of-conjugate]], the relation, and the laws of exponents. With $j = 5$: $b = a^5 b a^{-5} = b^{32}$, and multiplying by $b^{-1}$ gives $b^{31} = e$. So the order of $b$ divides $31$ ([[grp.foundations.order-of-element]]), and as $31$ is prime, $b = e$ or $b$ has order $31$.

Both happen. $b = e$ and $a = e$ satisfy the relations. For the other, let $a$ and $b$ be the permutations $a(x) = 2x$ and $b(x) = x + 1$ of the residues modulo $31$. Since $2 \cdot 16 = 32 \equiv 1$, $a$ is a bijection with inverse $a^{-1}(x) = 16x$. Then $a b a^{-1}(x) = 2(16x + 1) = 32x + 2 = x + 2 = b^2(x)$, and $a^5(x) = 32x = x$. And $b^k(x) = x + k$, which is the identity exactly when $31$ divides $k$, so $b$ has order $31$.

<!-- unit: kind=example id=grp.foundations.eg-power-laws-in-s3 check=attacked,script -->
**Example (which exponent laws hold in $S_3$).** The law $(ab)^n = a^n b^n$ holds for all $a, b \in S_3$ exactly when $n \equiv 0$ or $n \equiv 1 \pmod 6$.

Every element of $S_3$ has order $1$, $2$ or $3$, and each divides $6$, so $x^6 = e$ for every $x$ ([[grp.foundations.order-of-element]]). Writing $n = 6q + r$ with $0 \le r \le 5$ gives $x^n = (x^6)^q x^r = x^r$, so the law at $n$ is the law at $r$. For $r = 0$ both sides are $e$; for $r = 1$ both sides are $ab$. For $r = 2, 3, 4, 5$ the pair $t = (1\,2)$, $u = (1\,3)$ fails. Here $t^2 = u^2 = e$ and $tu = (1\,3\,2)$ has order $3$, so:

| $r$ | $(tu)^r$ | $t^r u^r$ |
|---|---|---|
| $2$ | $(1\,2\,3)$ | $e$ |
| $3$ | $e$ | $tu = (1\,3\,2)$ |
| $4$ | $tu = (1\,3\,2)$ | $e$ |
| $5$ | $(1\,2\,3)$ | $tu = (1\,3\,2)$ |

In particular $t$ and $u$ satisfy the law at $n = 6$ and at $n = 7$, and they do not commute.

The next six units are the false neighbours of this lesson's theorems, each obtained by dropping or weakening one hypothesis, or, in one case, by reversing an implication. The plainest one, "$(ab)^n = a^n b^n$ in every group", is already a unit of the previous lesson, for $n = 2$: [[grp.foundations.false-square-of-product]]; for $n = -1$ it is [[grp.foundations.false-inverse-of-product-keeps-the-order]], and the table above gives a failing pair for every $n$ with $n \not\equiv 0, 1 \pmod 6$. Dropping "for every element" from the theorem on exponent two gives [[grp.foundations.false-involutions-commute]]; reversing statement 1 of the theorem on commuting powers for one fixed exponent gives [[grp.foundations.false-commuting-powers-give-commuting]]; going from three exponents to one or two gives [[grp.foundations.false-one-exponent-law-forces-abelian]] and [[grp.foundations.false-two-consecutive-powers]]; dropping the condition on elements of order $3$ from statement 4 of the cube law gives [[grp.foundations.false-cube-law-abelian]], and weakening its other hypothesis from all pairs to one pair gives [[grp.foundations.false-cube-law-for-one-pair]]. A seventh, last, is a false statement about commuting itself.

<!-- unit: kind=false-statement id=grp.foundations.false-involutions-commute check=attacked,script -->
**False: "Any two involutions commute."**

*Why it is tempting.* In a group where every element other than $e$ is an involution, any two elements commute ([[grp.foundations.exponent-two-abelian]]). It is tempting to read that as a fact about each pair of involutions.

*Witness.* In $S_3$, $t = (1\,2)$ and $u = (1\,3)$ are involutions, and $tu = (1\,3\,2)$ while $ut = (1\,2\,3)$.

*Where the argument fails.* Both proofs of [[grp.foundations.exponent-two-abelian]] use the hypothesis for the product $ab$ as well as for $a$ and $b$. Proof B needs $ab = (ab)^{-1}$. Here $tu$ has order $3$, so $(tu)^{-1} = (1\,2\,3) \ne tu$, and the chain $tu = (tu)^{-1} = u^{-1}t^{-1} = ut$ breaks at its first equality.

<!-- unit: kind=false-statement id=grp.foundations.false-commuting-powers-give-commuting check=attacked,script -->
**False: "If some power $a^m$ commutes with $b$, then $a$ commutes with $b$."**

*Why it is tempting.* It is the converse of statement 1 of [[grp.foundations.commuting-powers]] for one fixed exponent $m$, with $n = 1$. It holds when $m = 1$, and when $m = -1$: multiplying $a^{-1} b = b a^{-1}$ on the left and on the right by $a$ gives $ba = ab$.

*Witness.* The cheapest: $m = 0$, since $a^0 = e$ commutes with every $b$, together with any pair that does not commute, such as $a = (1\,2)$ and $b = (1\,3)$ in $S_3$. With $m = 2$, where the power is not $e$: the symmetries of a square ([[grp.zoo.d4]]), as permutations of its corners $1, 2, 3, 4$ taken in order round the square: $r = (1\,2\,3\,4)$ and $s = (2\,4)$. Then $r^2 = (1\,3)(2\,4)$ commutes with $s$: $r^2$ and $e$ are the only elements commuting with all eight symmetries. But $rs = (1\,2)(3\,4)$ and $sr = (1\,4)(2\,3)$, so $r$ does not commute with $s$. Exercise 15 gives a pair in which neither $a^2$ nor $b^2$ is $e$, $a^2$ commutes with $b^2$, and $a$ does not commute with $b$.

*Where the argument fails.* Proof B of the theorem shows that whatever commutes with $a$ passes the property on to everything built from it by products and inverses. Going back from $a^m$ to $a$ would need $a$ to be built from $a^m$, which happens when $a$ is a power of $a^m$. For instance, if $a$ has finite order $k$ and $m$ is coprime to $k$, Bézout's identity gives integers $u, v$ with $um + vk = 1$, and then $a = a^{um + vk} = (a^m)^u (a^k)^v = (a^m)^u$, by the laws of exponents and, in the last step, $a^k = e$ ([[grp.foundations.order-of-element]]); the next lesson treats the powers of a power in full ([[grp.foundations.powers-of-a-power]]). In the witnesses this fails: the only power of $a^0 = e$ is $e$, and $r$ is not a power of $r^2$, whose powers are $e$ and $r^2$.

<!-- unit: kind=false-statement id=grp.foundations.false-one-exponent-law-forces-abelian check=attacked,script -->
**False: "If for some integer $n$ other than $0$ and $1$ the law $(ab)^n = a^n b^n$ holds for all $a, b \in G$, then $G$ is abelian."**

*Why it is tempting.* It is true for $n = 2$ ([[grp.foundations.square-law-abelian]]) and for $n = -1$ (Exercise 11), and the laws at $0$ and $1$ hold in every group, so those two had to be excluded.

*Witness.* $S_3$ with $n = 6$: every sixth power in $S_3$ is $e$, so both sides are $e$ ([[grp.foundations.eg-power-laws-in-s3]]). Another is the group of symmetries of a square, [[grp.zoo.d4]], with $n = 4$: its elements have orders $1$, $2$ and $4$, so every fourth power is $e$.

*Where the argument fails.* By [[grp.foundations.shifted-power-law]] the law at $n$ for the pair $a, b$ is the equation $(ba)^{n-1} = a^{n-1}b^{n-1}$. For $n = 2$ that is $ba = ab$. For larger $n$ cancelling the outer letters leaves a longer equation, which can hold for reasons that have nothing to do with commuting: in $S_3$ with $n = 6$ it reads $(ba)^5 = a^5 b^5$, that is $(ba)^{-1} = a^{-1}b^{-1}$, which is the reversal rule.

<!-- unit: kind=false-statement id=grp.foundations.false-two-consecutive-powers check=attacked,script -->
**False: "If the laws $(ab)^n = a^n b^n$ and $(ab)^{n+1} = a^{n+1} b^{n+1}$ hold for all $a, b \in G$, for some integer $n$, then $G$ is abelian."**

*Why it is tempting.* Three consecutive exponents suffice ([[grp.foundations.three-consecutive-powers]]), and for the pair of exponents $1, 2$ two suffice, because the law at $2$ alone does.

*Witness.* The cheapest: $n = 0$ in $S_3$, or in any non-abelian group, since $(ab)^0 = e = a^0 b^0$ and $(ab)^1 = ab = a^1 b^1$. With exponents that are not trivial: $n = 6$ in $S_3$, by [[grp.foundations.eg-power-laws-in-s3]]; and $n = 3$ in the Heisenberg group over $\mathbb{F}_3$ (the next false statement), where every cube is the identity, so $(ab)^3 = e = a^3b^3$ and $(ab)^4 = ab = a^4 b^4$.

*Where the argument fails.* The proof of the theorem uses the laws at $n$ and $n + 1$ to get $b^n a = a b^n$, and the laws at $n + 1$ and $n + 2$ to get $b^{n+1} a = a b^{n+1}$; it needs both. With two exponents only the first is available, and it says only that every $n$-th power is central. In $S_3$ with $n = 6$ every sixth power is $e$, which is central and says nothing.

<!-- unit: kind=false-statement id=grp.foundations.false-cube-law-abelian check=attacked,script -->
**False: "If $(ab)^3 = a^3 b^3$ for all $a, b \in G$, then $G$ is abelian."**

*Why it is tempting.* The analogous statement for squares is true ([[grp.foundations.square-law-abelian]]), and the cube law does force commutativity when there is no element of order $3$ ([[grp.foundations.cube-law]]).

*Witness.* The Heisenberg group over $\mathbb{F}_3$ ([[grp.zoo.heisenberg-p]] with $p = 3$; see also [[grp.linear.heisenberg-group]]): the $3 \times 3$ matrices

$$\begin{pmatrix} 1 & x & z \\ 0 & 1 & y \\ 0 & 0 & 1 \end{pmatrix}, \qquad x, y, z \in \mathbb{F}_3 ,$$

with entries in the field of three elements, under matrix multiplication. There are $27$ of them. Write such a matrix as $M = I + N$ with $N$ zero on and below the diagonal. Then $N^3 = 0$, and $I$ commutes with $N$, so the binomial theorem applies:

$$M^3 = I + 3N + 3N^2 + N^3 = I ,$$

since $3 = 0$ in $\mathbb{F}_3$. A product of two such matrices is again one, by multiplying out, and the inverse of $M$ is $M^2$, which is again one; so the $27$ matrices form a group. In it every cube is $I$, so the cube law holds with both sides equal to $I$. It is not abelian: with $X$ having $x = 1$, $y = z = 0$ and $Y$ having $y = 1$, $x = z = 0$, the product $XY$ has $x = y = z = 1$, while $YX$ has $x = y = 1$ and $z = 0$.

*Where the argument fails.* Statement 4 of [[grp.foundations.cube-law]] needs cubing to be injective, which needs that no element has order $3$. Here every element other than $I$ has order $3$, and cubing sends everything to $I$. Statements 1 to 3 still hold: every cube is $I$, which is central. The same group shows that a group in which every cube is the identity need not be abelian, [[grp.foundations.false-exponent-three-abelian]], and Exercise 17 shows that no group of order less than $27$ is a witness.

<!-- unit: kind=false-statement id=grp.foundations.false-cube-law-for-one-pair check=attacked,script -->
**False: "If $G$ has no element of order $3$, and $(ab)^3 = a^3 b^3$ for a particular pair $a, b \in G$, then $ab = ba$."**

This is statement 4 of [[grp.foundations.cube-law]] with its hypothesis on all pairs weakened to one pair, and its hypothesis on elements of order $3$ kept.

*Why it is tempting.* For squares the law is a statement about one pair: $(ab)^2 = a^2b^2$ exactly when $ab = ba$ ([[grp.foundations.square-law-abelian]]). And for cubes, in a group with no element of order $3$, the law for all pairs does make every pair commute.

*Witness.* The maps $x \mapsto ux + t$ of the residues modulo $5$, with $u \in \lbrace 1, 2, 3, 4 \rbrace$ and $t$ any residue ([[grp.zoo.f20]]). Each is a bijection, since $x \mapsto u'(x - t)$, with $uu' \equiv 1$, undoes it; the composite of two such maps is again one, $u(vx + s) + t = (uv)x + (us + t)$, and so is the inverse just written. So the $20$ maps form a group under composition. Its order is $20$, which $3$ does not divide, so by Lagrange's theorem ([[grp.cosets.lagrange]]) no element has order $3$. Let $a(x) = x + 1$ and $b(x) = 3x$. Then $ab(x) = 3x + 1$ and $ba(x) = 3(x + 1) = 3x + 3$, so $ab \ne ba$. Applying $ab$ three times: $x \mapsto 3x + 1 \mapsto 9x + 4 \equiv 4x + 4 \mapsto 12x + 13 \equiv 2x + 3$. And $b^3(x) = 27x \equiv 2x$, $a^3(y) = y + 3$, so $a^3 b^3(x) = 2x + 3$. So $(ab)^3 = a^3 b^3$.

Dropping the condition on elements of order $3$ also gives a false statement, already refuted by the matrices $X$ and $Y$ of [[grp.foundations.false-cube-law-abelian]], where every cube is $I$. A smaller witness once that condition is dropped is in the even permutations of four points ([[grp.zoo.a4]]): $a = (2\,3\,4)$ and $b = (1\,2\,4)$. Following points through $b$ and then $a$: $1 \mapsto 2 \mapsto 3$, $3 \mapsto 3 \mapsto 4$, $4 \mapsto 1 \mapsto 1$, $2 \mapsto 4 \mapsto 2$, so $ab = (1\,3\,4)$; in the same way $ba = (1\,2\,3)$. So $ab \ne ba$. But $a$, $b$ and $ab$ are $3$-cycles, so $(ab)^3 = e = a^3 b^3$. Exercise 18 shows that $S_3$ has no such pair; a search by machine finds none in $D_4$, $Q_8$ or the group of symmetries of a regular pentagon either.

*Where the argument fails.* By [[grp.foundations.shifted-power-law]] the law at $3$ for one pair is $(ba)^2 = a^2 b^2$, which is not a commutation and does hold here. The proof of statement 4 of [[grp.foundations.cube-law]] uses two things. First, that cubing is injective; that holds in the witness, since a group whose order is prime to $3$ has unique cube roots (Exercise 13). Second, that cubing sends $ab$ and $ba$ to the same element: $(ab)^3 = a^3 b^3 = b^3 a^3 = (ba)^3$. The first equality is the hypothesis for the pair; the second needs $a^3$ to commute with $b^3$, which statement 3 got from the law for all pairs; the third needs the law for the pair $b, a$. In the witness the last two both fail: $b^3 a^3(x) = 2(x + 3) \equiv 2x + 1$, which is not $a^3 b^3(x) = 2x + 3$, and $(ba)^3(x) = 2x + 4$, applying $ba$ three times ($x \mapsto 3x + 3 \mapsto 9x + 12 \equiv 4x + 2 \mapsto 12x + 9 \equiv 2x + 4$).

<!-- unit: kind=false-statement id=grp.foundations.false-commuting-is-transitive check=attacked,script -->
**False: "If $a$ commutes with $b$ and $b$ commutes with $c$, then $a$ commutes with $c$."**

*Why it is tempting.* "Commutes with" is written as an equation, $ab = ba$, and equality is transitive. The relation is also reflexive and symmetric, like an equivalence relation.

*Witness.* The cheapest: $b = e$, which commutes with everything, and $a = (1\,2)$, $c = (1\,3)$ in $S_3$, which do not commute. With $b$ not central: in $S_4$ ([[grp.zoo.s4]]) let $a = (1\,2)$, $b = (1\,2)(3\,4)$, $c = (1\,3)(2\,4)$. Then $a$ commutes with $b$, since $(1\,2)$ commutes with itself and with the disjoint $(3\,4)$. And $b$ commutes with $c$: both products are $(1\,4)(2\,3)$. But $ac = (1\,3\,2\,4)$ and $ca = (1\,4\,2\,3)$. The only element of $S_4$ that commutes with every element is $e$, so $b$ is not central.

*Where the argument fails.* From $ab = ba$ and $bc = cb$ no equation joins $a$ to $c$ directly: each equation moves only $b$. What is true is that the elements commuting with a fixed $b$ are closed under products and inverses (Exercise 5); they form a subgroup, not a class of an equivalence relation.

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.exponents.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Compute:

(a) in $S_5$, with $c = (1\,2\,3\,4\,5)$: $c^{-1}$, $c^{-2}$ and $c^{23}$, in cycle notation;
(b) in the units modulo $7$ under multiplication: $3^{-1}$, $3^{-2}$, $3^{-4}$ and $3^{100}$, each as a residue between $1$ and $6$;
(c) in $\mathbb{Z}/12$ under addition: the multiple $(-7) \cdot 5$;
(d) for the rotation $R$ of the plane by $60^\circ$ about the origin: $R^{-2}$ and $R^{20}$, each as a rotation by an angle in $[0^\circ, 360^\circ)$, and the least $k \ge 1$ with $R^{-7} = R^k$.

<details>
<summary>Solution</summary>

**Answer.** (a) $c^{-1} = (1\,5\,4\,3\,2)$, $c^{-2} = c^{23} = (1\,4\,2\,5\,3)$. (b) $5$, $4$, $2$, $4$. (c) $1$. (d) $240^\circ$, $120^\circ$, $k = 5$.

(a) $c$ sends each point to the next one round the cycle, so $c^k$ moves each point $k$ places on, and $c^5 = e$. The inverse moves each point one place back: $c^{-1} = (1\,5\,4\,3\,2)$. By the laws of exponents $c^{-2} = c^{-2} (c^5) = c^3$ and $c^{23} = (c^5)^4 c^3 = c^3$. $c^3$ sends $1 \mapsto 4 \mapsto 2 \mapsto 5 \mapsto 3 \mapsto 1$, so $c^3 = (1\,4\,2\,5\,3)$.

(b) $3 \cdot 5 = 15 \equiv 1$, so $3^{-1} = 5$. Then $3^{-2} = (3^{-1})^2 = 25 \equiv 4$ and $3^{-4} = (3^{-2})^2 = 16 \equiv 2$. For the last, $3^2 \equiv 2$, $3^3 \equiv 6$, $3^6 = (3^3)^2 \equiv 36 \equiv 1$; as $100 = 6 \cdot 16 + 4$, $3^{100} = (3^6)^{16} 3^4 \equiv 3^4 = 81 \equiv 4$. As a check, $3^4 \cdot 3^{-4} \equiv 4 \cdot 2 = 8 \equiv 1$.

(c) $(-7)\cdot 5 = 7 \cdot (-5) = 7 \cdot 7 = 49 \equiv 1$.

(d) The composite of the rotations about the origin by $\alpha$ and by $\beta$ is the rotation by $\alpha + \beta$, so $R^k$ is the rotation by $60k^\circ$ for every integer $k$, and $R^6 = I$. So $R^{-2}$ is the rotation by $-120^\circ$, which is the rotation by $240^\circ$, that is $R^4$; and $R^{20} = (R^6)^3 R^2 = R^2$, the rotation by $120^\circ$. Finally $R^{-7} = R^{-7} (R^6)^2 = R^5$, and no smaller $k \ge 1$ works, because $R^1, \ldots, R^4$ are rotations by $60^\circ, \ldots, 240^\circ$ and differ from $R^5$.

**Techniques.** None from the registry. The solution reduces each exponent modulo a power that is the identity, by the laws of exponents.

**Where else.** [[grp.foundations.eg-orders-of-residues-mod-12]]; [[grp.foundations.eg-quarter-turn-and-shear]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** An abelian group is written additively, with operation $+$, identity $0$ and inverse $-a$. Rewrite each statement below in that notation and simplify it as far as the group being abelian allows.

(a) $a^m a^n = a^{m+n}$. (b) $(a^m)^n = a^{mn}$. (c) $(ab)^{-1} = b^{-1}a^{-1}$. (d) $b a b^{-1} = a^2$.
(e) For which residues $a$ in $\mathbb{Z}/12$ does there exist $b$ with the relation (d), written additively?

<details>
<summary>Solution</summary>

**Answer.** (a) $ma + na = (m+n)a$. (b) $n(ma) = (nm)a$. (c) $-(a + b) = (-b) + (-a) = -a - b$. (d) $b + a - b = 2a$, which simplifies to $a = 0$. (e) Only $a = 0$.

(a) and (b) translate the power $a^k$ as the multiple $ka$ ([[grp.foundations.integer-powers]]); $(a^m)^n$ is the $n$-th multiple of $ma$. (c) The inverse of $a + b$ is $-(a+b)$, and the reversal rule reads $(-b) + (-a)$; in an abelian group the order does not matter, so this is $-a - b$. (d) Conjugation $b a b^{-1}$ reads $b + a + (-b)$, which in an abelian group is $a$. So the relation reads $a = 2a$, and adding $-a$ to both sides gives $0 = a$. (e) By (d), the relation forces $a = 0$, and for $a = 0$ any $b$ will do. In $\mathbb{Z}/12$ one can also see it directly: $2a \equiv a$ means $a \equiv 0$.

A relation such as $b a b^{-1} = a^2$ carries information only in a group that is not abelian, as in [[grp.foundations.eg-relation-forces-b-to-the-31]]. That is one reason additive notation is kept for abelian groups ([[grp.foundations.additive-and-multiplicative-notation]]).

**Techniques.** None from the registry. The solution is a translation between notations followed by cancellation.

**Where else.** [[grp.foundations.additive-and-multiplicative-notation]]; [[grp.foundations.eg-multiples-in-z12]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Here is part of a proof by cases of $a^m a^n = a^{m+n}$, for $m \ge 0$ and $n = -k$ with $k \ge 1$. Powers with non-negative exponents are those of a monoid, so $x^{i+j} = x^i x^j$ for $i, j \ge 0$, and $a^{-k}$ is $(a^{-1})^k$ by definition. One case is missing. Supply it.

*Case 1: $m \ge k$.* Split $a^m = a^{m-k} a^k$. Then $a^m a^{-k} = a^{m-k} \, a^k (a^{-1})^k$. The product $a^k (a^{-1})^k$ is $e$, by induction on $k$: it is $e$ for $k = 0$, and $a^{k}(a^{-1})^{k} = a^{k-1}(a a^{-1})(a^{-1})^{k-1} = a^{k-1}(a^{-1})^{k-1}$. So $a^m a^{-k} = a^{m-k}$.

*Case 2: $k > m$.* $\quad\ldots\ldots$

In both cases $a^m a^{-k} = a^{m-k}$, which is $a^{m+n}$.

<details>
<summary>Solution</summary>

**Answer.** Split the other factor:

$$a^m a^{-k} = a^m (a^{-1})^m (a^{-1})^{k-m} = \big(a^m (a^{-1})^m\big)(a^{-1})^{k-m} = (a^{-1})^{k-m} = a^{-(k-m)} = a^{m-k} .$$

The first step writes $(a^{-1})^k = (a^{-1})^m (a^{-1})^{k-m}$, a law for non-negative exponents in a monoid, since $m \ge 0$ and $k - m \ge 1$. The second is associativity. The third is the pairing shown in Case 1, with $m$ in place of $k$: $a^m (a^{-1})^m = e$. The fourth is the definition of a negative power, which applies because $k - m \ge 1$. The last rewrites the exponent.

**Techniques.** None from the registry. The missing case reuses the pairing of Case 1 on the other factor.

**Where else.** [[grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one]], which avoids the cases altogether; [[grp.foundations.powers-in-a-monoid]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false, for elements $a, b$ of a group? Give a proof or a witness for each.

(a) If $a^2 = b^2$, then $a = b$.
(b) If $a^2 b^2 = b^2 a^2$, then $ab = ba$.
(c) If $a^m = b^m$ and $a^n = b^n$ for integers $m, n$ with $\gcd(m, n) = 1$, then $a = b$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) False. (c) True.

(a) In the cyclic group of order $2$ ([[grp.zoo.cn]]) with elements $e$ and $g$, $e^2 = e = g^2$ but $e \ne g$.

(b) In $S_3$ take $a = (1\,2)$ and $b = (1\,3)$. Then $a^2 = b^2 = e$, so $a^2b^2 = e = b^2a^2$, but $ab = (1\,3\,2) \ne (1\,2\,3) = ba$.

(c) By Bézout's identity there are integers $u, v$ with $um + vn = 1$. By the laws of exponents

$$a = a^{um + vn} = (a^m)^u (a^n)^v = (b^m)^u (b^n)^v = b^{um + vn} = b .$$

No commutativity is needed: each side involves the powers of a single element, and any two powers of one element commute.

**Techniques.** [[tech.search-the-small-groups-first]] for (a) and (b); [[tech.bezout-on-exponents]] for (c), which writes $1$ as a combination of the exponents and raises each element to both sides.

**Where else.** [[grp.foundations.order-of-power.proof-divisor-case-then-bezout]]; [[grp.foundations.units-mod-n-form-a-group.proof-bezout]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.05 form=prove marking=judged level=1 check=attacked -->
**Exercise 5.** Fix $a \in G$ and let $C = \lbrace x \in G : ax = xa \rbrace$. Show that $e \in C$ and that $C$ is closed under products and inverses. Deduce that if $b \in C$ then $b^n \in C$ for every integer $n$, and more generally that every product of elements of $C$ and of their inverses lies in $C$.

<details>
<summary>Solution</summary>

*Identity.* $ae = a = ea$, so $e \in C$.

*Products.* If $x, y \in C$, then $a(xy) = (ax)y = (xa)y = x(ay) = x(ya) = (xy)a$, by associativity and the two hypotheses $ax = xa$ and $ay = ya$. So $xy \in C$.

*Inverses.* If $x \in C$, multiply both sides of $ax = xa$ on the left and on the right by $x^{-1}$: $x^{-1}(ax)x^{-1} = x^{-1}(xa)x^{-1}$, which reads $x^{-1} a = a x^{-1}$. So $x^{-1} \in C$.

*Powers.* Let $b \in C$. For $n \ge 0$, induction on $n$: $b^0 = e \in C$, and if $b^n \in C$ then $b^{n+1} = b^n b \in C$ by closure under products. For $n < 0$, $b^n = (b^{-n})^{-1}$ by the laws of exponents, which lies in $C$ by closure under inverses.

*Products of several elements.* Induction on the number of factors: a product of one factor is an element of $C$ or the inverse of one, which lies in $C$; a product of $k + 1$ factors is a product of $k$ factors times one more, and closure under products applies.

This is statement 1 of [[grp.foundations.commuting-powers]] with $m = 1$, reached by another route, and $C$ is the centraliser of $a$ ([[grp.cosets.centraliser]]), a subgroup.

**Techniques.** [[tech.check-on-generators]]: the elements commuting with $a$ are shown to be closed under products and inverses, and so they contain everything built from $b$.

**Where else.** [[grp.foundations.commuting-powers.proof-conjugation-fixes-powers]]; [[grp.cosets.centraliser]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.06 form=compute marking=rule level=2 check=attacked -->
**Exercise 6.** In the group of invertible $2 \times 2$ real matrices let

$$B = \begin{pmatrix} 0 & 1 \\ -2 & 3 \end{pmatrix}, \qquad P = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}, \qquad D = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}.$$

Check that $B = P D P^{-1}$. Find $B^n$ for every integer $n$, and write out $B^{10}$ and $B^{-1}$.

<details>
<summary>Solution</summary>

**Answer.**

$$B^n = \begin{pmatrix} 2 - 2^n & 2^n - 1 \\ 2 - 2^{n+1} & 2^{n+1} - 1 \end{pmatrix}, \qquad B^{10} = \begin{pmatrix} -1022 & 1023 \\ -2046 & 2047 \end{pmatrix}, \qquad B^{-1} = \begin{pmatrix} 3/2 & -1/2 \\ 1 & 0 \end{pmatrix}.$$

$P$ has determinant $1 \cdot 2 - 1 \cdot 1 = 1$, so $P^{-1} = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$. Then $PD = \begin{pmatrix} 1 & 2 \\ 1 & 4 \end{pmatrix}$ and $(PD)P^{-1} = \begin{pmatrix} 2 - 2 & -1 + 2 \\ 2 - 4 & -1 + 4 \end{pmatrix} = B$.

By statement 1 of [[grp.foundations.order-of-conjugate]] with $x = P$ and $g = D$, $B^n = (P D P^{-1})^n = P D^n P^{-1}$ for every integer $n$. Diagonal matrices multiply entry by entry, and $D^{-1}$ has diagonal entries $1$ and $1/2$, so $D^n$ has diagonal entries $1$ and $2^n$ for every integer $n$. Hence

$$B^n = \begin{pmatrix} 1 & 2^n \\ 1 & 2^{n+1} \end{pmatrix} \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix} = \begin{pmatrix} 2 - 2^n & 2^n - 1 \\ 2 - 2^{n+1} & 2^{n+1} - 1 \end{pmatrix}.$$

For $n = 1$ this gives $B$, as it must. $n = 10$ gives the matrix above, with $2^{10} = 1024$ and $2^{11} = 2048$; $n = -1$ gives entries $2 - \tfrac12$, $\tfrac12 - 1$, $2 - 1$, $1 - 1$. As a check, $B B^{-1}$ has first row $(0 \cdot \tfrac32 + 1 \cdot 1,\ 0 \cdot (-\tfrac12) + 1 \cdot 0) = (1, 0)$ and second row $(-2 \cdot \tfrac32 + 3 \cdot 1,\ -2 \cdot (-\tfrac12) + 3 \cdot 0) = (0, 1)$.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]]: conjugation by $P$ carries the powers of $D$, which are easy, to the powers of $B$.

**Where else.** [[grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism]]; [[grp.foundations.eg-relation-forces-b-to-the-31]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** Let $a, b \in G$ with $a b a^{-1} = b^3$ and $a^4 = e$.

(a) Show that $b^{80} = e$.
(b) Show that $80$ cannot be replaced by a smaller positive exponent in (a): find a group and elements $a, b$ satisfying both relations in which $b$ has order $80$.

<details>
<summary>Solution</summary>

(a) We show $a^j b a^{-j} = b^{3^j}$ for every $j \ge 0$, by induction on $j$. For $j = 0$ both sides are $b$. If it holds for $j$, then by the laws of exponents, the induction hypothesis and statement 1 of [[grp.foundations.order-of-conjugate]],

$$a^{j+1} b a^{-(j+1)} = a\big(a^j b a^{-j}\big)a^{-1} = a\, b^{3^j} a^{-1} = (a b a^{-1})^{3^j} = (b^3)^{3^j} = b^{3^{j+1}} .$$

With $j = 4$: $b = a^4 b a^{-4} = b^{81}$, since $a^4 = a^{-4} = e$. Multiplying by $b^{-1}$ gives $b^{80} = e$.

(b) Let $a$ and $b$ be the permutations $a(x) = 3x$ and $b(x) = x + 1$ of the residues modulo $80$. Since $3 \cdot 27 = 81 \equiv 1$, $a$ is a bijection with inverse $x \mapsto 27x$. Then

$$a b a^{-1}(x) = 3(27x + 1) = 81x + 3 \equiv x + 3 = b^3(x),$$

and $a^4(x) = 81x \equiv x$, so both relations hold. Finally $b^k(x) = x + k$, which is the identity exactly when $80$ divides $k$, so $b$ has order $80$ ([[grp.foundations.order-of-element]]). In this group $b^m \ne e$ for $1 \le m < 80$, so no smaller positive exponent can replace $80$ in (a).

**Techniques.** [[tech.transport-structure-along-an-isomorphism]] in (a): conjugation by $a$ carries the relation on $b$ to its powers. [[tech.realise-inside-a-concrete-group]] in (b): the two relations are realised by maps of the residues modulo $80$.

**Where else.** [[grp.foundations.eg-relation-forces-b-to-the-31]]; [[grp.foundations.eg-relation-forces-a-fifth-power]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.08 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 8.** The following argument claims that $(ab)^n = a^n b^n$ for all elements $a, b$ of every group and all $n \ge 0$. Exactly one line is wrong. Which one, and why?

1. For $n = 0$ both sides are $e$.
2. Suppose that $(ab)^n = a^n b^n$ for some $n \ge 0$.
3. Then $(ab)^{n+1} = (ab)^n (ab)$, by the laws of exponents.
4. This is $a^n b^n a b$, by the induction hypothesis.
5. This is $a^n a b^n b$, moving the factor $a$ to the left past $b^n$.
6. This is $a^{n+1} b^{n+1}$, by the laws of exponents.
7. So the claim holds for $n + 1$, and by induction for every $n \ge 0$.

<details>
<summary>Solution</summary>

**Answer.** Line 5.

Moving $a$ to the left past $b^n$ uses $b^n a = a b^n$. That holds when $ab = ba$ ([[grp.foundations.commuting-powers]]), but not in general. For $n = 1$ line 5 asserts $ba = ab$. In $S_3$ with $a = (1\,2)$ and $b = (1\,3)$, the case $n = 1$ of the claim holds, line 5 at $n = 1$ fails because $ba = (1\,2\,3) \ne (1\,3\,2) = ab$, and the claim itself fails at $n = 2$ ([[grp.foundations.false-square-of-product]]). Every other line is valid in every group: lines 3 and 6 are laws of exponents, line 4 substitutes the hypothesis, and lines 1, 2 and 7 are the frame of an induction.

**Techniques.** None from the registry. The solution checks each line for its warrant.

**Where else.** Step 5 of [[grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one]], which makes the same move with the hypothesis $ab = ba$ in hand; [[grp.foundations.false-square-of-product]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Let $a, b \in G$ and an integer $n$ be such that $(ab)^k = a^k b^k$ for $k = n, n+1, n+2$. The lines below, in the right order, prove that $ab = ba$, by an argument valid for every integer $n$. Put them in order. Two lines do not belong: each is wrong for some values of $n$.

A. Cancelling $b^n$ on the left gives $ba = ab$.
B. On the other hand, by the law at $n + 1$, the same power equals $a^{n+1} b^{n+1} = a^n a b^n b$.
C. The same three steps with $n + 1$ in place of $n$, using the laws at $n + 1$ and $n + 2$, give $b^{n+1} a = a b^{n+1}$.
D. Since $b^n$ commutes with $a$, so does $b$.
E. By the law at $n$, $(ab)^{n+1} = (ab)^n (ab) = a^n b^n ab$.
F. Then $b^n (ba) = b^{n+1} a = a b^{n+1} = (a b^n) b = (b^n a) b = b^n (ab)$.
G. Comparing the two expressions for $(ab)^{n+1}$ and cancelling $a^n$ on the left and $b$ on the right gives $b^n a = a b^n$.
H. Cancelling $a^n$ on the left and $b^n$ on the right of $a^n b^n ab = a^n a b^n b$ gives $ab = ba$.

<details>
<summary>Solution</summary>

**Answer.** E, B, G, C, F, A. Lines D and H do not belong.

E computes $(ab)^{n+1}$ with the law at $n$, and B, which speaks of "the same power", computes it again with the law at $n + 1$. G compares the two expressions and cancels, giving $b^n a = a b^n$. C repeats E, B and G one exponent higher. F uses C in its second equality and G in its fourth. A cancels $b^n$ in F.

D holds when $n = 1$ or $n = -1$, but not in general: [[grp.foundations.false-commuting-powers-give-commuting]]. H, as written, is valid only when $n = 1$, where it cancels $a$ on the left and $b$ on the right of $abab = aabb$; for $n = 1$ the lines E, B, H already make a proof. For other $n$, multiplying both sides on the left by $a^{-n}$ and on the right by $b^{-n}$ is allowed, but it gives $b^n a b^{1-n} = ab$, not $ab = ba$: on the left $a^{-n} \cdot a^n b^n ab \cdot b^{-n} = b^n a b^{1-n}$, and on the right $a^{-n} \cdot a^n a b^n b \cdot b^{-n} = ab$. For $n = 0$ this is $ab = ab$, which says nothing; for $n = -1$ it is $b^{-1} a b^2 = ab$, which gives $ab = ba$ only after a further step that H does not take, multiplying on the left by $b$ and cancelling $b$ on the right.

**Techniques.** [[tech.evaluate-a-product-two-ways]]: lines E and B compute $(ab)^{n+1}$ twice, with a different hypothesis each time.

**Where else.** [[grp.foundations.three-consecutive-powers.proof-compare-consecutive-identities]]; [[grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** True or false? Give a proof or a witness for each.

(a) If $a$, $b$ and $ab$ all satisfy $x^2 = e$, then $ab = ba$.
(b) If every element of $G$ is a product of elements $x$ with $x^2 = e$, then $G$ is abelian.
(c) If $a^2 = b^2 = e$ and $ab = ba$, then $(ab)^2 = e$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) Each of $a$, $b$, $ab$ is its own inverse, since $x^2 = e$ gives $x = x^{-1}$ on multiplying by $x^{-1}$. So $ab = (ab)^{-1} = b^{-1}a^{-1} = ba$ by the reversal rule ([[grp.foundations.inverse-of-product]]). This is Proof B of [[grp.foundations.exponent-two-abelian]], which uses its hypothesis for these three elements only.

(b) In $S_3$ every element is a product of transpositions, each of which squares to $e$: $e = (1\,2)(1\,2)$, each transposition is itself, $(1\,2\,3) = (1\,3)(1\,2)$ and $(1\,3\,2) = (1\,2)(1\,3)$. But $S_3$ is not abelian.

(c) By statement 2 of [[grp.foundations.commuting-powers]], $(ab)^2 = a^2 b^2 = e$.

So among $a$, $b$ and $ab$, with $a^2 = b^2 = e$, the conditions "$ab = ba$" and "$(ab)^2 = e$" are equivalent, by (a) and (c).

**Techniques.** [[tech.ask-what-the-proof-used]] in (a): reading Proof B for where its hypothesis is used shows that three elements suffice. [[tech.search-the-small-groups-first]] in (b).

**Where else.** [[grp.foundations.exponent-two-abelian.proof-inversion-is-the-identity-map]]; [[grp.foundations.false-involutions-commute]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Show that the following are equivalent for a group $G$:

(i) $G$ is abelian;
(ii) $(ab)^{-1} = a^{-1}b^{-1}$ for all $a, b \in G$;
(iii) $(ab)^2 = a^2b^2$ for all $a, b \in G$.

Show also that for a single pair $a, b$, each of the equations in (ii) and (iii) already holds exactly when $ab = ba$.

<details>
<summary>Solution</summary>

It is enough to prove the statement about a single pair; the equivalence of (i), (ii) and (iii) follows by applying it to every pair.

*The equation in (ii).* By the reversal rule ([[grp.foundations.inverse-of-product]]), $(ab)^{-1} = b^{-1}a^{-1}$, so the equation in (ii) holds exactly when $b^{-1}a^{-1} = a^{-1}b^{-1}$. Two elements are equal exactly when their inverses are equal, because $(x^{-1})^{-1} = x$. The inverse of $b^{-1}a^{-1}$ is $ab$ and the inverse of $a^{-1}b^{-1}$ is $ba$, by the reversal rule again. So the equation holds exactly when $ab = ba$.

*The equation in (iii).* This is [[grp.foundations.square-law-abelian]]: $abab = aabb$ holds exactly when $ba = ab$, by cancelling $a$ on the left and $b$ on the right.

Another way to say (ii): the map $x \mapsto x^{-1}$ always reverses products, and it respects them exactly when the group is abelian. In the same way (iii) says that the map $x \mapsto x^2$ respects products.

**Techniques.** None from the registry. Each equivalence applies one rule, the reversal rule or cancellation, in both directions.

**Where else.** [[grp.foundations.false-inverse-of-product-keeps-the-order]]; [[grp.foundations.exponent-two-abelian.proof-inversion-is-the-identity-map]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group of odd order. Show that the map $x \mapsto x^2$ is a bijection from $G$ to itself, so that every element of $G$ is the square of exactly one element. Give a formula for that element.

<details>
<summary>Solution</summary>

Let $x \in G$ and let $k$ be the order of $x$. The order of an element of a finite group divides the order of the group ([[grp.cosets.lagrange]], applied to the subgroup of powers of $x$, which has exactly $k$ elements by [[grp.foundations.distinct-powers]]; this is also [[grp.foundations.order-divides-group-order]]). The order of $G$ is odd, so $k$ is odd: $k = 2j + 1$ for some $j \ge 0$. Then, by the laws of exponents,

$$(x^{j+1})^2 = x^{2j+2} = x^{k} x = x .$$

So every $x$ is a square, namely of $x^{(k+1)/2}$, and the map $x \mapsto x^2$ is surjective. A surjective map from a finite set to itself is injective: if two elements had the same image, the $|G|$ elements would have at most $|G| - 1$ images, and the map could not be onto. So the map is a bijection, and the square root of $x$ is unique: it is $x^{(k+1)/2}$, where $k$ is the order of $x$.

For a group of even order the statement fails: such a group has an involution $t$ ([[grp.foundations.even-order-has-involution]]), and $t^2 = e = e^2$ with $t \ne e$.

**Techniques.** [[tech.compare-sizes-to-force-equality]]: only surjectivity is proved, and the finite count gives injectivity.

**Where else.** [[grp.foundations.translations-are-bijections.proof-injective-and-count]]; [[grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let $G$ be a finite group of order $N$ and let $n$ be an integer.

(a) Show that if $\gcd(n, N) = 1$, then $x \mapsto x^n$ is a bijection from $G$ to itself, and write down its inverse map as a power map $y \mapsto y^u$.
(b) Show that if $\gcd(n, N) > 1$, the map $x \mapsto x^n$ is not injective.

<details>
<summary>Solution</summary>

(a) Suppose $\gcd(n, N) = 1$. By Bézout's identity there are integers $u, v$ with $un + vN = 1$. For every $y \in G$ the order of $y$ divides $N$ ([[grp.cosets.lagrange]]), so $y^N = e$ ([[grp.foundations.order-of-element]]). Let $f(x) = x^n$ and $g(y) = y^u$. By the laws of exponents, for every $x \in G$

$$g(f(x)) = (x^n)^u = x^{un} = x^{1 - vN} = x\,(x^N)^{-v} = x ,$$

and for every $y \in G$, in the same way, $f(g(y)) = (y^u)^n = y^{un} = y\,(y^N)^{-v} = y$. So $f$ and $g$ are inverse to each other, and $f$ is a bijection with inverse $y \mapsto y^u$. In particular every element has exactly one $n$-th root.

(b) Let $p$ be a prime dividing both $n$ and $N$. By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element $y$ of order $p$. Then $y^n = (y^p)^{n/p} = e = e^n$ with $y \ne e$, so $x \mapsto x^n$ is not injective.

For $n = 2$ and $N$ odd this gives Exercise 12 again, with the root $y^u$ where $2u + vN = 1$.

**Techniques.** [[tech.bezout-on-exponents]] in (a): $1$ is written as $un + vN$, and every element is a power of its own $n$-th power. [[tech.drop-a-hypothesis]] in (b): without the coprimality the conclusion fails, with an element of prime order as witness.

**Where else.** [[grp.foundations.order-of-power.proof-divisor-case-then-bezout]]; Exercise 4(c) of this lesson.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.14 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 14.** Let $a, b \in G$ with $a^7 = e$, $b^3 = e$ and $ba = a^2 b$.

(a) Show that $b a^j = a^{2j} b$ and $b^i a^j = a^{2^i j} b^i$ for all $i, j \ge 0$.
(b) Show that $(ab)^n = a^{2^n - 1} b^n$ for every $n \ge 1$.
(c) Compute $(ab)^2$, $(ab)^3$ and $(ab^2)^3$. If $a \ne e$, what is the order of $ab$?
(d) Find a group with such elements $a, b$ in which $a$ has order $7$ and $b$ has order $3$.

<details>
<summary>Solution</summary>

**Answer.** (c) $(ab)^2 = a^3 b^2$, $(ab)^3 = e$, $(ab^2)^3 = e$; if $a \ne e$, $ab$ has order $3$. (d) The maps $x \mapsto 2^i x + t$ of the residues modulo $7$, with $a(x) = x + 1$ and $b(x) = 2x$.

(a) The relation says $b a b^{-1} = a^2$. By statement 1 of [[grp.foundations.order-of-conjugate]], $b a^j b^{-1} = (a^2)^j = a^{2j}$, so $b a^j = a^{2j} b$. Then induction on $i$: for $i = 0$ there is nothing to prove, and if $b^i a^j = a^{2^i j} b^i$ then

$$b^{i+1} a^j = b\,(b^i a^j) = b\, a^{2^i j} b^i = a^{2^{i+1} j}\, b\, b^i = a^{2^{i+1} j} b^{i+1} .$$

(b) Induction on $n$. For $n = 1$, $ab = a^{1} b$. If $(ab)^n = a^{2^n - 1} b^n$, then by (a) with $i = n$, $j = 1$,

$$(ab)^{n+1} = a^{2^n - 1} b^n a b = a^{2^n - 1} a^{2^n} b^n b = a^{2^{n+1} - 1} b^{n+1} .$$

(c) By (b), $(ab)^2 = a^3 b^2$ and $(ab)^3 = a^7 b^3 = e$. For $ab^2$: by (a) with $i = 2$, $b^2 a^j = a^{4j} b^2$, and the same induction as in (b) gives $(ab^2)^n = a^{1 + 4 + \cdots + 4^{n-1}} b^{2n}$; for $n = 3$ the exponent of $a$ is $1 + 4 + 16 = 21 = 3 \cdot 7$, so $(ab^2)^3 = (a^7)^3 (b^3)^2 = e$. If $ab = e$ then $b = a^{-1}$ commutes with $a$, and the relation gives $a^{-1} a = a^2 a^{-1}$, that is $e = a$. So if $a \ne e$ then $ab \ne e$, and as $(ab)^3 = e$ with $3$ prime, $ab$ has order $3$.

(d) In the permutations of the residues modulo $7$, let $a(x) = x + 1$ and $b(x) = 2x$. Since $2 \cdot 4 = 8 \equiv 1$, $b$ is a bijection with inverse $x \mapsto 4x$. Then $b a b^{-1}(x) = 2(4x + 1) = 8x + 2 \equiv x + 2 = a^2(x)$, so $ba = a^2 b$; $a^7(x) = x + 7 \equiv x$ and $b^3(x) = 8x \equiv x$; and $a$ has order $7$ and $b$ has order $3$, since $a^k(x) = x + k$ and $b^k(x) = 2^k x$, with $2^1 = 2$ and $2^2 = 4$ not $\equiv 1$. The maps $x \mapsto 2^i x + t$, $0 \le i \le 2$, $t$ a residue, are the $21$ elements of the group they generate, a model of [[grp.zoo.c7-c3]].

**Techniques.** [[tech.rewrite-to-a-normal-form]]: the relation moves every $b$ to the right of every $a$, so each product becomes $a^j b^i$. [[tech.realise-inside-a-concrete-group]] in (d).

**Where else.** [[grp.foundations.eg-relation-forces-a-fifth-power]]; [[grp.zoo.c7-c3]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.15 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 15.** Find $a, b \in S_4$ with $a^2 \ne e$, $b^2 \ne e$ and $a^2 b^2 = b^2 a^2$, but $ab \ne ba$.

<details>
<summary>Solution</summary>

**Answer.** $a = (1\,2\,3\,4)$ and $b = (1\,2\,4\,3)$.

The square of a $4$-cycle moves each point two places round its cycle, so it is a product of two transpositions: $a^2 = (1\,3)(2\,4)$ and $b^2 = (1\,4)(2\,3)$. Neither is $e$. The three products of two disjoint transpositions in $S_4$, together with $e$, are four elements that commute with one another (a copy of [[grp.zoo.v4]]); here both products $a^2 b^2$ and $b^2 a^2$ are $(1\,2)(3\,4)$. But following points through $b$ and then $a$ gives $ab = (1\,3\,2)$, and through $a$ and then $b$ gives $ba = (1\,4\,2)$. So $ab \ne ba$.

The search was short because the squares of all six $4$-cycles of $S_4$ lie in that commuting set of four elements; so any two $4$-cycles that do not commute are an answer.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.foundations.false-commuting-powers-give-commuting]]; [[grp.foundations.false-order-divisible-by-four-gives-order-four]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** For a group $G$, let $L(G)$ be the set of integers $n$ such that $(ab)^n = a^n b^n$ for all $a, b \in G$.

(a) Show that $L(G)$ contains $0$ and $1$, that $mn \in L(G)$ whenever $m, n \in L(G)$, and that $1 - n \in L(G)$ whenever $n \in L(G)$.
(b) Show that if $G$ is not abelian, then $L(G)$ contains neither $2$ nor $-1$, and no three consecutive integers.
(c) Find $L(S_3)$, $L(D_4)$ and $L(Q_8)$.
(d) From (c), make a conjecture about $L(G)$ in terms of the least $m \ge 1$ with $x^m = e$ for every $x \in G$, when there is one. Test it.

<details>
<summary>Solution</summary>

(a) $(ab)^0 = e = a^0 b^0$ and $(ab)^1 = ab = a^1 b^1$. If $m, n \in L(G)$, then for all $a, b$, by the laws of exponents, the law at $m$, and the law at $n$ applied to the pair $a^m, b^m$,

$$(ab)^{mn} = \big((ab)^m\big)^n = (a^m b^m)^n = (a^m)^n (b^m)^n = a^{mn} b^{mn} .$$

If $n \in L(G)$, then by [[grp.foundations.shifted-power-law]], $(ba)^{n-1} = a^{n-1} b^{n-1}$ for all $a, b$. Taking inverses of both sides, by the laws of exponents and the reversal rule ([[grp.foundations.inverse-of-product]]): $(ba)^{1-n} = b^{1-n} a^{1-n}$ for all $a, b$. As $(a, b)$ runs over all pairs, so does $(b, a)$; so $(xy)^{1-n} = x^{1-n} y^{1-n}$ for all $x, y$, and $1 - n \in L(G)$.

(b) If $2 \in L(G)$ then $G$ is abelian by [[grp.foundations.square-law-abelian]]. If $-1 \in L(G)$ then $1 - (-1) = 2 \in L(G)$ by (a). If $L(G)$ contains three consecutive integers then $G$ is abelian by [[grp.foundations.three-consecutive-powers]].

(c) $L(S_3)$ is the set of $n$ with $n \equiv 0$ or $1 \pmod 6$: [[grp.foundations.eg-power-laws-in-s3]]. For $D_4$ and $Q_8$ ([[grp.zoo.d4]], [[grp.zoo.q8]]): every element has order $1$, $2$ or $4$, so $x^4 = e$ for every $x$, and $x^n$ depends only on the remainder of $n$ on division by $4$. So $L(G)$ is a union of classes modulo $4$. It contains the classes of $0$ and $1$ by (a). It does not contain the class of $2$, since $2 \notin L(G)$ by (b). It does not contain the class of $3$, since that is the class of $-1$, and $-1 \notin L(G)$ by (b). So $L(D_4) = L(Q_8)$ is the set of $n$ with $n \equiv 0$ or $1 \pmod 4$.

(d) In all three cases $L(G)$ is the set of $n \equiv 0$ or $1$ modulo $m$, where $m$ is $6$, $4$, $4$. The natural conjecture: *if $G$ is not abelian and $m$ is the least positive integer with $x^m = e$ for all $x$, then $L(G) = \lbrace n : n \equiv 0 \text{ or } 1 \pmod m \rbrace$.* One inclusion always holds: if $n \equiv 0$ then both sides of the law are $e$, and if $n \equiv 1$ both sides are $ab$. The other inclusion fails. Let $G$ be the direct product of $Q_8$ and a cyclic group $C_3$ of order $3$ ([[grp.products.direct-product]]), with componentwise multiplication. Then $x^{12} = e$ for every $x$, and an element whose first component has order $4$ and second has order $3$ has order $12$, so $m = 12$. But $4 \in L(G)$: in the first component every fourth power is $e$, and the second component is abelian, so both sides of the law agree in each component. And $4 \not\equiv 0, 1 \pmod{12}$.

A reader may go further. In this group $L(G)$ is the set of $n$ with $n \equiv 0$ or $1 \pmod 4$, decided by the non-abelian factor alone, since the law always holds in an abelian factor. Likewise the direct product of the Heisenberg group over $\mathbb{F}_3$ ([[grp.foundations.false-cube-law-abelian]]) with $C_2$ has $m = 6$, and $3 \in L(G)$: cubing sends a pair $(h, c)$ to $(I, c)$, and that respects products. A better conjecture would speak of the part of the group that does not commute, not of $m$.

**Techniques.** [[tech.tabulate-and-guess]]: three small groups are worked out, a pattern is stated, and it is tested on a fourth group.

**Where else.** [[grp.foundations.eg-power-laws-in-s3]]; [[grp.foundations.three-consecutive-powers]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.17 form=prove marking=judged level=4 check=attacked -->
**Exercise 17.** Let $G$ be a finite group that is not abelian and in which $(ab)^3 = a^3 b^3$ for all $a, b \in G$. Show that $G$ has at least $27$ elements.

<details>
<summary>Solution</summary>

*Cubing as a map.* Let $f(x) = x^3$. By the hypothesis $f(xy) = f(x)f(y)$, and $f(x^{-1}) = f(x)^{-1}$ by the laws of exponents. By statement 3 of [[grp.foundations.cube-law]], every value of $f$ lies in the centre $Z = Z(G)$. The image $f(G)$ contains $e = f(e)$ and is closed under products and inverses, so it is a subgroup, and $f(G) \le Z$.

*The fibres of $f$.* Let $T = \lbrace x \in G : x^3 = e \rbrace$. It contains $e$, and it is closed under products and inverses because $f$ respects both, so it is a subgroup. For $x, y \in G$, $f(x) = f(y)$ holds exactly when $f(xy^{-1}) = e$, that is $xy^{-1} \in T$, that is $x \in Ty$. So the elements with a given value of $f$ form a right coset of $T$, and each has $|T|$ elements. There is one such coset for each value, so

$$|G| = |T| \cdot |f(G)| .$$

*$T$ has order a power of $3$, at least $3$.* Every element of $T$ other than $e$ has order $3$. If a prime $p \ne 3$ divided $|T|$, then $T$ would have an element of order $p$ by Cauchy's theorem ([[grp.actions.cauchy]]); so $|T| = 3^k$. $G$ is not abelian, so by statement 4 of [[grp.foundations.cube-law]] it has an element of order $3$; so $k \ge 1$.

*The centre has index at least $9$.* By Lagrange's theorem ([[grp.cosets.lagrange]]) applied to $f(G) \le Z \le G$, $[G : f(G)] = [G : Z]\,[Z : f(G)]$, and $[G : f(G)] = |G| / |f(G)| = |T| = 3^k$. So $[G : Z]$ divides $3^k$. The quotient $G/Z$ is not cyclic, since otherwise $G$ would be abelian ([[grp.cosets.quotient-by-centre-cyclic]]). A group of order $1$ or $3$ is cyclic. So $[G : Z]$ is a power of $3$ that is at least $9$, and $|T| = 3^k \ge [G : Z] \ge 9$.

*Ruling out $9$ and $18$.* Now $|G| = 3^k \, |f(G)|$ with $3^k \ge 9$. Suppose $|G| < 27$. Then $3^k = 9$ and $|f(G)| \in \lbrace 1, 2 \rbrace$.

If $|f(G)| = 1$ then $|G| = 9$, and a group of order $9$ is abelian ([[grp.pgroups.order-p-squared]]), a contradiction.

If $|f(G)| = 2$ then $|G| = 18$ and $f(G) = \lbrace e, z \rbrace$ with $z$ central of order $2$. Since $z^3 = z \ne e$, $z \notin T$. The $18$ products $t z^i$ with $t \in T$ and $i \in \lbrace 0, 1 \rbrace$ are distinct: if $t z^i = t' z^{i'}$ then $t'^{-1} t = z^{i' - i}$ lies in $T$ and in $\lbrace e, z \rbrace$, so it is $e$, and then $i = i'$ and $t = t'$. So they are all of $G$. $T$ has order $9$, so it is abelian ([[grp.pgroups.order-p-squared]]), and $z$ is central; so $(t z^i)(t' z^{i'}) = t t' z^{i + i'} = t' t z^{i' + i} = (t' z^{i'})(t z^i)$, and $G$ is abelian, a contradiction.

So $|G| \ge 27$. The Heisenberg group over $\mathbb{F}_3$ ([[grp.foundations.false-cube-law-abelian]]) has exactly $27$ elements, so the bound is attained.

**Techniques.** [[tech.fibres-are-cosets]]: the elements with a given cube form a coset of the elements whose cube is $e$, so all fibres have the same size. [[tech.rule-out-cyclic-central-quotient]]: the index of the centre cannot be $1$ or $3$.

**Where else.** [[grp.foundations.false-exponent-three-abelian]]; [[grp.pgroups.order-p-squared.proof-quotient-by-centre-cyclic]]; [[grp.actions.orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.18 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 18.** (a) Show that $S_3$ contains no elements $a, b$ with $ab \ne ba$ and $(ab)^3 = a^3 b^3$.
(b) Find such a pair in a group of order $12$.

<details>
<summary>Solution</summary>

**Answer.** (a) There is none. (b) $a = (2\,3\,4)$ and $b = (1\,2\,4)$ in $A_4$.

(a) The elements of $S_3$ are $e$, the three transpositions, of order $2$, and the two $3$-cycles $c$ and $c^2 = c^{-1}$, of order $3$. Two powers of one element commute, so a pair that does not commute contains no $e$ and is not $c, c^2$. Two different transpositions $t, u$: they share exactly one point, so after renaming the points $t = (i\,j)$ and $u = (i\,k)$ with $i, j, k$ the three points, and following the points as in the pair gives $tu = (i\,k\,j)$, a $3$-cycle. So $(tu)^3 = e$, while $t^3 u^3 = tu \ne e$. A $3$-cycle $c$ and a transposition $t$, in either order: the set $\lbrace e, c, c^2 \rbrace$ is closed under products, so if $ct$ were in it then $t = c^{-1}(ct)$ would be too, which it is not; so $ct$ is a transposition and $(ct)^3 = ct$. But $c^3 t^3 = t$, and $ct = t$ would give $c = e$. The same argument with $tc$ in place of $ct$ shows $(tc)^3 = tc \ne t = t^3 c^3$.

(b) In $A_4$ ([[grp.zoo.a4]]) take $a = (2\,3\,4)$ and $b = (1\,2\,4)$. Then $ab = (1\,3\,4)$ and $ba = (1\,2\,3)$, so $ab \ne ba$, and $a$, $b$, $ab$ have order $3$, so $(ab)^3 = e = a^3 b^3$.

A search by machine (in the script for this lesson) finds no such pair in $D_4$, $Q_8$ or the group of symmetries of a regular pentagon either.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.foundations.false-cube-law-for-one-pair]]; [[grp.foundations.false-squares-form-subgroup]], whose witness is also $A_4$.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.19 form=prove marking=judged level=2 check=attacked -->
**Exercise 19.** Let $M$ be a monoid and let $g, a, c \in M$ with $ga = cg$.

(a) Show that $g a^n = c^n g$ for every $n \ge 0$.
(b) Deduce that in a group $(g a g^{-1})^n = g a^n g^{-1}$ for every integer $n$.
(c) Give an instance of (a) in the monoid of $2 \times 2$ real matrices under multiplication in which $g$ is not invertible.

<details>
<summary>Solution</summary>

(a) Induction on $n$. For $n = 0$ both sides are $g$. If $g a^n = c^n g$, then

$$g a^{n+1} = (g a^n) a = c^n (g a) = c^n (c g) = c^{n+1} g ,$$

by the powers in a monoid ([[grp.foundations.powers-in-a-monoid]]), the induction hypothesis, and the hypothesis $ga = cg$.

(b) Put $c = g a g^{-1}$. Then $cg = g a g^{-1} g = ga$, so (a) applies: $g a^n = c^n g$ for $n \ge 0$, and multiplying on the right by $g^{-1}$ gives $c^n = g a^n g^{-1}$. For $n = -k$ with $k \ge 1$, by the laws of exponents and the reversal rule, $c^{-k} = (c^k)^{-1} = (g a^k g^{-1})^{-1} = g (a^k)^{-1} g^{-1} = g a^{-k} g^{-1}$.

(c) Let

$$g = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad a = \begin{pmatrix} 2 & 0 \\ 5 & 3 \end{pmatrix}, \qquad c = \begin{pmatrix} 2 & 0 \\ 0 & 7 \end{pmatrix}.$$

Then $ga = \begin{pmatrix} 2 & 0 \\ 0 & 0 \end{pmatrix} = cg$, and $g$ has determinant $0$. By (a), $g a^n = c^n g = \begin{pmatrix} 2^n & 0 \\ 0 & 0 \end{pmatrix}$: the first row of $a^n$ is $(2^n, 0)$, whatever the other row is. Here (b) has nothing to say, since $g^{-1}$ does not exist.

So the identity of (b), proved in [[grp.foundations.order-of-conjugate.proof-conjugate-the-powers]] by cancelling the inner factors $g^{-1} g$, needs no inverse of $g$ at all in the form (a).

**Techniques.** None from the registry. The solution moves $g$ one letter to the right at a time, by induction.

**Where else.** [[grp.foundations.order-of-conjugate.proof-conjugate-the-powers]]; [[grp.foundations.commuting-powers.proof-move-one-factor-at-a-time]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.exponents.20 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 20.** Let $n$ be an integer, and suppose that $(ab)^n = a^n b^n$ for all $a, b \in G$.

(a) Show that $a^{n-1} b^n = b^n a^{n-1}$ for all $a, b \in G$.
(b) Show by an example that $a^{n-1}$ need not lie in the centre of $G$.

<details>
<summary>Solution</summary>

(a) By [[grp.foundations.shifted-power-law]], the law at $n$ for the pair $a, b$ gives $(ba)^{n-1} = a^{n-1} b^{n-1}$. Now evaluate $(ba)^n$ in two ways. By the law at $n$ for the pair $b, a$, $(ba)^n = b^n a^n$. By the laws of exponents and the equation just found,

$$(ba)^n = (ba)^{n-1}(ba) = a^{n-1} b^{n-1} b a = a^{n-1} b^n a .$$

So $b^n a^{n-1} a = a^{n-1} b^n a$, and cancelling $a$ on the right gives $b^n a^{n-1} = a^{n-1} b^n$.

(b) The Heisenberg group over $\mathbb{F}_3$ with $n = 3$ ([[grp.foundations.false-cube-law-abelian]]). There the law at $3$ holds, and by (a) every square commutes with every cube, which says nothing since every cube is $I$. But the square of $X$ (the matrix with $x = 1$, $y = z = 0$) is the matrix with $x = 2$, $y = z = 0$, and multiplying it by $Y$ (with $y = 1$, $x = z = 0$) gives, in one order, the matrix with $x = 2$, $y = 1$, $z = 2$, and in the other order the matrix with $x = 2$, $y = 1$, $z = 0$. So $X^2$ is not central.

For $n = 3$, (a) says that every square commutes with every cube; [[grp.foundations.cube-law]] proves more, that every cube is central. For $n = 2$, (a) says that every $a$ commutes with every square, and the square law gives all of commutativity.

**Techniques.** [[tech.evaluate-a-product-two-ways]]: $(ba)^n$ is computed once by the hypothesis and once through the shifted law.

**Where else.** [[grp.foundations.three-consecutive-powers.proof-compare-consecutive-identities]]; [[grp.foundations.cube-law.proof-squares-anticommute-then-fourth-powers]].

</details>

## Techniques in this lesson

**[[tech.evaluate-a-product-two-ways]]: compute one product in two ways and compare.** Used in the proof of [[grp.foundations.three-consecutive-powers]] and in statement 3 of the proof of [[grp.foundations.cube-law]], where $(ab)^{n+1}$ or $(ab)^4$ is computed once with one law and once with another; in Exercise 9, which puts the first of these in order; and in Exercise 20, with $(ba)^n$. Where else: [[grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways]]; [[grp.foundations.inverse-in-a-monoid-unique.proof-bracket-three-factors-two-ways]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a statement across conjugation.** Used in Proof B of [[grp.foundations.commuting-powers]], in Proof B of [[grp.foundations.shifted-power-law]], in the example [[grp.foundations.eg-relation-forces-b-to-the-31]], and in Exercises 6 and 7(a). Exercise 14(a) uses the same statement on conjugates once, but its move is the normal form, and it is not tagged. Where else: [[grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism]]; [[grp.foundations.transport-of-structure.proof-pull-each-axiom-back]].

**[[tech.check-on-generators]]: show the elements with the property form a subgroup.** Used in Exercise 5, where the elements commuting with $a$ are closed under products and inverses and so contain every power of $b$; the comparison after the proofs of [[grp.foundations.commuting-powers]] makes the same point. Where else: [[grp.cosets.centraliser]]; [[grp.foundations.generated-by-commuting]].

**[[tech.bezout-on-exponents]]: write $1$ as a combination of exponents.** Used in Exercise 4(c), where two coprime exponents recover the element, in Exercise 13(a), where $n$ coprime to the order gives unique $n$-th roots, and in "Where the argument fails" of [[grp.foundations.false-commuting-powers-give-commuting]], where $a$ is recovered as a power of $a^m$. Where else: [[grp.foundations.order-of-power.proof-divisor-case-then-bezout]]; [[grp.foundations.units-mod-n-form-a-group.proof-bezout]].

**[[tech.compare-sizes-to-force-equality]]: on a finite set, onto gives one-to-one.** Used in Exercise 12. Where else: [[grp.foundations.translations-are-bijections.proof-injective-and-count]]; [[grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto]].

**[[tech.rewrite-to-a-normal-form]]: push every $b$ to the right.** Used in Exercise 14. Where else: [[grp.foundations.eg-relation-forces-a-fifth-power]]; [[grp.zoo.c7-c3]].

**[[tech.realise-inside-a-concrete-group]]: model relations by permutations or matrices.** Used in [[grp.foundations.eg-relation-forces-b-to-the-31]], in [[grp.foundations.false-cube-law-abelian]] (matrices over $\mathbb{F}_3$), and in Exercises 7(b) and 14(d). Where else: [[grp.foundations.eg-bijections-of-a-set]]; [[grp.linear.heisenberg-group]].

**[[tech.expand-one-plus-nilpotent-binomially]]: $(I + N)^3 = I$ in characteristic $3$.** Used in [[grp.foundations.false-cube-law-abelian]]. Where else: [[grp.linear.heisenberg-over-prime-fields]]; [[grp.linear.orders-of-unipotent-matrices]].

**[[tech.drop-a-hypothesis]]: remove a hypothesis and look for a witness.** Used throughout the false neighbours: [[grp.foundations.false-involutions-commute]], [[grp.foundations.false-two-consecutive-powers]], [[grp.foundations.false-cube-law-abelian]], [[grp.foundations.false-cube-law-for-one-pair]]; and in Exercise 13(b). Where else: [[grp.foundations.false-cancellative-monoid-is-a-group]]; [[grp.foundations.false-one-sided-cancellation-suffices]].

**[[tech.ask-what-the-proof-used]]: reread a proof for where its hypothesis is used.** Used in the comparison after the proofs of [[grp.foundations.exponent-two-abelian]], which finds that three elements suffice, and in Exercise 10(a). The remark after the proof of [[grp.foundations.three-consecutive-powers]], that only one pair is involved, is the same move. Where else: [[x.grp.foundations.first-consequences.13]]; [[x.grp.foundations.order-of-element.08]].

**[[tech.search-the-small-groups-first]]: try $C_2$, $S_3$, $D_4$, $Q_8$, $A_4$ in turn.** Used in Exercises 4(a), 4(b), 10(b), 15 and 18. Where else: [[grp.foundations.false-order-divisible-by-four-gives-order-four]]; [[grp.foundations.false-squares-form-subgroup]].

**[[tech.tabulate-and-guess]]: compute a few cases, conjecture, test.** Used in Exercise 16. Where else: [[x.grp.foundations.order-of-element.15]]; [[x.grp.foundations.group-axioms.15]].

**[[tech.fibres-are-cosets]]: the elements with a given image form a coset.** Used in Exercise 17, for the map $x \mapsto x^3$. Where else: [[grp.actions.transporter-is-coset]]; [[grp.homs.first-isomorphism]].

**[[tech.rule-out-cyclic-central-quotient]]: the quotient by the centre is not cyclic.** Used in Exercise 17. Where else: [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.pgroups.order-p-squared.proof-quotient-by-centre-cyclic]].

Exercises 1, 2, 3, 8, 11 and 19 use none of these techniques; each says so in its solution, with what it does instead.

## Connections

- **What the lesson uses.** The laws of exponents of [[grp.foundations.laws-of-exponents]], cancellation ([[grp.foundations.cancellation]]) and the reversal rule ([[grp.foundations.inverse-of-product]]), all from [[lesson.grp.foundations.first-consequences]]; and statement 1 of [[grp.foundations.order-of-conjugate]], that conjugation carries powers to powers, from [[lesson.grp.foundations.order-of-element]]. The blueprint planned that statement as a unit of this lesson, [[grp.foundations.conjugate-power]]; it is already proved there, and this lesson cites it instead of proving it again. Exercise 19 gives the form of it that needs no inverse.
- **How the theorems hang together.** The shifted law [[grp.foundations.shifted-power-law]] is the engine: for $n = 2$ it is the square law [[grp.foundations.square-law-abelian]], and through that it gives Proof A of [[grp.foundations.exponent-two-abelian]]; for $n = 3$ it is the first step of the cube law [[grp.foundations.cube-law]]. The cube law and [[grp.foundations.three-consecutive-powers]] share their middle step: the laws at $n$ and $n + 1$ make every $n$-th power commute with everything.
- **What uses them.** A finite group in which every square is $e$ has order a power of $2$ ([[grp.foundations.exponent-two-order]], in [[lesson.grp.foundations.mixed-sheet]]), and the proof needs commutativity from [[grp.foundations.exponent-two-abelian]]. The closure of the elements commuting with $a$ (Proof B of [[grp.foundations.commuting-powers]], Exercise 5) is the reason the centraliser [[grp.cosets.centraliser]] is a subgroup. The law $(ab)^n = a^n b^n$ for commuting elements is what makes the order of a product of commuting elements computable ([[lesson.grp.foundations.coprime-orders]]).
- **What it is easily confused with.** The square law holds pair by pair, the cube law does not ([[grp.foundations.false-cube-law-for-one-pair]]). One exponent law, or two consecutive ones, do not force commutativity ([[grp.foundations.false-one-exponent-law-forces-abelian]], [[grp.foundations.false-two-consecutive-powers]]); three do. Commuting is not transitive ([[grp.foundations.false-commuting-is-transitive]]), and commuting powers do not make commuting elements ([[grp.foundations.false-commuting-powers-give-commuting]]).
- **What generalises it.** The Heisenberg group, which refutes the cube law, is the first example of a group of class two, where the formula for $(ab)^n$ has a correction term in the commutator ([[grp.nilpotent.power-map-in-class-two]]). No connection outside group theory was looked for.

## Check record

**Independent mathematics review, 10 December 2026.** Re-derived the arguments and checked power laws and concrete witnesses in SageMath. Dropping the restriction on elements of order $3$ strengthens the assertion about a single pair by enlarging its scope.

**State.** Written on 5 December 2026. Attacked twice, both times on 5 December 2026. The first attack: a second agent, given only the lesson file, read the whole lesson, front matter included; it re-derived all nine proofs, taking the proof of the cube law statement by statement (twelve arguments in all), and the solutions of all twenty exercises, recomputed the concrete claims with Python and sympy outside the repository (all agreed), confirmed by exhaustive search the claims about $S_3$, $D_4$, $Q_8$, $D_5$ and $A_4$ in the false statement on the cube law for one pair, found no false statement and no failing witness, and raised six objections, on framing, one wrong warrant and well-posedness, all resolved by a fix to the text. The second attack examined only the eight items changed in answer to the first: [[grp.foundations.false-cube-law-for-one-pair]], [[grp.foundations.cube-law]] (statement, remark and proof), [[grp.foundations.commuting-powers]] (statement and remark), [[grp.foundations.false-commuting-powers-give-commuting]], [[grp.foundations.eg-power-laws-in-s3]] (the table and the closing paragraph), Exercises 9 and 13, and the front matter (every reason in `assumes` and `connections`, checked against the body), together with the Check record and the `check` marks of those units. It re-derived each proof and solution there, recomputed the witnesses with Python outside the repository (the group of order $20$, the products in $A_4$ and $D_4$, the table for $S_3$ and $L(S_3)$ on $[-13, 13]$, and an exhaustive search of $S_3$, $D_4$, $Q_8$ and $D_5$), all of which agreed, found every statement examined true and both exercises well posed, and confirmed that the fixes for the first five objections of the first round resolve them. It did not read the script. It raised eight objections, on wording, counts and metadata, none on a mathematical statement or a witness; all eight were resolved by a fix to the text. In all, fourteen objections, none open, and no unit is disputed. Every unit is marked `attacked`; units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. There will be no third attack. The units changed in answer to the second attack have therefore not been re-attacked: [[grp.foundations.commuting-powers]] (the remark on the converse), [[grp.foundations.cube-law]] (the remark after the statement), [[grp.foundations.false-commuting-powers-give-commuting]] (a new cheapest witness, $m = 0$, and an inline proof of the case $m$ coprime to the order in "Where the argument fails"), [[grp.foundations.eg-power-laws-in-s3]] (the closing paragraph), and the front matter (new and extended reasons in `assumes`); outside the units, the entry for [[tech.bezout-on-exponents]] in the Techniques section now names that inline proof.

**What the script asserts.** `checks/exponents.py` asserts every concrete claim of the units marked `script`: the pair (the products in $S_3$ and in the units modulo $8$); the example on multiples in $\mathbb{Z}/12$; the example of the relation forcing $b^{31} = e$ (the maps of the residues modulo $31$, the relation, the orders, and $a^j b a^{-j} = b^{2^j}$ for $j \le 5$); the example on exponent laws in $S_3$ (the set of $n$ from $-18$ to $18$, the reduction modulo $6$ and the table); the witnesses of all seven false statements (for the false statement on commuting powers, both the cheapest witness with $m = 0$ and the witness in $D_4$), including the Heisenberg group over $\mathbb{F}_3$ (its $27$ elements, that every cube is $I$, the products $XY$ and $YX$), the products in $A_4$ and $S_4$, and the group of order $20$ of the maps $x \mapsto ux + t$ modulo $5$ (its element orders $1$, $2$, $4$, $5$, the products $ab$ and $ba$, the cubes $(ab)^3 = a^3b^3$ and $(ba)^3 \ne b^3a^3$, that $a^3$ and $b^3$ do not commute, and that cubing is a bijection); and the answers to Exercises 1, 2, 4, 7(b), 8, 10(b), 14, 15, 18 and 20(b).

**What it does not assert.** No general statement or proof is checked by the script. For some units it asserts instances only, which do not earn the mark `script`: the formula of Exercise 6 for $n$ from $-6$ to $11$; the sets $L(G)$ of Exercise 16 for $n$ from $-12$ to $12$, and the claims about $Q_8 \times C_3$ and about the product of the Heisenberg group over $\mathbb{F}_3$ with $C_2$; and the instance of Exercise 19(c). The minimality claim of Exercise 17 is not checked by machine at all; the script checks only that the Heisenberg group over $\mathbb{F}_3$ is a witness of order $27$.

**Objections from the first attack.**

1. `grp.foundations.false-cube-law-for-one-pair`, gap. The unit was presented as the cube law with its hypothesis on all pairs dropped, but its witness $A_4$ also breaks the other hypothesis, having elements of order $3$; so it did not isolate one hypothesis, and as worded the statement was already refuted by the pair $X, Y$ of [[grp.foundations.false-cube-law-abelian]]. Fixed: the statement now keeps the condition that $G$ has no element of order $3$, with the group of order $20$ of the maps $x \mapsto ux + t$ modulo $5$ ([[grp.zoo.f20]]) as witness, $a(x) = x + 1$, $b(x) = 3x$; the weaker statement and its witnesses $X, Y$ and $A_4$ are kept in a paragraph of their own; "Where the argument fails" now says that cubing is still injective there and that what fails is $a^3 b^3 = b^3 a^3$ and the law for the pair $b, a$; the paragraph introducing the false neighbours says which hypothesis of statement 4 each false statement drops or weakens. The script asserts the new witness.
2. `grp.foundations.cube-law`, unclear. The remark "for one pair it does not make the pair commute" suggested that the hypothesis for all pairs does, which without the condition on elements of order $3$ it does not. Fixed: the remark now says that only statement 4 concludes commutativity, that it needs both hypotheses, and that the one-pair version fails even with no element of order $3$.
3. `x.grp.foundations.exponents.09`, gap. The reason given for rejecting line H, that $a^n b^n ab$ does not end in $b^n$, is false for $n = 1$, where H is a valid step; and any factor can be removed by multiplying by $b^{-n}$, so the real fault is what that gives. Fixed: the statement now asks for an argument valid for every integer $n$ and says that each rejected line is wrong for some values of $n$; the solution says that H is valid only for $n = 1$ (where E, B, H make a proof), and that for other $n$ multiplying by $a^{-n}$ and $b^{-n}$ gives $b^n a b^{1-n} = ab$, with the cases $n = 0$ and $n = -1$; it also says that D holds for $n = \pm 1$.
4. `grp.foundations.false-commuting-powers-give-commuting`, unclear. The unit and the remark after [[grp.foundations.commuting-powers]] called the false statement "the converse of statement 1", but the literal converse of statement 1, for all $m$ and $n$, is true; and "it holds when $m = 1$" left out $m = -1$. Fixed in both places: the false statement is the converse for one fixed exponent $m$, with $n = 1$; the remark says the literal converse is true; the unit says it holds for $m = 1$ and $m = -1$, with the reason for $m = -1$.
5. `x.grp.foundations.exponents.13`, nit. The preamble fixed $\gcd(n, N) = 1$, which part (b) then contradicted. Fixed: the preamble takes any integer $n$, and the coprimality is now a hypothesis of part (a) and of its solution.
6. Front matter (`lesson.grp.foundations.exponents`), nit. The reason for [[grp.foundations.inverse-of-product]] missed its uses in the pair and in Exercises 10(a) and 19(b), and [[grp.zoo.v4]] and [[grp.zoo.c7-c3]] were cited but not assumed. Fixed: the reason now lists those uses; [[grp.zoo.v4]] is assumed for Exercise 15, and [[grp.zoo.c7-c3]] is listed as a pointer only. [[grp.zoo.f20]] was added for the new witness of objection 1, and the reasons for [[grp.zoo.a4]] and [[grp.cosets.lagrange]] were updated to match.

**Objections from the second attack.**

1. Front matter (`lesson.grp.foundations.exponents`), error. The reason for [[grp.zoo.s3]] said that three false statements compute in $S_3$; four do (on involutions, on one exponent law, on two consecutive exponents, and on transitivity, whose cheapest witness is in $S_3$). Fixed: the reason now names them, together with a fifth, the false statement on commuting powers, whose new cheapest witness (the fix to objection 4) is also in $S_3$.
2. Check record (`lesson.grp.foundations.exponents`), unclear. The State paragraph said that the first attack "re-derived all twelve proofs", but the lesson has nine proof units. The first attack's report counted the proof of the cube law as four arguments, one per statement, which gives twelve; it did not count the examples. Fixed: the paragraph now says nine proofs, with the proof of the cube law taken statement by statement, twelve arguments in all.
3. `grp.foundations.cube-law`, unclear. The remark "only statement 4 concludes that elements commute" is false as worded, since statement 3 concludes that every cube commutes with every element. Fixed: it now says that only statement 4 concludes that $G$ is abelian.
4. `grp.foundations.false-commuting-powers-give-commuting`, unclear. With $m = 0$ the statement is refuted by any pair that does not commute, since $a^0 = e$ commutes with everything, and the unit did not say so, unlike its sister units. Fixed: the Witness section now gives $m = 0$ (with $a = (1\,2)$, $b = (1\,3)$ in $S_3$) as the cheapest witness and the $D_4$ pair as the witness with $m = 2$; "Where the argument fails" covers both, and proves inline that $a$ is a power of $a^m$ when $m$ is coprime to the order of $a$. The script asserts the new witness.
5. `grp.foundations.commuting-powers`, nit. "The converse for one fixed exponent $m$ ... is false" could be read as false for every $m$, though it holds for $m = \pm 1$. Fixed: the remark now says it is true for $m = 1$ and $m = -1$ and false in general, for instance for $m = 0$ and $m = 2$.
6. `grp.foundations.eg-power-laws-in-s3`, unclear. The closing paragraph said that each false neighbour drops or weakens one hypothesis, then described one of them as reversing statement 1 of the theorem on commuting powers. Fixed: it now says "by dropping or weakening one hypothesis, or, in one case, by reversing an implication".
7. Front matter (`lesson.grp.foundations.exponents`), nit. Several units cited as warrants were not in `assumes`: [[grp.foundations.powers-of-a-power]], [[grp.foundations.even-order-has-involution]], [[grp.foundations.distinct-powers]], [[grp.foundations.order-divides-group-order]], [[grp.foundations.powers-in-a-monoid]], [[grp.foundations.integer-powers]] and [[grp.foundations.eg-residues-under-addition]]. Fixed: the five that come from earlier lessons are now assumed, each with its uses. The other two are units of the next lesson, so the route cannot take them as known; they are listed as pointers only, like [[grp.zoo.c7-c3]]. Exercise 12 already gets its warrant from Lagrange's theorem and [[grp.foundations.distinct-powers]], and the false statement on commuting powers now proves inline the one case of [[grp.foundations.powers-of-a-power]] it needs.
8. Front matter (`lesson.grp.foundations.exponents`), nit. Several reasons in `assumes` read as complete lists but missed uses. Fixed: [[grp.foundations.inverse-of-product]] now also lists Exercise 2(c), the chain in the false statement on involutions and the remark in the false statement on one exponent law; [[grp.foundations.cancellation]] now lists the pair, both proofs of the shifted law, Proof A of exponent two and Exercises 2(d), 9, 11 and 20(a); [[grp.foundations.order-of-conjugate]] now names its statement 3, cited in the comparison after the proofs of the shifted law; [[grp.zoo.heisenberg-p]] now lists Exercises 16, 17 and 20(b); [[grp.zoo.cn]] and [[grp.products.direct-product]] now include the product of the Heisenberg group over $\mathbb{F}_3$ with $C_2$ in Exercise 16. A search of the body for further uses also added Exercise 20(b) to the reason for [[grp.cosets.centre]], and the search reported in the false statement on the cube law for one pair to the reasons for [[grp.zoo.d4]] and [[grp.zoo.q8]].

**Blueprint ids not written here.** The blueprint's [[grp.foundations.conjugate-power]] is statement 1 of [[grp.foundations.order-of-conjugate]], and its [[grp.foundations.false-power-of-product]] is [[grp.foundations.false-square-of-product]] together with [[grp.foundations.false-inverse-of-product-keeps-the-order]]; both are cited, not re-created. The blueprint's proof [[grp.foundations.laws-of-exponents.proof-induction-then-signs]] is not written: the written proof of the laws, in the previous lesson, already discusses the case split on signs and finds it to be the same idea.
