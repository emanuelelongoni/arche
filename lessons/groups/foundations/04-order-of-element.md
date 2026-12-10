---
id: lesson.grp.foundations.order-of-element
title: The order of an element
cluster: grp.foundations
state: draft
assumes:
  - id: grp.foundations.group
    reason: Every statement is derived from the group axioms. The laws of exponents for integer powers, cancellation and the reversal rule for the inverse of a product are also used throughout; they are proved in lessons 1 to 3 of this cluster and named in the text by their planned ids.
  - id: grp.zoo.units-mod-n
    reason: The pair, an example and Exercises 3, 7, 10 and 15 compute orders of residues modulo n that are coprime to n, under multiplication.
  - id: grp.zoo.v4
    reason: The witness to the false statement that an order divisible by 4 gives an element of order 4.
  - id: grp.zoo.d4
    reason: Exercise 7 counts the involutions among the eight symmetries of a square.
  - id: grp.zoo.q8
    reason: The solution of Exercise 7 gives the quaternion group as a second group of order 8 with one involution, and Exercise 11 names its element -1 as an example of a unique involution.
  - id: grp.homs.homomorphism
    reason: Proof B of the statement that conjugates have the same order borrows the word isomorphism for a bijection that respects products; the proof checks on the spot everything it needs about such maps.
  - id: grp.cosets.centre
    reason: Exercise 11 concludes that an element lies in the centre.
  - id: grp.permutations.cayley
    reason: The solution of Exercise 16 lets the group act on itself by left multiplication, as in Cayley's theorem.
  - id: grp.permutations.sign
    reason: The solution of Exercise 16 uses that the sign of a permutation is a homomorphism to the group with elements 1 and -1 and that a transposition is odd.
techniques: [tech.take-least-exponent-and-divide, tech.pigeonhole-on-powers, tech.bezout-on-exponents, tech.pair-off-with-an-involution, tech.transport-structure-along-an-isomorphism, tech.test-against-infinite-groups, tech.ask-what-the-proof-used, tech.search-the-small-groups-first, tech.realise-inside-a-concrete-group, tech.compare-sizes-to-force-equality, tech.tabulate-and-guess, tech.count-elements-by-order, tech.act-on-itself-by-translation]
connections:
  - from: grp.foundations.order-of-power
    rel: uses
    to: grp.foundations.order-of-element
    reason: Proof A of the formula for the order of a power computes the set of exponents of g^k with the divisibility criterion that the definition unit carries.
  - from: grp.foundations.subgroups-of-cyclic
    rel: uses
    to: grp.foundations.order-of-power
    reason: Proof B shows that g^k and g^d, with d = gcd(n, k), are powers of each other, so they have the same powers; this is why a cyclic group of order n has one subgroup for each divisor of n, and the formula gives its order n/d.
  - from: grp.foundations.cyclic-by-counting
    rel: uses
    to: grp.foundations.order-of-power
    reason: Counting the elements of order d among the powers of one element of order d uses that g^j has order d exactly when gcd(d, j) = 1 (Exercise 15 makes this count).
  - from: grp.actions.cauchy
    rel: generalises
    to: grp.foundations.even-order-has-involution
    reason: Cauchy's theorem for the prime 2 says that a finite group of even order has an element of order 2, which is the direction from even order to an involution proved here; the theorem gives an element of order p for every prime p dividing the order.
  - from: grp.foundations.even-order-has-involution
    rel: same-idea-as
    to: grp.cosets.lagrange
    reason: Proof B splits G into the pairs {x, ax}, which are the right cosets of the subgroup {e, a}; this is the argument of Lagrange's theorem for a subgroup of order 2.
  - from: grp.foundations.order-of-conjugate
    rel: same-idea-as
    to: grp.actions.stabilisers-conjugate
    reason: Both carry a property across conjugation by an element, which is an automorphism of the group; here the property is the order of an element, there it is being the stabiliser of a point.
checks:
  scripts: [checks/order_of_element.py]
  attack: {date: 2026-12-04, objections: 27, open: 0}
---

# The order of an element

Throughout, $G$ is a group with identity $e$, written multiplicatively. For $g \in G$ and an integer $k$, the power $g^k$ is defined for every integer $k$, positive, zero or negative (`grp.foundations.integer-powers`), and the laws of exponents hold: $g^m g^k = g^{m+k}$ and $(g^m)^k = g^{mk}$ for all integers $m, k$, and $(g^k)^{-1} = g^{-k}$ (`grp.foundations.laws-of-exponents`, lesson 3). In additive notation $g^k$ is written $kg$. Two facts of arithmetic are used without proof: division with remainder (for integers $k$ and $n \ge 1$ there are unique integers $q, r$ with $k = qn + r$ and $0 \le r < n$), and Bézout's identity (for integers $n, k$, not both $0$, there are integers $u, v$ with $\gcd(n, k) = un + vk$). For integers $n, k$, not both $0$, $\gcd(n, k)$ is the greatest positive integer that divides both; it does not change when $n$ or $k$ is replaced by its negative, and $\gcd(n, 0) = n$ for $n \ge 1$.

## Two cases first

<!-- unit: kind=pair id=grp.foundations.pair-powers-repeat check=attacked,script -->
**Two lists of powers.**

*Case 1: powers of $3$ among the non-zero residues modulo $7$.* The six residues $1, 2, 3, 4, 5, 6$ form a group under multiplication modulo $7$ ([[grp.zoo.units-mod-n]]). Multiply by $3$ again and again, reducing modulo $7$ each time:

$$3^1 = 3,\quad 3^2 = 9 \equiv 2,\quad 3^3 \equiv 6,\quad 3^4 \equiv 18 \equiv 4,\quad 3^5 \equiv 12 \equiv 5,\quad 3^6 \equiv 15 \equiv 1,\quad 3^7 \equiv 3,\quad 3^8 \equiv 2, \ \dots$$

Once $3^6 \equiv 1$ appears, the list starts again: $3^{6 + j} = 3^6 \cdot 3^j \equiv 3^j$. Going backwards, $3^{-1} \equiv 5$, because $3 \cdot 5 = 15 \equiv 1$, and $5 = 3^5$.

*Case 2: powers of the quarter turn.* In the group $GL_2(\mathbb{R})$ of invertible real $2 \times 2$ matrices under matrix multiplication, let

$$A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix},$$

the rotation of the plane by a quarter turn anticlockwise. Then

$$A^2 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix},\quad A^3 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix},\quad A^4 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} = I,\quad A^5 = A, \ \dots$$

and $A^{-1} = A^3$, the quarter turn clockwise.

**Prompt.** In each case, for which exponents $k$ is the $k$-th power the identity? How many different elements appear in the whole list of powers, negative powers included? How does the $k$-th power depend on $k$?

<details>
<summary>What the two cases share</summary>

In Case 1 the identity $1$ appears exactly at the exponents $0, \pm 6, \pm 12, \dots$, the multiples of $6$; in Case 2 the identity $I$ appears exactly at the multiples of $4$. In each case the first positive exponent at which the identity appears, $6$ or $4$, is also the number of different powers, and the $k$-th power depends only on the remainder of $k$ on division by that number. So one number controls the whole list: where the identity occurs, how long the list is before it repeats, and which exponents give the same element. That number is the order of the element, and the Statements below prove that it always behaves this way.

</details>

## Statements

<!-- unit: kind=definition id=grp.foundations.order-of-element check=attacked -->
**Definition and proposition (order of an element).** Let $g \in G$. An integer $k$ with $g^k = e$ is an *exponent* of $g$; the integer $0$ is always one. If $g$ has a positive exponent, the *order* of $g$, written $|g|$, is the least positive exponent of $g$. If $g$ has no positive exponent, $g$ has *infinite order*, written $|g| = \infty$.

The word is used here for one element. The *exponent of a group*, which appears in the "Where else" notes of Exercises 13 and 14, is a different notion: the least positive integer $m$ with $x^m = e$ for every $x$ in the group, when there is one. Throughout this lesson, "exponent" without "of a group" means an exponent of one element. The bars $|\cdot|$ are used only for the order of an element and the number of elements of a set; absolute values and moduli of numbers are written in words.

*Criterion.* If $|g| = n$ is finite, then for every integer $k$

$$g^k = e \iff n \text{ divides } k .$$

So the exponents of $g$ are exactly the multiples of $|g|$. If $|g|$ is infinite, the only exponent of $g$ is $0$.

<!-- unit: kind=theorem id=grp.foundations.distinct-powers check=attacked -->
**Proposition (the distinct powers of an element).** Let $g \in G$.

1. If $|g| = n$ is finite, then for all integers $i, j$ we have $g^i = g^j$ if and only if $n$ divides $i - j$. So $e, g, g^2, \dots, g^{n-1}$ are $n$ different elements, and every power $g^k$ equals $g^r$, where $r$ is the remainder of $k$ on division by $n$.
2. If $|g|$ is infinite, the powers $g^k$, $k \in \mathbb{Z}$, are pairwise different.

In both cases $|g|$ is the number of different powers of $g$. Lesson 5 shows that the powers of $g$ form a subgroup, written $\langle g \rangle$ (`grp.foundations.cyclic-subgroup`), so $|g| = |\langle g \rangle|$.

<!-- unit: kind=theorem id=grp.foundations.finite-group-is-torsion check=attacked -->
**Proposition (in a finite group every order is finite).** If $G$ is finite, then every element $g \in G$ has finite order, and $|g| \le |G|$.

<!-- unit: kind=definition id=grp.foundations.torsion check=attacked -->
**Definition (torsion, torsion-free).** An element of finite order is a *torsion* element (also called *periodic*). A group is a *torsion group* (or *periodic*) if every element has finite order, and *torsion-free* (or *aperiodic*) if the identity is the only element of finite order.

The identity has order $1$, since $e^1 = e$, so it is a torsion element of every group. Hence the trivial group $\lbrace e \rbrace$ is both a torsion group and torsion-free, and it is the only group that is both. A group need be neither: see [[grp.foundations.false-torsion-or-torsion-free]]. By [[grp.foundations.finite-group-is-torsion]], every finite group is a torsion group.

<!-- unit: kind=theorem id=grp.foundations.order-of-power check=attacked -->
**Theorem (the order of a power).** Let $g \in G$ and let $k$ be an integer.

1. If $|g| = n$ is finite, then
$$|g^k| = \frac{n}{\gcd(n, k)} .$$
In particular $|g^k|$ divides $n$; $|g^k| = n$ if and only if $\gcd(n, k) = 1$; and if $d$ is a positive divisor of $n$ then $|g^d| = n/d$.
2. If $|g|$ is infinite and $k \ne 0$, then $|g^k|$ is infinite.

<!-- unit: kind=definition id=grp.foundations.involution check=attacked -->
**Definition (involution).** An *involution* of $G$ is an element of order $2$. Equivalently, it is an element $g \ne e$ with $g = g^{-1}$.

The two descriptions agree. Multiplying $g = g^{-1}$ on the left by $g$ gives $g^2 = e$, and multiplying $g^2 = e$ on the left by $g^{-1}$ gives back $g = g^{-1}$; so $g = g^{-1}$ exactly when $g^2 = e$. An element has order $2$ exactly when $g^2 = e$ and $g^1 \ne e$, that is, when $g = g^{-1}$ and $g \ne e$.

<!-- unit: kind=theorem id=grp.foundations.order-of-conjugate check=attacked -->
**Proposition (conjugates and inverses have the same order).** Let $g, x \in G$.

1. $(x g x^{-1})^k = x g^k x^{-1}$ for every integer $k$.
2. $|g^{-1}| = |g|$ and $|x g x^{-1}| = |g|$. Here an equation between orders means that both are finite and equal, or both are infinite.
3. Consequently $|ab| = |ba|$ for all $a, b \in G$, whether or not $a$ and $b$ commute.

<!-- unit: kind=theorem id=grp.foundations.even-order-has-involution check=attacked -->
**Theorem (groups of even order have involutions).** Let $G$ be a finite group.

1. The number of elements $g \in G$ with $g^2 = e$ has the same parity as $|G|$.
2. $G$ has an involution if and only if $|G|$ is even.
3. If $|G|$ is even, the number of involutions of $G$ is odd.

Finiteness is used in every part: parity means nothing for an infinite set.

## Proofs

<!-- unit: kind=proof id=grp.foundations.order-of-element.proof-divide-by-the-least-exponent of=grp.foundations.order-of-element check=attacked -->
**Proof of the criterion.**

*Idea.* Divide any exponent $k$ by the least positive exponent $n$. The remainder $r$ is again an exponent and lies between $0$ and $n - 1$, so the minimality of $n$ forces $r = 0$.

*Finite order.* Let $|g| = n$. If $n$ divides $k$, say $k = qn$, then $g^k = (g^n)^q = e^q = e$ by the laws of exponents. Conversely, suppose $g^k = e$. Division with remainder gives integers $q, r$ with $k = qn + r$ and $0 \le r < n$ ($q$ may be negative). By the laws of exponents,

$$g^r = g^{k - qn} = g^k \, (g^n)^{-q} = e \cdot e^{-q} = e .$$

So $r$ is an exponent of $g$ with $0 \le r < n$. Since $n$ is the least positive exponent, $r$ is not positive, so $r = 0$ and $n$ divides $k$.

*Infinite order.* Suppose $g$ has no positive exponent and $g^k = e$. Then $g^{-k} = (g^k)^{-1} = e^{-1} = e$ as well. If $k \ne 0$, one of $k$ and $-k$ is a positive exponent of $g$, which is impossible. So $k = 0$. $\blacksquare$

*Uses.* [[grp.foundations.group]], `grp.foundations.laws-of-exponents`, division with remainder.
*Packaging.* Direct; the finite case rests on the minimality of $n$.

The same idea has a second packaging. The set $E$ of exponents of $g$ contains $0$ and is closed under addition and negation, since $g^{k + l} = g^k g^l$ and $g^{-k} = (g^k)^{-1}$. So $E$ is a subgroup of the integers under addition, and the subgroups of the integers are the sets $n\mathbb{Z}$ with $n \ge 0$ (`grp.foundations.subgroups-of-z`, lesson 5); when $E \ne \lbrace 0 \rbrace$, its least positive element is $n = |g|$. The proof of that theorem divides an arbitrary element by the least positive one, exactly as above, so the two packagings are one idea.

<!-- unit: kind=proof id=grp.foundations.distinct-powers.proof-reduce-to-one-power of=grp.foundations.distinct-powers check=attacked -->
**Proof that the powers $e, g, \dots, g^{n-1}$ are the distinct ones.**

*Idea.* An equation between two powers of $g$ is an equation saying that one power of $g$ is $e$.

For integers $i, j$, multiplying $g^i = g^j$ on the right by $g^{-j}$ gives $g^{i-j} = e$ by the laws of exponents, and multiplying $g^{i-j} = e$ on the right by $g^j$ gives back $g^i = g^j$. So

$$g^i = g^j \iff g^{i-j} = e . \qquad (\ast)$$

*Part 1.* Let $|g| = n$. By $(\ast)$ and the criterion of [[grp.foundations.order-of-element]], $g^i = g^j$ if and only if $n$ divides $i - j$. Two of the integers $0, 1, \dots, n-1$ differ by a number strictly between $-n$ and $n$, which is a multiple of $n$ only if it is $0$; so $e, g, \dots, g^{n-1}$ are $n$ different elements. If $k = qn + r$ with $0 \le r < n$, then $n$ divides $k - r$, so $g^k = g^r$. So these $n$ elements are all the powers of $g$.

*Part 2.* Let $|g|$ be infinite. By $(\ast)$ and the criterion, $g^i = g^j$ forces $i - j = 0$. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], `grp.foundations.laws-of-exponents`.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.foundations.finite-group-is-torsion.proof-two-powers-coincide of=grp.foundations.finite-group-is-torsion check=attacked -->
**Proof that every element of a finite group has finite order.**

*Idea.* There are more powers $g^0, g^1, \dots, g^N$ than there are elements of $G$, so two of them coincide, and cancelling gives a positive power equal to $e$.

Let $|G| = N$ and $g \in G$. The $N + 1$ elements $g^0, g^1, \dots, g^N$ all lie in $G$, which has $N$ elements, so two of them are equal (the pigeonhole principle): $g^i = g^j$ with $0 \le j < i \le N$. Multiplying on the right by $g^{-j}$ gives $g^{i-j} = e$. So $i - j$ is a positive exponent of $g$, and $|g| \le i - j \le N$. $\blacksquare$

*Uses.* `grp.foundations.laws-of-exponents`, `grp.foundations.cancellation` (in the form: multiply both sides by $g^{-j}$).
*Packaging.* Direct; the pigeonhole principle.

The bound also follows from [[grp.foundations.distinct-powers]]: if $|g|$ were infinite, $G$ would contain infinitely many different powers of $g$, and if $|g| = n$ then $G$ contains $n$ different powers, so $n \le N$. This is not a second idea: the proof of part 2 of [[grp.foundations.distinct-powers]] is the same cancellation of $g^j$ from $g^i = g^j$.

<!-- unit: kind=proof id=grp.foundations.order-of-power.proof-solve-the-divisibility of=grp.foundations.order-of-power check=attacked -->
**Proof A of the formula for $|g^k|$: compute the exponents of $g^k$.**

*Idea.* An integer $m$ is an exponent of $g^k$ exactly when $km$ is an exponent of $g$, that is, when $n$ divides $km$. Cancel the common factor of $n$ and $k$ and solve for $m$.

*Part 1.* Let $|g| = n$ and $d = \gcd(n, k)$, and write $n = d n'$ and $k = d k'$. By Bézout's identity $d = un + vk$ for some integers $u, v$; dividing by $d \ge 1$ gives
$$1 = u n' + v k' . \qquad (\dagger)$$
For an integer $m$, the laws of exponents and the criterion of [[grp.foundations.order-of-element]] give

$$(g^k)^m = e \iff g^{km} = e \iff n \mid km \iff d n' \mid d k' m \iff n' \mid k' m \iff n' \mid m .$$

The fourth equivalence divides by $d \ge 1$. The last uses $(\dagger)$: if $n'$ divides $k'm$, then $m = u n' m + v k' m$ is a sum of two multiples of $n'$, so $n'$ divides $m$. Conversely, if $n'$ divides $m$ then it divides $k'm$. So the exponents of $g^k$ are exactly the multiples of $n'$, and the least positive one is $n' = n / \gcd(n, k)$.

The consequences: $n / \gcd(n, k)$ divides $n$; it equals $n$ exactly when $\gcd(n, k) = 1$; and for a positive divisor $c$ of $n$, $\gcd(n, c) = c$, so $|g^c| = n/c$.

*Part 2.* Let $|g|$ be infinite and $k \ne 0$. If $(g^k)^m = e$ then $g^{km} = e$, so $km = 0$ by the criterion, and $m = 0$. So $g^k$ has no positive exponent. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]], `grp.foundations.laws-of-exponents`, Bézout's identity.
*Packaging.* Direct: the set of exponents of $g^k$ is computed outright.

<!-- unit: kind=proof id=grp.foundations.order-of-power.proof-divisor-case-then-bezout of=grp.foundations.order-of-power check=attacked -->
**Proof B of part 1: first a divisor, then compare $g^k$ with $g^{\gcd(n, k)}$.**

*Idea.* For a divisor $d$ of $n$, the powers of $g^d$ walk through $g^d, g^{2d}, \dots$ and first reach $e$ at $g^n$. For general $k$, Bézout's identity makes $g^k$ and $g^{\gcd(n,k)}$ powers of each other, and two elements that are powers of each other have the same order.

*Step 1: a divisor.* Let $d$ be a positive divisor of $n$. For $0 < m < n/d$ we have $0 < dm < n$, so $(g^d)^m = g^{dm} \ne e$ because $n$ is the least positive exponent of $g$. And $(g^d)^{n/d} = g^n = e$. So $|g^d| = n/d$.

*Step 2: mutual powers.* Let $x, y \in G$ with $x$ of finite order, and suppose $y = x^u$ for some integer $u$. Then $y^{|x|} = x^{u|x|} = (x^{|x|})^u = e$, so $y$ has the positive exponent $|x|$; hence $|y|$ is finite and $|y| \le |x|$. If also $x = y^w$ for some integer $w$, the same argument with $x$ and $y$ exchanged gives $|x| \le |y|$, so $|x| = |y|$.

*Step 3.* Let $k$ be any integer and $d = \gcd(n, k)$, which divides $n$. Then $g^k = (g^d)^{k/d}$ is a power of $g^d$. By Bézout's identity $d = un + vk$ for some integers $u, v$, so

$$g^d = (g^n)^u \, (g^k)^v = (g^k)^v ,$$

a power of $g^k$. Apply Step 2 with $x = g^d$, which has finite order $n/d$ by Step 1, with $y = g^k$, $u = k/d$ and $w = v$: it gives $|g^k| = |g^d| = n/d$. $\blacksquare$

*Uses.* `grp.foundations.laws-of-exponents`, Bézout's identity, and the definition of $|g|$ as a least positive exponent. Not the criterion of [[grp.foundations.order-of-element]].
*Packaging.* Direct, in three steps.

**Comparing the two proofs.** They are different ideas. Proof A computes the whole set of exponents of $g^k$; it needs the criterion (and so division with remainder) and the identity $(\dagger)$, by which a number dividing $k'm$ divides $m$. It also handles the infinite case in the same breath. Proof B never solves a divisibility: it uses only that $|g|$ is least, and Bézout's identity. What Proof B shows that Proof A hides is that $g^k$ and $g^{\gcd(n, k)}$ are powers of each other, so they have exactly the same powers. That is the statement that generalises: in a cyclic group of order $n$ the subgroup generated by $g^k$ depends only on $\gcd(n, k)$, which is the heart of [[grp.foundations.subgroups-of-cyclic]]. Step 2 of Proof B is also a small theorem worth keeping: elements that are powers of each other have equal orders (by Step 2, if either has finite order then both do and the orders are equal; otherwise both are infinite).

<!-- unit: kind=proof id=grp.foundations.order-of-conjugate.proof-conjugate-the-powers of=grp.foundations.order-of-conjugate check=attacked -->
**Proof A: conjugate the powers.**

*Idea.* In $(xgx^{-1})(xgx^{-1}) \cdots (xgx^{-1})$ every inner $x^{-1}x$ cancels, leaving $x g^k x^{-1}$; and $x g^k x^{-1} = e$ exactly when $g^k = e$.

*Part 1.* For $k = 0$ both sides are $e$. If the formula holds for some $k \ge 0$, then

$$(x g x^{-1})^{k+1} = (x g x^{-1})^k (x g x^{-1}) = x g^k x^{-1} x g x^{-1} = x g^{k+1} x^{-1} ,$$

so by induction it holds for all $k \ge 0$. For $k < 0$, using the case $-k > 0$ and the rule that the inverse of a product is the product of the inverses in reverse order (`grp.foundations.inverse-of-product`),

$$(x g x^{-1})^k = \big( (x g x^{-1})^{-k} \big)^{-1} = (x g^{-k} x^{-1})^{-1} = x \, (g^{-k})^{-1} \, x^{-1} = x g^k x^{-1} .$$

*Part 2.* Let $k \ge 1$. If $x g^k x^{-1} = e$, multiplying on the left by $x^{-1}$ and on the right by $x$ gives $g^k = e$; conversely $g^k = e$ gives $x g^k x^{-1} = x x^{-1} = e$. With part 1, $(x g x^{-1})^k = e$ if and only if $g^k = e$. So $g$ and $xgx^{-1}$ have the same positive exponents, hence the same order (both infinite if there are none). Likewise $(g^{-1})^k = (g^k)^{-1}$, which is $e$ exactly when $g^k$ is, so $g^{-1}$ and $g$ have the same positive exponents.

*Part 3.* For $a, b \in G$, $ba = a^{-1} (ab) a$, which is $xgx^{-1}$ with $g = ab$ and $x = a^{-1}$. By part 2, $|ba| = |ab|$. $\blacksquare$

*Uses.* [[grp.foundations.order-of-element]] (the definition only), `grp.foundations.laws-of-exponents`, `grp.foundations.inverse-of-product`.
*Packaging.* Direct; part 1 by induction on $k \ge 0$, then the negative case.

<!-- unit: kind=proof id=grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism of=grp.foundations.order-of-conjugate check=attacked -->
**Proof B of part 2: conjugation is an isomorphism, and isomorphisms keep orders.**

*Idea.* The map $y \mapsto x y x^{-1}$ is a bijection of $G$ onto itself that respects products. Anything defined from the group operation alone, the order of an element included, is carried across such a map.

Let $f \colon G \to G$ be $f(y) = x y x^{-1}$. It respects products: $f(y) f(z) = x y x^{-1} x z x^{-1} = x yz x^{-1} = f(yz)$. It is a bijection, because $y \mapsto x^{-1} y x$ undoes it on both sides. A bijection of groups that respects products is an *isomorphism* ([[grp.homs.homomorphism]]).

Now let $f \colon G \to H$ be any isomorphism of groups. First, $f(e) f(e) = f(ee) = f(e)$, and cancelling $f(e)$ gives $f(e) = e_H$. Next, $f(y^k) = f(y)^k$ for $k \ge 1$, by induction: $f(y^{k+1}) = f(y^k) f(y) = f(y)^k f(y)$. Since $f$ is injective, for $k \ge 1$

$$y^k = e \iff f(y^k) = f(e) \iff f(y)^k = e_H .$$

So $y$ and $f(y)$ have the same positive exponents and the same order. Applied to conjugation by $x$, this gives $|xgx^{-1}| = |g|$. $\blacksquare$

*Uses.* [[grp.homs.homomorphism]] for the word isomorphism, `grp.foundations.cancellation`. The general statement that an isomorphism keeps orders is `grp.foundations.isomorphism-preserves-orders` in lesson 8.
*Packaging.* Direct; a general lemma, then a special case.

**Comparing the two proofs.** At the level of computation they are the same: the induction $f(y^{k+1}) = f(y^k) f(y)$ of Proof B, with $f$ equal to conjugation, is the induction of Proof A. So by the standard of this library they are one idea in two packagings. Proof B is the one that generalises: it shows at once that every isomorphism keeps orders, which is how orders are used to tell groups apart. Proof A gives more about conjugation itself: the formula $(xgx^{-1})^k = x g^k x^{-1}$ for every integer $k$, which [[grp.foundations.eg-conjugation-relation-and-a-congruence]] needs. Exercise 5 proves $|ab| = |ba|$ by regrouping the product $abab \cdots ab$; that is the same inner cancellation as Proof A, done in one step for the one conjugate $a^{-1}(ab)a$, without induction on $k$.

<!-- unit: kind=proof id=grp.foundations.even-order-has-involution.proof-pair-each-element-with-its-inverse of=grp.foundations.even-order-has-involution check=attacked -->
**Proof A of parts 1 and 3, and of "even order gives an involution": pair each element with its inverse.**

*Idea.* Inversion $g \mapsto g^{-1}$ undoes itself, so it splits $G$ into pairs $\lbrace g, g^{-1} \rbrace$ and single elements; the single elements are the $g$ with $g = g^{-1}$, and there are as many of them, modulo $2$, as there are elements of $G$.

Let $F = \lbrace g \in G : g = g^{-1} \rbrace$, which by [[grp.foundations.involution]] is the set of $g$ with $g^2 = e$; it contains $e$, and $F \setminus \lbrace e \rbrace$ is the set of involutions. For $g \notin F$, the set $\lbrace g, g^{-1} \rbrace$ has two elements, and $g^{-1} \notin F$ because $(g^{-1})^{-1} = g \ne g^{-1}$. Two such sets are equal or disjoint: if $h$ lies in $\lbrace g, g^{-1} \rbrace$, then that set is $\lbrace h, h^{-1} \rbrace$, because $(g^{-1})^{-1} = g$. So $G \setminus F$ is a disjoint union of two-element sets, and $|G \setminus F|$ is even. Hence $|F| = |G| - |G \setminus F|$ has the parity of $|G|$, which is part 1.

If $|G|$ is even, then $|F|$ is even, so the number of involutions, $|F| - 1$, is odd. That is part 3, and an odd number is at least $1$, so $G$ has an involution. $\blacksquare$

*Uses.* [[grp.foundations.involution]], and that $(g^{-1})^{-1} = g$ (`grp.foundations.inverse-of-product`).
*Packaging.* Direct; a count modulo $2$.

<!-- unit: kind=proof id=grp.foundations.even-order-has-involution.proof-pair-x-with-ax of=grp.foundations.even-order-has-involution check=attacked -->
**Proof B of "an involution forces even order": pair $x$ with $ax$.**

*Idea.* If $a$ is an involution, the map $x \mapsto ax$ undoes itself and moves every element, so it splits $G$ into pairs with nothing left over.

Let $a$ be an involution of the finite group $G$ and let $\tau(x) = ax$. Then $\tau(\tau(x)) = a^2 x = x$, since $a^2 = e$. And $\tau(x) \ne x$ for every $x$: if $ax = x$, multiplying on the right by $x^{-1}$ gives $a = e$, but an involution is not $e$. So the sets $\lbrace x, ax \rbrace$ have two elements each, and two of them are equal or disjoint (if $y \in \lbrace x, ax \rbrace$ then the set is $\lbrace y, ay \rbrace$, because $a(ax) = x$). They cover $G$, so $|G|$ is twice the number of these sets, and is even. $\blacksquare$

*Uses.* [[grp.foundations.involution]], `grp.foundations.cancellation`.
*Packaging.* Direct; a partition into pairs.

**Comparing the two proofs.** Both pair off the elements of $G$ with a map that undoes itself; they differ in which map. Inversion has fixed points, namely the solutions of $g^2 = e$, and Proof A reads information off their number; left multiplication by $a$ has none, and Proof B reads off that $|G|$ is even. Neither proof gives the whole theorem alone: Proof A cannot show that a group of odd order has no involution, and Proof B starts from an involution. The sets $\lbrace x, ax \rbrace$ of Proof B are the right cosets of the subgroup $\lbrace e, a \rbrace$, so Proof B is Lagrange's theorem ([[grp.cosets.lagrange]]) for a subgroup of order $2$, proved on the spot. Proof A generalises in another direction: Cauchy's theorem ([[grp.actions.cauchy]]) replaces $2$ by any prime $p$ dividing $|G|$, and its usual proof lets the cyclic group of order $p$ act on the $p$-tuples of elements with product $e$, counting fixed points modulo $p$ as Proof A counts them modulo $2$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.foundations.eg-orders-of-residues-mod-12 check=attacked,script -->
**Example (orders in the residues modulo 12 under addition).** In the group of residues $0, 1, \dots, 11$ under addition modulo $12$ the identity is $0$, and the order of $x$ is the least $m \ge 1$ with $mx \equiv 0 \pmod{12}$. The residue $1$ has order $12$: $m \cdot 1 \equiv 0$ first at $m = 12$. Every residue is a multiple $k \cdot 1$, so [[grp.foundations.order-of-power]] gives the order of $k$ as $12 / \gcd(12, k)$:

| residue | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| order | 1 | 12 | 6 | 4 | 3 | 12 | 2 | 12 | 3 | 4 | 6 | 12 |

For instance $8$ has order $3$: $8, 16 \equiv 4, 24 \equiv 0$. Every order divides $12$; the residues of order $12$ are exactly $1, 5, 7, 11$, those coprime to $12$; and there is exactly one residue of order $2$, namely $6$, as part 3 of [[grp.foundations.even-order-has-involution]] allows (one is odd).

<!-- unit: kind=example id=grp.foundations.eg-quarter-turn-and-shear check=attacked,script -->
**Example (a rotation of finite order and a shear of infinite order).** In $GL_2(\mathbb{R})$ let

$$A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} .$$

*The rotation.* As computed in the pair above, $A, A^2, A^3$ are not $I$ and $A^4 = I$, so $|A| = 4$. Every integer $m$ is $4q + r$ with $0 \le r \le 3$, and $A^m = (A^4)^q A^r = A^r$. So the powers of $A$ are exactly $I, A, A^2, A^3$, four different matrices, as [[grp.foundations.distinct-powers]] says.

*The shear.* We show $B^m = \begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}$ for every integer $m$. For $m = 0$ it is $I$. If it holds for some $m \ge 0$, then

$$B^{m+1} = B^m B = \begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & m + 1 \\ 0 & 1 \end{pmatrix} ,$$

so it holds for all $m \ge 0$. The product of $\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & -m \\ 0 & 1 \end{pmatrix}$ in either order is $I$, so $B^{-m} = (B^m)^{-1} = \begin{pmatrix} 1 & -m \\ 0 & 1 \end{pmatrix}$, which is the formula for $-m$. Hence $B^m \ne I$ for $m \ne 0$: $B$ has infinite order, and its powers are pairwise different.

So $GL_2(\mathbb{R})$ has elements of finite order other than $I$ and elements of infinite order; it is neither a torsion group nor torsion-free.

<!-- unit: kind=example id=grp.foundations.eg-orders-of-units-mod-15 check=attacked,script -->
**Example (orders of the units modulo 15).** The residues modulo $15$ coprime to $15$ are $1, 2, 4, 7, 8, 11, 13, 14$, a group of order $8$ under multiplication ([[grp.zoo.units-mod-n]]). Squaring each modulo $15$:

$$1^2 = 1,\quad 4^2 = 16 \equiv 1,\quad 11^2 = 121 \equiv 1,\quad 14^2 = 196 \equiv 1,$$
$$2^2 = 4,\quad 7^2 = 49 \equiv 4,\quad 8^2 = 64 \equiv 4,\quad 13^2 = 169 \equiv 4 .$$

So $1$ has order $1$, and $4, 11, 14$ have order $2$. Each of $2, 7, 8, 13$ has square $4 \ne 1$ and fourth power $4^2 \equiv 1$; its order divides $4$ by the criterion of [[grp.foundations.order-of-element]] and is not $1$ or $2$, so it is $4$. One element of order $1$, three of order $2$, four of order $4$. No element has order $8$, although the group has $8$ elements: [[grp.foundations.finite-group-is-torsion]] gives only $|g| \le |G|$.

<!-- unit: kind=example id=grp.foundations.eg-zero-one-sequences check=attacked -->
**Example (an infinite group in which every element has order at most 2).** Let $G$ be the set of all infinite sequences $x = (x_1, x_2, x_3, \dots)$ with every $x_i \in \lbrace 0, 1 \rbrace$, and add two sequences term by term modulo $2$: $(x + y)_i = x_i + y_i \bmod 2$. This is a group. Addition is associative because it is associative in each term; the sequence $0$ of all zeros is the identity; and $x + x = 0$ for every $x$, so each element is its own inverse. The group is infinite: for each $n \ge 1$ the sequence with a $1$ in place $n$ and zeros elsewhere is an element, and these are all different. Every $x \ne 0$ satisfies $x + x = 0$ and $1 \cdot x = x \ne 0$, so $x$ has order $2$. So $G$ is an infinite torsion group, and the orders of its elements are even bounded, by $2$.

<!-- unit: kind=example id=grp.foundations.eg-neither-torsion-nor-torsion-free check=attacked -->
**Example (the non-zero reals).** Let $\mathbb{R}^\times$ be the non-zero real numbers under multiplication. Then $-1$ has order $2$, since $(-1)^1 \ne 1$ and $(-1)^2 = 1$. And $2$ has infinite order, since $2^k > 1$ for every $k \ge 1$. In fact the elements of finite order are exactly $1$ and $-1$: if $x^k = 1$ with $k \ge 1$, let $a$ be the absolute value of $x$, a positive real number. The absolute value of a product is the product of the absolute values, so the absolute value of $x^k$ is $a^k$, and $a^k = 1$. If $a > 1$ then $a^k > 1$, and if $a < 1$ then $a^k < 1$ (multiplying an inequality between positive numbers by the positive number $a$ keeps it, so $a^{j+1} > a^j$ or $a^{j+1} < a^j$ at each step). So $a = 1$, and $x = \pm 1$. So $\mathbb{R}^\times$ is neither a torsion group nor torsion-free.

<!-- unit: kind=example id=grp.foundations.eg-conjugation-relation-and-a-congruence check=attacked,script -->
**Example (a relation $aba^{-1} = b^k$ forces a congruence).** Let $a, b \in G$ with $|a| = p$ and $|b| = q$ finite, and suppose $a b a^{-1} = b^k$ for some integer $k$. Here $p$ and $q$ are any positive integers, not necessarily prime, and $k$ may be negative. Then $q$ divides $k^p - 1$.

*Why.* We show $a^i b a^{-i} = b^{k^i}$ for every $i \ge 0$, by induction on $i$. For $i = 0$ both sides are $b$. If it holds for $i$, then

$$a^{i+1} b a^{-(i+1)} = a \,(a^i b a^{-i})\, a^{-1} = a\, b^{k^i} a^{-1} = (a b a^{-1})^{k^i} = (b^k)^{k^i} = b^{k^{i+1}} ,$$

where the third equality is part 1 of [[grp.foundations.order-of-conjugate]] with the integer exponent $k^i$, and the last is a law of exponents. Taking $i = p$ and using $a^p = e$ gives $b = b^{k^p}$, so $b^{k^p - 1} = e$, and the criterion of [[grp.foundations.order-of-element]] gives $q \mid k^p - 1$. Only $a^p = e$ was used, not that $p$ is the least positive exponent of $a$.

*An instance.* Let $a$ and $b$ be the bijections of the residues modulo $7$ given by $a(x) = 2x$ and $b(x) = x + 1$, under composition (applied right to left). Then $a^{-1}(x) = 4x$, because $2 \cdot 4 = 8 \equiv 1$, and

$$a b a^{-1} (x) = 2(4x + 1) = 8x + 2 \equiv x + 2 = b^2(x) .$$

Here $|a| = 3$ (since $2^3 = 8 \equiv 1$ and $2, 4 \not\equiv 1$), $|b| = 7$, $k = 2$, and indeed $7$ divides $2^3 - 1 = 7$.

<!-- unit: kind=false-statement id=grp.foundations.false-order-of-power-is-n-over-k check=attacked,script -->
**False: "if $|g| = n$ then $|g^k| = n/k$."**

*Why it is tempting.* It is right when $k$ is a positive divisor of $n$ ([[grp.foundations.order-of-power]], the divisor case), and the argument for that case reads as though it worked for every $k$.

*Witness.* The residue $1$ in the residues modulo $6$ under addition has order $6$. Its multiple $4 \cdot 1 = 4$ has multiples $4, 8 \equiv 2, 12 \equiv 0$, so it has order $3$, while $6/4$ is not even an integer. The correct value is $6 / \gcd(6, 4) = 3$.

*Where the argument fails.* The tempting argument says that $(g^k)^{n/k} = g^n = e$ and that no smaller positive power of $g^k$ is $e$. The first step needs $n/k$ to be a positive integer. In general, for $k \ge 1$, the positive powers of $g^k$ are $g^k, g^{2k}, \dots$, and by the criterion of [[grp.foundations.order-of-element]] $g^{mk} = e$ exactly when $n$ divides $mk$. So $|g^k|$ is the least $m \ge 1$ with $n \mid mk$, and Proof A of [[grp.foundations.order-of-power]] shows that this least $m$ is $n/\gcd(n, k)$, which is $n/k$ only when $\gcd(n, k) = k$, that is, when $k$ divides $n$. For $k = -1$ the formula $n/k$ would even give a negative number, while $|g^{-1}| = n$; for $k = 0$ it is undefined, while $|g^0| = |e| = 1$.

<!-- unit: kind=false-statement id=grp.foundations.false-kth-power-trivial-means-order-k check=attacked,script -->
**False: "if $g^k = e$ with $k \ge 1$, then $|g| = k$."**

*Why it is tempting.* The order is defined by an equation of the same shape, $g^{|g|} = e$.

*Witness.* In the residues modulo $12$ under addition, $12 \cdot 6 \equiv 0$ but $6$ has order $2$. In any group, $e^k = e$ for every $k$ while $|e| = 1$.

*Where the argument fails.* The order is the *least* positive exponent. An exponent $k$ tells only that $|g|$ is finite and divides $k$, by the criterion of [[grp.foundations.order-of-element]]. To conclude $|g| = k$ one must also know $g^{k/p} \ne e$ for each prime $p$ dividing $k$, since every proper divisor of $k$ divides one of the numbers $k/p$.

<!-- unit: kind=false-statement id=grp.foundations.false-torsion-or-torsion-free check=attacked -->
**False: "every group is either a torsion group or torsion-free."**

*Why it is tempting.* The two words sound like opposites, as "finite" and "infinite" are.

*Witness.* The non-zero reals under multiplication ([[grp.foundations.eg-neither-torsion-nor-torsion-free]]) have the element $-1$ of order $2$ and the element $2$ of infinite order, so they are neither. In the other direction the trivial group is both.

*Where the argument fails.* The two words describe the extremes of one quantity, the set of elements of finite order: it is everything for a torsion group and only $\lbrace e \rbrace$ for a torsion-free group. Nothing forces that set to be one of the two extremes.

<!-- unit: kind=false-statement id=grp.foundations.false-torsion-group-is-finite check=attacked -->
**False: "a group in which every element has finite order is finite."**

*Why it is tempting.* It is the converse of [[grp.foundations.finite-group-is-torsion]], and in the first examples one meets, the torsion groups are the finite ones.

*Witness.* The group of all infinite $0$-$1$ sequences under termwise addition modulo $2$ ([[grp.foundations.eg-zero-one-sequences]]): it is infinite and every element has order $1$ or $2$.

*Where the argument fails.* Finiteness of each order says only that each element has finitely many distinct powers ([[grp.foundations.distinct-powers]]). Infinitely many elements can each have few powers.

<!-- unit: kind=false-statement id=grp.foundations.false-every-element-has-finite-order check=attacked -->
**False: "every element of a group has finite order"** (the hypothesis that $G$ is finite, dropped from [[grp.foundations.finite-group-is-torsion]]).

*Why it is tempting.* In the small groups computed by hand every element has finite order, and the proof did not seem to use much.

*Witness.* The integer $1$ in the integers under addition: $m \cdot 1 = m \ne 0$ for every $m \ge 1$. The shear $B$ of [[grp.foundations.eg-quarter-turn-and-shear]] is another.

*Where the argument fails.* The proof [[grp.foundations.finite-group-is-torsion.proof-two-powers-coincide]] puts $N + 1$ powers into a set of $N$ elements. In an infinite group there are enough places for all the powers to be different, and in the integers they are.

<!-- unit: kind=false-statement id=grp.foundations.false-order-divisible-by-four-gives-order-four check=attacked,script -->
**False: "if $4$ divides $|G|$, then $G$ has an element of order $4$."**

*Why it is tempting.* By [[grp.foundations.even-order-has-involution]], if $2$ divides $|G|$ then $G$ has an element of order $2$; the same pattern with $4$ looks just as plausible.

*Witness.* The four symmetries of a rectangle that is not a square: the identity, the half turn about the centre, and the two reflections in the lines through the midpoints of opposite sides ([[grp.zoo.v4]]). Each of the three non-identity symmetries, done twice, is the identity, so each has order $2$, and there is no element of order $4$ in a group of order $4$.

The same pattern fails for $8$ as well: the units modulo $15$ ([[grp.foundations.eg-orders-of-units-mod-15]]) form a group of order $8$ with no element of order $8$.

*Where the argument fails.* Proof A of the theorem counts the solutions of $g^2 = e$ modulo $2$, using the map $g \mapsto g^{-1}$, whose fixed points are exactly those solutions. Nothing in the argument concerns elements of order $4$. Even an exact count of the solutions of $g^4 = e$ would not help: such a solution has order $1$, $2$ or $4$, and in the symmetries of the rectangle all four elements are solutions, of orders $1, 2, 2, 2$. (Frobenius proved that when $4$ divides $|G|$ the number of solutions of $g^4 = e$ is a multiple of $4$; that is not proved here, and the rectangle shows that it still gives no element of order $4$.) The true generalisation is Cauchy's theorem ([[grp.actions.cauchy]]), and it is about primes: $4$ is not prime.

## Exercises

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) An element $g$ of a group has order $30$. Find the orders of $g^{12}$, $g^{25}$, $g^{7}$, $g^{-18}$ and $g^{30}$.
(b) An element $h$ has order $18$. For which $k$ with $0 \le k \le 17$ does $h^k$ have order $6$? For which does it have order $18$?

<details>
<summary>Solution</summary>

**Answer.** (a) $5$, $6$, $30$, $5$, $1$. (b) Order $6$: $k = 3, 15$. Order $18$: $k = 1, 5, 7, 11, 13, 17$.

(a) By [[grp.foundations.order-of-power]], $|g^k| = 30/\gcd(30, k)$. The greatest common divisors are $\gcd(30, 12) = 6$, $\gcd(30, 25) = 5$, $\gcd(30, 7) = 1$, $\gcd(30, -18) = 6$ and $\gcd(30, 30) = 30$, giving $5, 6, 30, 5, 1$.

(b) $|h^k| = 18/\gcd(18, k)$. This is $6$ exactly when $\gcd(18, k) = 3$: $k$ is a multiple of $3$ but not of $2$ or of $9$, which among $0, \dots, 17$ leaves $3$ and $15$. It is $18$ exactly when $\gcd(18, k) = 1$: $k$ is odd and not a multiple of $3$, which leaves $1, 5, 7, 11, 13, 17$.

**Techniques.** None from the registry. The solution applies the formula for the order of a power and computes greatest common divisors.

**Where else.** The count in (b), six exponents giving order $18$, is $\varphi(18)$, the number of integers between $1$ and $18$ coprime to $18$; it is also the number of generators of a cyclic group of order $18$ (`grp.foundations.generators-of-finite-cyclic` in lesson 9).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? Here $g$ is an element of a group. Give a proof or a witness for each.

(a) If $g^{12} = e$, then $|g| = 12$.
(b) If $g^{12} = e$ and $g^{18} = e$, then $g^6 = e$.
(c) If $g^4 \ne e$ and $g^8 = e$, then $|g| = 8$.
(d) If $g^6 \ne e$ and $g^{12} = e$, then $|g| = 12$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) True. (d) False.

(a) The residue $6$ modulo $12$ under addition satisfies $12 \cdot 6 \equiv 0$ and has order $2$.

(b) $g$ has a positive exponent, so $|g|$ is finite, and by the criterion of [[grp.foundations.order-of-element]] it divides $12$ and $18$, hence divides their greatest common divisor $6$. So $6$ is a multiple of $|g|$, and $g^6 = e$.

(c) $|g|$ divides $8$, so it is $1, 2, 4$ or $8$. Each of $1, 2, 4$ divides $4$, and then $g^4 = e$, which is excluded. So $|g| = 8$.

(d) $|g|$ divides $12$ and does not divide $6$, so it is $4$ or $12$. The value $4$ occurs: the residue $3$ modulo $12$ under addition has $6 \cdot 3 = 18 \equiv 6 \not\equiv 0$ and $12 \cdot 3 \equiv 0$, and its order is $4$.

**Techniques.** None from the registry. Each part applies the divisibility criterion and lists the divisors.

**Where else.** Part (c) is the case $p = 2$ of the test in [[grp.foundations.false-kth-power-trivial-means-order-k]]: to show $|g| = k$, check $g^k = e$ and $g^{k/p} \ne e$ for each prime $p$ dividing $k$. The same test finds the orders in Exercise 3 and Exercise 15.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** Find the order of each unit modulo $16$ and of each unit modulo $20$, under multiplication. Does either group have an element whose powers make up the whole group?

<details>
<summary>Solution</summary>

**Answer.** Modulo $16$: $1$ has order $1$; $7, 9, 15$ have order $2$; $3, 5, 11, 13$ have order $4$. Modulo $20$: $1$ has order $1$; $9, 11, 19$ have order $2$; $3, 7, 13, 17$ have order $4$. Neither group has such an element.

*Modulo 16.* The units are the odd residues $1, 3, 5, 7, 9, 11, 13, 15$. Their squares are $1, 9, 25 \equiv 9, 49 \equiv 1, 81 \equiv 1, 121 \equiv 9, 169 \equiv 9, 225 \equiv 1$. So $7, 9, 15$ have order $2$. Each of $3, 5, 11, 13$ has square $9 \ne 1$ and fourth power $9^2 = 81 \equiv 1$, so its order divides $4$ and is not $1$ or $2$: it is $4$.

*Modulo 20.* The units are $1, 3, 7, 9, 11, 13, 17, 19$. Their squares are $1, 9, 49 \equiv 9, 81 \equiv 1, 121 \equiv 1, 169 \equiv 9, 289 \equiv 9, 361 \equiv 1$, and $9^2 \equiv 1$, so the orders follow as before. (A residue $x$ and $n - x$ have the same square, which halves the work.)

*No element whose powers are everything.* By [[grp.foundations.distinct-powers]] the number of different powers of an element $g$ is $|g|$. For the powers of $g$ to make up a group of $8$ elements, $|g|$ would have to be $8$, and neither group has an element of order $8$. (A group made up of the powers of one element is called *cyclic*; that notion is the subject of lesson 5, [[grp.foundations.cyclic-group]]. So neither group is cyclic.)

Both groups have the same numbers of elements of each order as the units modulo $15$ ([[grp.foundations.eg-orders-of-units-mod-15]]).

**Techniques.** None from the registry. The orders are computed from the definition, and the last question is settled by the count of distinct powers.

**Where else.** A finite group is cyclic exactly when it has an element whose order is the order of the group: `grp.foundations.cyclic-iff-element-of-full-order` in lesson 8. Counting elements of each order is how groups are told apart ([[tech.distinguish-by-an-invariant]]); here it fails to tell these three groups apart, and in fact all three are isomorphic: any two are matched by a bijection that respects products. That is not proved here; the check script confirms it by a search.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.04 form=find-flaw marking=rule level=1 check=attacked,script -->
**Exercise 4.** The following argument claims to show that in a group $G$ with $N$ elements, every element $g$ satisfies $g^k = e$ for some $k$ with $1 \le k \le N - 1$. Exactly one step is wrong. Which, and why? Is the claim true?

> (1) Consider the $N$ elements $g, g^2, \dots, g^N$ of $G$.
> (2) They lie in $G$, which has $N$ elements, so two of them are equal.
> (3) Say $g^i = g^j$ with $1 \le j < i \le N$.
> (4) Multiplying both sides on the right by $g^{-j}$ gives $g^{i-j} = e$.
> (5) Since $1 \le i - j \le N - 1$, we may take $k = i - j$.

<details>
<summary>Solution</summary>

**Answer.** Step (2). The claim is false.

$N$ objects placed in a set of $N$ elements need not have a repetition: they may fill the set exactly once each. The pigeonhole principle needs at least $N + 1$ objects. With $g^0 = e$ added to the list there are $N + 1$ powers, and the argument then works, but it gives $1 \le i - j \le N$, which is [[grp.foundations.finite-group-is-torsion]].

*Witness that the claim is false.* In the residues modulo $N$ under addition, with $N \ge 2$, the multiples $1, 2, \dots, N$ of the residue $1$ are all different, and the least $k \ge 1$ with $k \cdot 1 \equiv 0$ is $k = N$. For $N = 1$ the claim asks for a $k$ with $1 \le k \le 0$, and there is none. Steps (3), (4) and (5) are correct deductions from (2).

**Techniques.** [[tech.pigeonhole-on-powers]].

**Where else.** The same pigeonhole on powers proves that a finite cancellative monoid is a group (`grp.foundations.finite-cancellative-monoid`, lesson 3) and the finite subgroup test (`grp.foundations.finite-subgroup-test`, lesson 5).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.05 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 5.** Supply the missing line in this proof that $|ab| = |ba|$ for all elements $a, b$ of a group.

> Let $k \ge 1$ and suppose $(ab)^k = e$.
> (1) $(ab)^k = a\,(ba)^{k-1}\,b$, because both sides are the product $abab \cdots ab$ of $2k$ factors, bracketed in two ways.
> (2) So $a (ba)^{k-1} b = e$. Multiplying on the left by $a^{-1}$ and on the right by $b^{-1}$ gives $(ba)^{k-1} = a^{-1} b^{-1}$.
> (3) $\underline{\qquad\qquad}$
> So every $k \ge 1$ with $(ab)^k = e$ also has $(ba)^k = e$. Exchanging the letters $a$ and $b$ gives the converse. So $ab$ and $ba$ have the same positive exponents, and the same order.

<details>
<summary>Solution</summary>

**Answer.** One correct line is (3) $(ba)^k = (ba)^{k-1}(ba) = a^{-1} b^{-1} b a = e$.

*Marking rule.* Accept any line that derives $(ba)^k = e$ from line (2) using only the group axioms and the rules for powers (the laws of exponents, cancellation, the rule for the inverse of a product), without assuming that $a$ and $b$ commute and without using $|ab| = |ba|$ or its proof by conjugation. For example, "$(ba)^{-1} = a^{-1} b^{-1} = (ba)^{k-1}$ by the rule for the inverse of a product, so $(ba)^k = e$" is correct. Other correct lines are $(ba)^k = (ba)(ba)^{k-1} = b a a^{-1} b^{-1} = e$, and "multiply the equation of line (2) on the right by $ba$, which gives $(ba)^k = a^{-1} b^{-1} b a = e$". A line that does not reach $(ba)^k = e$, or that uses that $a$ and $b$ commute, is wrong.

In the line given first, the first equality is a law of exponents, the second substitutes line (2), and the third cancels $b^{-1} b$ and then $a^{-1} a$. For $k = 1$ the proof still works: line (1) reads $ab = a e b$ and line (2) reads $e = a^{-1} b^{-1}$.

This proof regroups one product and uses only the associative law and inverses. It is not a new idea: multiplying line (1) on the left by $a^{-1}$ and on the right by $a$ gives $a^{-1} (ab)^k a = (ba)^k$, which is part 1 of [[grp.foundations.order-of-conjugate]] for $x = a^{-1}$ and $g = ab$, and the regrouping is the same inner cancellation as in Proof A there. What it saves is the induction on $k$: the cancellation is done in one step, for this one conjugate. The last sentence of the proof covers infinite orders too, since equal sets of positive exponents are empty together.

**Techniques.** None from the registry. The missing line is a law of exponents followed by a substitution and two cancellations.

**Where else.** The proofs in [[grp.foundations.order-of-conjugate]] reach $|ab| = |ba|$ through $ba = a^{-1}(ab)a$. Regrouping a long product in two ways is also the move in `grp.foundations.generalised-associativity` (lesson 1).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.06 form=prove marking=judged level=2 check=attacked -->
**Exercise 6.** Let $g$ be an element of a group and let $m, n$ be integers, not both $0$, with $g^m = e$ and $g^n = e$. Prove that $g^{\gcd(m, n)} = e$.

<details>
<summary>Solution</summary>

Let $d = \gcd(m, n)$. By Bézout's identity there are integers $u, v$ with $d = um + vn$. By the laws of exponents

$$g^d = g^{um + vn} = (g^m)^u \, (g^n)^v = e^u e^v = e . \qquad \blacksquare$$

*A second route.* One of $m, n$ is not $0$, so $g$ has a positive exponent (any positive one among $m, -m, n, -n$, since $g^{-m} = (g^m)^{-1} = e$ and likewise for $n$), and $|g|$ is finite. By the criterion of [[grp.foundations.order-of-element]], $|g|$ divides $m$ and $n$. Every common divisor $c$ of $m$ and $n$ divides $d$, because $d = um + vn$ by Bézout's identity and $c$ divides both terms. So $|g|$ divides $d$, and $g^d = e$ by the criterion again. Both routes use Bézout's identity; the second also uses the criterion, and so division with remainder.

**Techniques.** [[tech.bezout-on-exponents]].

**Where else.** The same combination of exponents gives Proof B of [[grp.foundations.order-of-power]], and it splits an element of order $mn$, with $m$ and $n$ coprime, into commuting parts of orders $m$ and $n$ (`grp.foundations.coprime-decomposition`, lesson 10).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.07 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 7.** For each number $t$ below, find a group of order $8$ with exactly $t$ involutions, or show that none exists.

(a) $t = 1$. (b) $t = 7$. (c) $t = 2$. (d) $t = 3$. (e) $t = 5$.

<details>
<summary>Solution</summary>

**Answer.** For example: (a) the residues modulo $8$ under addition; (b) the units modulo $24$ under multiplication; (c) none exists; (d) the units modulo $15$; (e) the eight symmetries of a square.

*Marking rule.* For (a), (b), (d) and (e), accept any group of order $8$ with exactly $t$ involutions, with the involutions counted; the groups named here are one choice each. For (c) the answer is that none exists, with the reason.

(a) In the residues modulo $8$, $2x \equiv 0 \pmod 8$ exactly for $x = 0$ and $x = 4$, so $4$ is the only involution.

(b) The units modulo $24$ are $1, 5, 7, 11, 13, 17, 19, 23$, eight of them. Their squares $25, 49, 121, 169, 289, 361, 529$ are each $1$ more than a multiple of $24$ ($24, 48, 120, 168, 288, 360, 528$), so the seven units other than $1$ are involutions.

(c) By part 3 of [[grp.foundations.even-order-has-involution]], a group of even order has an odd number of involutions, and $2$ is even.

(d) [[grp.foundations.eg-orders-of-units-mod-15]] found exactly three elements of order $2$: $4, 11, 14$.

(e) The symmetries of a square ([[grp.zoo.d4]]) are the four rotations by multiples of a quarter turn and four reflections. Each reflection, done twice, is the identity, and so is the half turn; the quarter turns have order $4$. So there are exactly five involutions.

The quaternion group [[grp.zoo.q8]] is another answer to (a): its only involution is $-1$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The number of involutions is an invariant used to tell the groups of order $8$ apart in [[grp.classification.order-8]]: it is $1$, $3$, $5$, $7$ for the residues modulo $8$, the units modulo $15$, the symmetries of a square and the units modulo $24$, and $1$ for the quaternion group, which is then told apart from the residues modulo $8$ because it has no element of order $8$.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.08 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 8.** Let $a$ be an element of a group with $|a| = rs$, where $r$ and $s$ are positive integers.

(a) Prove that $|a^r| = s$.
(b) The statement is often given with the hypothesis $\gcd(r, s) = 1$. Does your proof use it?
(c) Suppose $|a| = 12$. Find, for each positive divisor $d$ of $12$, a power of $a$ of order $d$.

<details>
<summary>Solution</summary>

(a) For $0 < m < s$ we have $0 < rm < rs$, so $(a^r)^m = a^{rm} \ne e$, because $rs$ is the least positive exponent of $a$. And $(a^r)^s = a^{rs} = e$. So the least positive exponent of $a^r$ is $s$. $\blacksquare$

(b) No. The proof uses only that $rs$ is the least positive exponent of $a$ and that $r \ge 1$. The hypothesis $\gcd(r, s) = 1$ is not needed, and the statement holds as written: for example $|a| = 4 = 2 \cdot 2$ gives $|a^2| = 2$. The formula of [[grp.foundations.order-of-power]] agrees: $\gcd(rs, r) = r$, so $|a^r| = rs/r = s$. Where coprimality matters is a different statement: when $\gcd(r, s) = 1$, the element $a$ is a product of commuting powers of orders $r$ and $s$, and this fails for $|a| = 4$, $r = s = 2$ (lesson 10, `grp.foundations.coprime-decomposition`).

(c) By (a) with $r = 12/d$ and $s = d$, the power $a^{12/d}$ has order $d$: $a^{12} = e$ has order $1$, $a^6$ order $2$, $a^4$ order $3$, $a^3$ order $4$, $a^2$ order $6$, and $a$ order $12$.

**Techniques.** [[tech.ask-what-the-proof-used]].

**Where else.** Part (c) shows that a cyclic group of order $n$ has an element of every order dividing $n$, the existence half of [[grp.foundations.subgroups-of-cyclic]]. Asking which hypothesis a proof used is the move behind the remark after [[grp.foundations.eg-conjugation-relation-and-a-congruence]] that only $a^p = e$ is needed.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.09 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 9.** The lines below, put in the right order, prove that in a finite group $G$ the number of elements $x$ with $x^3 = e$ is odd. Two lines do not belong. Give the order and name the two lines that do not belong.

- **A.** So the solutions other than $e$ fall into disjoint sets $\lbrace x, x^{-1} \rbrace$ of two elements each, and their number is even.
- **B.** If $x$ is a solution, then $(x^{-1})^3 = (x^3)^{-1} = e$, so $x^{-1}$ is a solution too.
- **C.** Let $S$ be the set of $x \in G$ with $x^3 = e$. It contains $e$.
- **D.** The two solutions $x$ and $x^{-1}$ of line B are different unless $x = e$: if $x = x^{-1}$ then $x^2 = e$, and then $x = x^3 x^{-2} = e$.
- **E.** Adding the solution $e$, the number of elements of $S$ is odd.
- **F.** By Lagrange's theorem the number of elements of $S$ divides $|G|$.
- **G.** Since $x^3 = e$, every element of $S$ has order $3$.

<details>
<summary>Solution</summary>

**Answer.** C, B, D, A, E. Lines F and G do not belong.

C introduces $S$. B shows that inversion maps $S$ to $S$, and D, which refers to the two solutions of line B, shows that it fixes only $e$. A needs both: inversion pairs off the solutions other than $e$ (two sets $\lbrace x, x^{-1} \rbrace$ meet only if they are equal, since the set is determined by any one of its elements). E adds back $e$.

Line F is false: $S$ need not be a subgroup, and in $S_4$ the solutions of $x^3 = e$ are the identity and the eight $3$-cycles, $9$ elements, and $9$ does not divide $24$. Line G is false: $e$ is in $S$ and has order $1$.

**Techniques.** [[tech.pair-off-with-an-involution]].

**Where else.** Proof A of [[grp.foundations.even-order-has-involution]] is the same pairing for $x^2 = e$, where inversion has more fixed points. Exercise 12 pairs elements of a given order the same way. For a prime $p$, the number of solutions of $x^p = e$ in a finite group whose order $p$ divides is a multiple of $p$ (the proof of [[grp.actions.cauchy]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.10 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 10.** True or false? Give a proof or a witness for each.

(a) Some group has elements $a, b$ with $|a| = 3$, $|b| = 7$ and $a b a^{-1} = b^3$.
(b) Some group has elements $a, b$ with $|a| = 3$, $|b| = 7$ and $a b a^{-1} = b^4$.
(c) Some group has elements $a, b$ with $|a| = 2$, $|b| = 5$ and $a b a^{-1} = b^2$.

<details>
<summary>Solution</summary>

**Answer.** (a) False. (b) True. (c) False.

By [[grp.foundations.eg-conjugation-relation-and-a-congruence]], a relation $a b a^{-1} = b^k$ with $|a| = p$ and $|b| = q$ forces $q \mid k^p - 1$.

(a) $3^3 - 1 = 26$, which is not a multiple of $7$. So no such group exists.

(b) $4^3 - 1 = 63 = 9 \cdot 7$, so the congruence allows it, and a witness exists. Take the bijections of the residues modulo $7$ given by $a(x) = 4x$ and $b(x) = x + 1$, under composition. Since $4 \cdot 2 = 8 \equiv 1$, $a^{-1}(x) = 2x$, and

$$a b a^{-1}(x) = 4(2x + 1) = 8x + 4 \equiv x + 4 = b^4(x) .$$

$a^m(x) = 4^m x$, and $4 \not\equiv 1$, $4^2 = 16 \equiv 2 \not\equiv 1$, $4^3 = 64 \equiv 1$, so $|a| = 3$. $b^m(x) = x + m$, so $b^m$ is the identity exactly when $7 \mid m$, and $|b| = 7$.

(c) $2^2 - 1 = 3$, which is not a multiple of $5$. So no such group exists. (With $b^4 = b^{-1}$ in place of $b^2$ it would be allowed, $4^2 - 1 = 15$, and the symmetries of a regular pentagon give a witness.)

**Techniques.** [[tech.realise-inside-a-concrete-group]].

**Where else.** Maps $x \mapsto ux + v$ modulo a prime are the standard concrete home of groups with a relation $a b a^{-1} = b^k$: see [[grp.zoo.f20]] and [[grp.zoo.c7-c3]]. The congruence is the first step in listing such groups, in [[tech.take-an-outside-element-and-find-its-relations]] and [[grp.sylow.order-pq]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $G$ be a group, finite or not, with exactly one involution $t$. Prove that $t$ commutes with every element of $G$.

<details>
<summary>Solution</summary>

Let $x \in G$. By [[grp.foundations.order-of-conjugate]], $|x t x^{-1}| = |t| = 2$, so $x t x^{-1}$ is an involution. The only involution is $t$, so $x t x^{-1} = t$, and multiplying on the right by $x$ gives $xt = tx$. So $t$ lies in the centre of $G$ ([[grp.cosets.centre]]). $\blacksquare$

The same argument shows more: if $G$ has exactly one element of some order $d$, that element commutes with everything. Examples of a unique involution: $-1$ in the non-zero reals under multiplication, $-1$ in the quaternion group [[grp.zoo.q8]], and the residue $n/2$ modulo an even $n$ under addition.

**Techniques.** [[tech.transport-structure-along-an-isomorphism]].

**Where else.** The same move shows that a subgroup which is the only one of its order is normal ([[tech.show-normal-by-uniqueness]], [[grp.sylow.normal-iff-unique]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $G$ be a finite group and let $d \ge 3$ be an integer. Prove that the number of elements of $G$ of order $d$ is even. Is the same true for $d = 2$?

<details>
<summary>Solution</summary>

Let $T_d$ be the set of elements of order $d$. If $g \in T_d$ then $g^{-1} \in T_d$, because $|g^{-1}| = |g|$ ([[grp.foundations.order-of-conjugate]]). And $g \ne g^{-1}$: otherwise $g^2 = e$ and $|g|$ would divide $2$, but $d \ge 3$. Two sets $\lbrace g, g^{-1} \rbrace$ are equal or disjoint, since the set is determined by any one of its elements. So $T_d$ is a disjoint union of two-element sets, and $|T_d|$ is even. $\blacksquare$

For $d = 2$ it fails. The residues modulo $2$ under addition have exactly one involution, the residue $1$, since $1 + 1 \equiv 0$; so do the residues modulo $4$, with the residue $2$. And it fails in a very definite way: by [[grp.foundations.even-order-has-involution]] the number of involutions of a finite group is $0$ when the order is odd and odd when the order is even, so it is never a positive even number.

**Techniques.** [[tech.pair-off-with-an-involution]].

**Where else.** More is true: the number of elements of order $d$ is a multiple of $\varphi(d)$, the number of integers between $1$ and $d$ coprime to $d$, which is even for $d \ge 3$ ([[tech.count-elements-by-order]], and `grp.foundations.elements-of-each-order` in lesson 9). Exercise 9 is the same pairing.

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.13 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 13.** (a) Find an infinite group in which every element has finite order and, for every positive integer $n$, some element has order $n$.
(b) For each positive integer $n$, find an infinite group with exactly $n$ elements of finite order.

<details>
<summary>Solution</summary>

**Answer.** (a) The complex roots of unity under multiplication. (b) The complex numbers $\zeta^j 2^k$, with $\zeta = e^{2\pi i/n}$, $0 \le j < n$ and $k \in \mathbb{Z}$, under multiplication.

(a) Let $U$ be the set of complex numbers $z$ with $z^m = 1$ for some $m \ge 1$. It contains $1$. If $z^m = 1$ and $w^l = 1$ then $(zw)^{ml} = (z^m)^l (w^l)^m = 1$, because complex multiplication is commutative, and $(z^{-1})^m = (z^m)^{-1} = 1$. So $U$ is closed under products and inverses, and with the associativity of complex multiplication it is a group. Every element has finite order by the definition of $U$. For $n \ge 1$ let $\zeta_n = e^{2\pi i/n}$. Then $\zeta_n^m = e^{2\pi i m/n}$, which is $1$ exactly when $m/n$ is an integer, so $|\zeta_n| = n$. Elements of different orders are different, so the $\zeta_n$ are infinitely many different elements, and $U$ is infinite.

(b) Fix $n$, let $\zeta = e^{2\pi i/n}$, and let $H$ be the set of numbers $\zeta^j 2^k$ with $0 \le j < n$ and $k \in \mathbb{Z}$. The modulus of $\zeta^j 2^k$ is $2^k$, so the pair $(j, k)$ is determined by the number: $k$ by the modulus, then $\zeta^j$, and the $\zeta^j$ with $0 \le j < n$ are different because $\zeta$ has order $n$ ([[grp.foundations.distinct-powers]]). The product $\zeta^j 2^k \cdot \zeta^{j'} 2^{k'} = \zeta^{j + j'} 2^{k + k'}$ lies in $H$ after reducing $j + j'$ modulo $n$ (since $\zeta^n = 1$), the inverse of $\zeta^j 2^k$ is $\zeta^{n - j} 2^{-k}$ (read $\zeta^0$ when $j = 0$), and $1 = \zeta^0 2^0$. So $H$ is a group, and it is infinite. If $k \ne 0$, then for every $m \ge 1$ the power $(\zeta^j 2^k)^m = \zeta^{jm} 2^{km}$ has modulus $2^{km} \ne 1$, since $km \ne 0$; so no positive power is $1$, and $\zeta^j 2^k$ has infinite order. If $k = 0$, $(\zeta^j)^n = 1$. So the elements of finite order are exactly the $n$ numbers $\zeta^j$.

For $n = 1$, $H$ is the set of powers of $2$, a copy of the integers: torsion-free. For $n = 2$, $H$ is the set of $\pm 2^k$, and its two elements of finite order are $\pm 1$, as in the non-zero reals.

**Techniques.** [[tech.test-against-infinite-groups]].

**Where else.** The group in (a) is a copy of the rationals modulo the integers, [[grp.zoo.q-and-q-mod-z]], through $r \mapsto e^{2\pi i r}$. In a finite group the orders are bounded by $|G|$ ([[grp.foundations.finite-group-is-torsion]]); part (a) shows that a torsion group can have unbounded orders, and then the group has no exponent of a group; this gap between being a torsion group and having a finite exponent of a group is studied in lesson 10 (`grp.foundations.degrees-of-finiteness`). The elements of finite order in the group of (b) form a subgroup; in an abelian group they always do ([[grp.abelian.torsion-subgroup]]).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $G$ be a finite group. Prove that $|G|$ is odd if and only if the map $s \colon G \to G$, $s(x) = x^2$, is a bijection.

<details>
<summary>Solution</summary>

*If $s$ is a bijection, $|G|$ is odd.* Suppose $|G|$ were even. By [[grp.foundations.even-order-has-involution]] there is an involution $t$, and then $s(t) = t^2 = e = s(e)$ with $t \ne e$, so $s$ is not injective. Hence if $s$ is a bijection, $|G|$ is odd.

*If $|G|$ is odd, $s$ is a bijection.* By [[grp.foundations.even-order-has-involution]], $G$ has no involution. Let $x \in G$; its order $m$ is finite by [[grp.foundations.finite-group-is-torsion]]. If $m$ were even, then by [[grp.foundations.order-of-power]] the element $x^{m/2}$ would have order $m / \gcd(m, m/2) = m/(m/2) = 2$, an involution. So $m$ is odd. Then $m + 1$ is even and

$$x = x^{m+1} = (x^2)^{(m+1)/2} . \qquad (\ast)$$

Moreover $|x^2| = m/\gcd(m, 2) = m$, so $m = |s(x)|$. Now suppose $s(x) = s(y) = z$. Both $x$ and $y$ have order $|z|$, by what was just shown, so $(\ast)$ gives $x = z^{(|z| + 1)/2} = y$. So $s$ is injective. An injective map from a finite set to itself is a bijection, since its image has as many elements as the set. $\blacksquare$

The proof also names the inverse map: the unique square root of $z$ is $z^{(|z| + 1)/2}$. In $S_3$, of even order $6$, both $e$ and the transposition $(1\,2)$ square to $e$, so $s$ is not injective.

**Techniques.** [[tech.bezout-on-exponents]], [[tech.compare-sizes-to-force-equality]].

**Where else.** In a group whose exponent of a group is $m$, the map $x \mapsto x^n$ with $\gcd(n, m) = 1$ is a bijection by the same move (`grp.foundations.unique-roots`, lesson 10). Injective self-maps of finite sets being bijective is also the proof that a finite cancellative monoid is a group (`grp.foundations.finite-cancellative-monoid`, lesson 3).

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.15 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 15.** For a prime $p$, the residues $1, 2, \dots, p - 1$ form a group under multiplication modulo $p$.

(a) For $p = 5, 7, 11, 13$, find the order of every element and count the elements of each order.
(b) State a conjecture about the counts.
(c) Prove as much of it as you can. You may use that a polynomial of degree $d \ge 1$ with coefficients in the residues modulo $p$ has at most $d$ roots there, because these residues form a field.
(d) Does the conjecture hold for the units modulo $15$?

<details>
<summary>Solution</summary>

(a) Writing "$d$: elements" for the elements of order $d$:

- $p = 5$. $1$: $1$. $2$: $4$. $4$: $2, 3$.
- $p = 7$. $1$: $1$. $2$: $6$. $3$: $2, 4$. $6$: $3, 5$.
- $p = 11$. $1$: $1$. $2$: $10$. $5$: $3, 4, 5, 9$. $10$: $2, 6, 7, 8$.
- $p = 13$. $1$: $1$. $2$: $12$. $3$: $3, 9$. $4$: $5, 8$. $6$: $4, 10$. $12$: $2, 6, 7, 11$.

Each order was found by the test of Exercise 2: for instance modulo $13$, $4^2 = 16 \equiv 3$, $4^3 \equiv 12$, $4^6 \equiv 1$, so $|4|$ divides $6$ and is neither $2$ nor $3$.

(b) Counting, the number of elements of order $d$ is $1, 1, 2, 2, 2, 4$ for $d = 1, 2, 3, 4, 6, 12$ when $p = 13$, and similarly in the other rows. *Conjecture:* every order divides $p - 1$, and for each positive divisor $d$ of $p - 1$ there are exactly $\varphi(d)$ elements of order $d$, where $\varphi(d)$ counts the integers between $1$ and $d$ coprime to $d$. In particular some element has order $p - 1$: the group is cyclic.

(c) *The count is $0$ or $\varphi(d)$.* Suppose some $g$ has order $d$. Its powers $g^0, \dots, g^{d-1}$ are $d$ different residues ([[grp.foundations.distinct-powers]]), and each is a root of $x^d - 1$, since $(g^j)^d = (g^d)^j = 1$. The polynomial $x^d - 1$ has at most $d$ roots, so its roots are exactly these powers. Every element of order $d$ is a root, so it is one of the $g^j$. By [[grp.foundations.order-of-power]], $|g^j| = d / \gcd(d, j)$, which is $d$ exactly when $\gcd(d, j) = 1$. So there are exactly $\varphi(d)$ elements of order $d$.

*The rest.* To know that every $d$ dividing $p - 1$ occurs, two further facts are needed: every order divides $p - 1$ (Fermat's little theorem, from Lagrange's theorem [[grp.cosets.lagrange]], or by multiplying all the elements together, as lesson 11 does for abelian groups), and $\sum_{d \mid n} \varphi(d) = n$ ([[grp.foundations.totient-sum]]). Then, writing $N(d)$ for the number of elements of order $d$, $p - 1 = \sum_{d \mid p - 1} N(d) \le \sum_{d \mid p-1} \varphi(d) = p - 1$, so every $N(d)$ equals $\varphi(d)$. This is `grp.foundations.units-mod-p-cyclic` in lesson 11, a case of [[grp.foundations.cyclic-by-counting]].

(d) No. The units modulo $15$ have three elements of order $2$ ([[grp.foundations.eg-orders-of-units-mod-15]]), not $\varphi(2) = 1$, and none of order $8$. The step of (c) that fails is the bound on roots: modulo $15$ the polynomial $x^2 - 1$ has the four roots $1, 4, 11, 14$, because the residues modulo $15$ do not form a field.

*What else a reader might find.* An element of order $p - 1$ is called a primitive root modulo $p$; the smallest are $2, 3, 2, 2$ for $p = 5, 7, 11, 13$. For every odd prime $p$ the only involution is $-1$: an involution is a root of $x^2 - 1$, which has at most the two roots $1$ and $-1$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.count-elements-by-order]].

**Where else.** The same count proves that every finite subgroup of the multiplicative group of a field is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]) and is the main step of [[grp.foundations.cyclic-by-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.foundations.order-of-element.16 form=prove marking=judged level=4 check=attacked -->
**Exercise 16.** Let $G$ be a group of order $2m$ with $m$ odd. Prove that $G$ has a subgroup of order $m$.

<details>
<summary>Solution</summary>

*An involution.* $|G|$ is even, so $G$ has an involution $t$, by [[grp.foundations.even-order-has-involution]].

*$G$ as permutations of itself.* For $g \in G$ let $\lambda_g \colon G \to G$ be $\lambda_g(x) = gx$. Each $\lambda_g$ is a permutation of the set $G$, and $\lambda_{gh} = \lambda_g \circ \lambda_h$, since $(gh)x = g(hx)$ ([[grp.permutations.cayley]]). Number the elements of $G$ from $1$ to $2m$, so that each $\lambda_g$ becomes an element of $S_{2m}$.

*$\lambda_t$ is odd.* $\lambda_t(\lambda_t(x)) = t^2 x = x$, and $\lambda_t(x) = tx \ne x$ because $t \ne e$. So, as in Proof B of [[grp.foundations.even-order-has-involution]], $G$ splits into the $m$ disjoint pairs $\lbrace x, tx \rbrace$, and $\lambda_t$ swaps the two elements of each pair. So $\lambda_t$ is a product of $m$ disjoint transpositions. The sign is a homomorphism from $S_{2m}$ to the group with elements $1$ and $-1$ under multiplication, and a transposition has sign $-1$ ([[grp.permutations.sign]]); so $\lambda_t$ has sign $(-1)^m = -1$, because $m$ is odd.

*The subgroup.* Let $\varepsilon(g)$ be the sign of $\lambda_g$. Then $\varepsilon(gh) = \varepsilon(g) \varepsilon(h)$, as the composite of two maps that respect products. Let $K = \lbrace g \in G : \varepsilon(g) = 1 \rbrace$. It contains $e$ (since $\lambda_e$ is the identity permutation), it is closed under products, and it is closed under inverses because $\varepsilon(g^{-1}) \varepsilon(g) = \varepsilon(e) = 1$. So $K$ is a subgroup of $G$. For every $g \in G$, either $\varepsilon(g) = 1$ and $g \in K$, or $\varepsilon(g) = -1$, and then $\varepsilon(tg) = (-1)(-1) = 1$, so $tg \in K$ and $g = t(tg) \in tK$. So $G = K \cup tK$. These two sets are disjoint, since $\varepsilon$ is $1$ on $K$ and $-1$ on $tK$, and $x \mapsto tx$ is a bijection from $K$ to $tK$. So $|K| = |tK| = m$. $\blacksquare$

For $m = 3$ this gives the subgroup of rotations in $S_3$; for the symmetries of a regular $m$-gon with $m$ odd, the rotations. The hypothesis that $m$ is odd is needed. The alternating group $A_4$ has order $12 = 2 \cdot 6$ and no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]); there each $\lambda_t$ is a product of six transpositions, which is even, and the argument gives nothing.

**Techniques.** [[tech.act-on-itself-by-translation]], [[tech.pair-off-with-an-involution]].

**Where else.** The subgroup $K$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). A refinement of the same argument shows that a finite group whose Sylow $2$-subgroups are cyclic has a normal subgroup of odd order with a $2$-group as quotient, a case of [[grp.extensions.burnside-normal-complement]]. Letting the group act on itself to get permutations is the proof of [[grp.permutations.cayley]].

</details>

## Techniques in this lesson

**[[tech.take-least-exponent-and-divide]]: take the least positive exponent and divide by it.** Divide an arbitrary exponent by the least positive one; the remainder is an exponent smaller than the least, so it is $0$. Used here in [[grp.foundations.order-of-element.proof-divide-by-the-least-exponent]]. The criterion it proves is used by the proof of [[grp.foundations.distinct-powers]], by Proof A of [[grp.foundations.order-of-power]], and by many of the examples and exercises; the proofs that every element of a finite group has finite order, that conjugates have equal orders and that groups of even order have involutions, and Proof B of the formula for $|g^k|$, do without it. Where else: the subgroups of the integers (`grp.foundations.subgroups-of-z`, lesson 5), the subgroups of a cyclic group ([[grp.foundations.subgroups-of-cyclic]]), and the classification of cyclic groups ([[grp.foundations.cyclic-classification]]).

**[[tech.pigeonhole-on-powers]]: list the powers in a finite set.** Used here in [[grp.foundations.finite-group-is-torsion.proof-two-powers-coincide]] and in Exercise 4, where the flaw is a pigeonhole with one object too few. Where else: the finite subgroup test (`grp.foundations.finite-subgroup-test`, lesson 5) and finite cancellative monoids (`grp.foundations.finite-cancellative-monoid`, lesson 3).

**[[tech.bezout-on-exponents]]: combine two exponents by Bézout's identity.** Used here in Step 3 of [[grp.foundations.order-of-power.proof-divisor-case-then-bezout]], in Exercise 6 ($g^{\gcd(m,n)} = (g^m)^u (g^n)^v$) and in Exercise 14 ($x = (x^2)^{(m+1)/2}$ when $|x| = m$ is odd, so that $x$ is a power of its own square). Where else: [[grp.foundations.commuting-coprime-orders]], the Chinese remainder theorem for groups ([[grp.products.crt]]) and the primary decomposition ([[grp.abelian.primary-decomposition]]).

**[[tech.pair-off-with-an-involution]]: pair elements by a map that undoes itself.** Used here in both proofs of [[grp.foundations.even-order-has-involution]] (inversion; left multiplication by an involution), in Exercises 9 and 12 (inversion on the solutions of $x^3 = e$ and on the elements of order $d$), and in Exercise 16 (left multiplication by $t$, read as a product of transpositions). Where else: [[grp.actions.cauchy]], [[grp.actions.fixed-point-congruence]], and the product of all the units modulo a prime (Wilson's theorem), from [[grp.zoo.units-mod-n]].

**[[tech.transport-structure-along-an-isomorphism]]: carry a property across conjugation.** Used here in [[grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism]] and in Exercise 11 (a conjugate of the only involution is an involution, hence equal to it). Where else: [[grp.actions.stabilisers-conjugate]], [[grp.permutations.conjugacy-is-cycle-type]], [[grp.homs.characteristic-subgroup]].

**[[tech.test-against-infinite-groups]]: see whether a statement about finite groups survives in infinite ones.** Used here in the false statements [[grp.foundations.false-torsion-group-is-finite]] and [[grp.foundations.false-every-element-has-finite-order]], and in Exercise 13 (unbounded orders in a torsion group). Where else: [[grp.zoo.q-and-q-mod-z]], [[grp.zoo.infinite-dihedral]].

**[[tech.ask-what-the-proof-used]]: mark where each hypothesis is used.** Used here in Exercise 8, where the coprimality hypothesis turns out to be unused, and in the remark that [[grp.foundations.eg-conjugation-relation-and-a-congruence]] needs only $a^p = e$. Where else: [[grp.actions.orbit-stabiliser]], [[grp.actions.fixed-point-congruence]].

**[[tech.search-the-small-groups-first]]: try the standard small groups.** Used here in Exercise 7, where the cyclic group, the units modulo $15$ and $24$, and the symmetries of a square supply the examples. Where else: [[grp.zoo.counterexamples]], [[grp.zoo.q8]].

**[[tech.realise-inside-a-concrete-group]]: model the group by maps $x \mapsto ux + v$.** Used here in Exercise 10(b), and in the instance in [[grp.foundations.eg-conjugation-relation-and-a-congruence]]. Where else: [[grp.zoo.f20]], [[grp.zoo.dn]].

**[[tech.compare-sizes-to-force-equality]]: an injective map of a finite set to itself is onto.** Used here in Exercise 14. Where else: `grp.foundations.finite-cancellative-monoid` (lesson 3), [[grp.cosets.lagrange]].

**[[tech.tabulate-and-guess]] and [[tech.count-elements-by-order]].** Used together in Exercise 15: tabulate the orders in the units modulo small primes, guess that each order $d$ occurs $\varphi(d)$ times, and prove the count once one element of order $d$ is known. Where else: [[grp.foundations.totient-sum]], [[grp.foundations.cyclic-by-counting]].

**[[tech.act-on-itself-by-translation]]: let the group permute its own elements.** Used here in Exercise 16, to turn an involution into a product of transpositions whose sign can be read. Where else: [[grp.permutations.cayley]], [[grp.sylow.existence]].

Exercises 1, 2, 3 and 5 use none of these techniques; each says so in its solution, with what it does in their place.

## Connections

- **What the lesson uses.** The statements and their proofs use only the group axioms and the rules for integer powers from lessons 1 to 3 of this cluster (`grp.foundations.laws-of-exponents`, `grp.foundations.cancellation`, `grp.foundations.inverse-of-product`), together with division with remainder and Bézout's identity from arithmetic; Proof B of [[grp.foundations.order-of-conjugate]] also borrows the word isomorphism from [[grp.homs.homomorphism]] and checks on the spot what it needs. The examples and exercises also use the groups and results listed under `assumes` in the front matter (the units modulo $n$, the symmetries of a rectangle and of a square, the quaternion group, the centre, Cayley's theorem and the sign of a permutation), and three inputs from outside group theory: the real and complex numbers with complex exponentials (the examples on matrices and on the non-zero reals, Exercise 13), and the bound on the number of roots of a polynomial over the residues modulo a prime (Exercise 15). Lagrange's theorem is not used in any proof; Exercise 15 mentions it for one step it does not prove.
- **What uses it.** The order of an element is the main invariant of everything that follows in the cluster. The divisibility criterion is the reason the powers of $g$ form a copy of the residues modulo $|g|$ (`grp.foundations.cyclic-subgroup` in lesson 5, [[grp.foundations.cyclic-classification]]). Proof B of the formula for $|g^k|$ shows that $g^k$ and $g^{\gcd(n,k)}$ have the same powers, which is why a cyclic group of order $n$ has exactly one subgroup of each order dividing $n$ ([[grp.foundations.subgroups-of-cyclic]]). The count of elements of order $d$ among the powers of one element, Exercise 15, is the main step of [[grp.foundations.cyclic-by-counting]].
- **What generalises it.** Cauchy's theorem ([[grp.actions.cauchy]]) generalises the direction "even order gives an involution" of [[grp.foundations.even-order-has-involution]] from the prime $2$ to every prime dividing $|G|$, and its usual proof extends the pairing of Proof A. Proof B is Lagrange's theorem ([[grp.cosets.lagrange]]) for the subgroup $\lbrace e, a \rbrace$: the pairs $\lbrace x, ax \rbrace$ are its right cosets.
- **What it is the same idea as.** That conjugate elements have the same order is the same move as [[grp.actions.stabilisers-conjugate]]: conjugation by an element is an isomorphism of the group to itself, and whatever is defined from the operation is carried across it.
- **What it is easily confused with.** An exponent of $g$ with the order of $g$; $|g^k| = n/\gcd(n, k)$ with $n/k$; "torsion" and "torsion-free" with a pair of complementary properties; "every element has finite order" with "finite"; "$2$ divides $|G|$ gives an element of order $2$" with the same claim for $4$. Each has a false statement above with a witness.

## Check record

**Independent mathematics review, 10 December 2026.** Re-derived the arguments and checked finite examples in SageMath, including the residue-order tables and the matrix power calculations. No mathematical corrections were needed.

**State.** Written on 4 December 2026. Attacked twice on 4 December 2026. The first attack: a second agent, given only the lesson file, read the whole lesson, recomputed its concrete numbers in Python (all agreed), and raised the fifteen objections below; all fifteen were resolved by a fix to the text. The second attack: another agent examined the units changed in answer to the first (the definition `grp.foundations.order-of-element`, both proofs of `grp.foundations.order-of-power`, `grp.foundations.eg-neither-torsion-nor-torsion-free`, the false statements on $n/k$ and on order $4$, and Exercises 1, 3, 5, 6, 7, 12 and 13), recomputed their numbers in Python (all agreed), confirmed that the first-attack fixes it checked hold, and raised twelve objections, numbered 16 to 27 below; all twelve were resolved by a fix to the text. In all, 27 objections, none open, and no unit is disputed. Every unit is marked `attacked`; units whose concrete claims the script asserts are also marked `script`. Nothing here has been read by a mathematician. The units changed in answer to the second attack (those named in objections 16 to 27, and the comparison after Proof B of [[grp.foundations.order-of-conjugate]] and the Where else note of Exercise 14) have not been re-attacked.

**Script.** `checks/order_of_element.py` asserts the concrete claims of the pair (the powers of $3$ modulo $7$ and of the quarter-turn matrix); of the examples on the residues modulo $12$, the quarter turn and the shear (the shear's powers for $-20 \le m \le 20$), the units modulo $15$, and the affine instance of the conjugation relation; of the witnesses to the false statements on $n/k$ (with the values for $k = 0$ and $k = -1$, and, for $1 \le n, k < 40$, that the least $m \ge 1$ with $n \mid mk$ is $n/\gcd(n, k)$ and equals $n/k$ only when $k$ divides $n$), on $g^k = e$, and on order $4$ (the four symmetries of a rectangle as permutations of its corners, all four solving $g^4 = e$, and the eight units modulo $15$ with no element of order $8$); and the answers to Exercises 1, 2, 3 (with a search confirming that the units modulo $15$, $16$ and $20$ form isomorphic groups), 4 (for $N \le 12$), 7, 8(c), 9 (the count of $9$ solutions in $S_4$), 10, 13 (part (a) for denominators below $40$, part (b) for $n \le 8$ and $-3 \le k \le 3$) and 15 (and the conjectured counts for the primes from $17$ to $37$). It also tests, as instances only, which do not earn the mark `script`: the formula of [[grp.foundations.order-of-power]] for every $n \le 60$ and every $k$ with $-60 \le k \le 60$, in the residues modulo $n$; the parity statements of [[grp.foundations.even-order-has-involution]], the claims of Exercises 9, 12 and 14, and the Frobenius remark under [[grp.foundations.false-order-divisible-by-four-gives-order-four]] in the residues modulo $n$ for $n \le 30$, the units modulo $n$ for $n \le 40$, and $S_3$, $S_4$, $D_5$ and $Q_8$; the witnesses for $d = 2$ in Exercise 12 (the residues modulo $2$ and modulo $4$); $|ab| = |ba|$ for all pairs in $S_4$; and the sign of $\lambda_t$ in Exercise 16 for $S_3$, $D_5$ and the residues modulo $6$ and $10$, with the evenness of every $\lambda_t$ in $A_4$.

**Objections from the first attack.**

1. `grp.foundations.false-order-divisible-by-four-gives-order-four`, error. The units modulo $15$ were offered under *Witness* as a second counterexample, but they have four elements of order $4$; they refute the analogous claim for $8$, not this one. Fixed: the sentence now stands apart from the witness and says that the same pattern fails for $8$, with the units modulo $15$ as the witness to that.
2. `grp.foundations.false-order-divisible-by-four-gives-order-four`, unclear. The sentence "no map that undoes itself has as its fixed points the solutions of $g^4 = e$ in every group" was vague and unproved. Fixed: replaced by the real point, that even an exact count of the solutions of $g^4 = e$ gives no element of order $4$, since in the symmetries of the rectangle all four elements are solutions, of orders $1, 2, 2, 2$; Frobenius's theorem on the count is mentioned as not proved here, and the script tests it as an instance on small groups.
3. `grp.foundations.order-of-power.proof-solve-the-divisibility`, gap. That $\gcd(n', k') = 1$ was asserted without proof. Fixed: Bézout's identity $d = un + vk$, divided by $d$, gives $1 = un' + vk'$, labelled $(\dagger)$, and the step "$n' \mid k'm$ implies $n' \mid m$" now cites $(\dagger)$ directly; the comparison paragraph after Proof B was adjusted to match.
4. Front matter connection to `grp.actions.cauchy` and Connections, unclear. Both called "even order gives an involution" the forward direction, but part 2 is stated as "involution if and only if even order", whose forward direction is the other one. Fixed in both places: "the direction from even order to an involution".
5. Techniques in this lesson, `tech.take-least-exponent-and-divide`, unclear. "Which every other statement of the lesson rests on" was false. Fixed: the paragraph now names the units that use the criterion and those that do without it.
6. `x.grp.foundations.order-of-element.03`, unclear. The exercise asked whether the groups are cyclic, a notion introduced only in lesson 5. Fixed: the question now asks whether either group has an element whose powers make up the whole group, and the solution adds that such a group is called cyclic, with a forward reference to [[grp.foundations.cyclic-group]].
7. `grp.foundations.order-of-element`, unclear. "Exponent of $g$" clashes with "exponent of a group", used in the notes to Exercises 13 and 14. Fixed: the definition unit now says that the exponent of a group is a different notion, defines it, and says what the bare word means in this lesson.
8. Notation $|\cdot|$ in `grp.foundations.eg-neither-torsion-nor-torsion-free`, `x.grp.foundations.order-of-element.06` and `x.grp.foundations.order-of-element.13`, unclear. Bars were used for absolute value and modulus as well as for order, side by side in 13(b). Fixed: absolute values and moduli are now written in words in all three places, 13(b) says "$\zeta$ has order $n$", and the definition unit states the convention.
9. `x.grp.foundations.order-of-element.05`, unclear. The `rule` marking gave one expected line where others are equally correct. Fixed: the answer says "one correct line is", gives two other correct lines, and states the marking rule (any line deriving $(ba)^k = e$ from line (2) by laws of exponents, substitution and cancellation, without assuming that $a$ and $b$ commute).
10. `x.grp.foundations.order-of-element.07`, nit. The `rule` marking listed particular groups where many are correct; the quaternion group was used without being assumed; and $C_2 \times C_4$ was notation the lesson never introduces. Fixed: the answer says "for example" and states the marking rule (any group of order $8$ with exactly $t$ involutions, counted; for (c), none, with the reason); `grp.zoo.q8` was added to `assumes`; the note now names the units modulo $15$ in place of $C_2 \times C_4$, and the other groups by the names the lesson uses.
11. `grp.foundations.false-order-of-power-is-n-over-k`, nit. "Right when $k$ divides $n$" fails for negative divisors, and the lcm argument assumed $k > 0$. Fixed: "when $k$ is a positive divisor of $n$", "for $k \ge 1$" in the argument, and a sentence on $k = -1$.
12. `x.grp.foundations.order-of-element.12`, nit. The answer "it fails" for $d = 2$ gave no group with an odd, non-zero count of involutions. Fixed: the residues modulo $2$ (and modulo $4$) each have exactly one involution; the script asserts both as instances.
13. `x.grp.foundations.order-of-element.01`, nit. The generator count $\varphi(18)$ was cited to [[grp.foundations.totient-sum]], which is the identity $\sum_{d \mid n} \varphi(d) = n$. Fixed: the citation now names only `grp.foundations.generators-of-finite-cyclic`.
14. Connections, "What the lesson uses", nit. It claimed that only the axioms, the rules for powers, division with remainder and Bézout's identity were used, but the exercises use more. Fixed: the bullet now separates the statements and proofs from the examples and exercises and lists what the latter also use; `grp.homs.homomorphism`, whose word "isomorphism" Proof B of [[grp.foundations.order-of-conjugate]] borrows, was added to `assumes`.
15. Preamble, nit. $\gcd$ was defined only for $\gcd(n, 0)$ with $n \ge 1$, but Exercises 1 and 6 use it with negative or zero arguments. Fixed: the preamble now defines $\gcd(n, k)$ for integers not both $0$ as the greatest positive integer dividing both, and notes that signs do not change it.

**Objections from the second attack.**

16. `grp.foundations.order-of-element`, nit. The new convention says that bare "exponent" means an exponent of one element, but the Where else note of Exercise 13 spoke of "finite exponent", meaning the exponent of a group, and that of Exercise 14 of "a group of exponent $m$". Fixed: Exercise 13 now says that a torsion group with unbounded orders has no exponent of a group, and speaks of "a finite exponent of a group"; Exercise 14 says "a group whose exponent of a group is $m$".
17. `grp.foundations.order-of-power.proof-solve-the-divisibility`, nit. In "The consequences" the letter $d$, already fixed as $\gcd(n, k)$, was reused for an arbitrary positive divisor of $n$. Fixed: the divisor is now called $c$, and the sentence ends "so $|g^c| = n/c$".
18. `grp.foundations.order-of-power.proof-divisor-case-then-bezout`, unclear. Step 3 said only "By Step 2", without saying which element plays $x$, which must have finite order. Fixed: Step 2 is applied with $x = g^d$, of finite order $n/d$ by Step 1, $y = g^k$, $u = k/d$ and $w = v$.
19. `grp.foundations.order-of-power.proof-divisor-case-then-bezout` (the comparison), nit. "Elements that are powers of each other have equal orders" was stated without the finiteness hypothesis of Step 2. Fixed: a parenthesis says that by Step 2, if either has finite order then both do and the orders are equal, and otherwise both are infinite.
20. `grp.foundations.eg-neither-torsion-nor-torsion-free`, nit. It used silently that the absolute value is multiplicative and that a positive real $a \ne 1$ has $a^k \ne 1$ for $k \ge 1$. Fixed: both are now stated, the second with its reason ($a > 1$ gives $a^k > 1$ and $a < 1$ gives $a^k < 1$, multiplying by $a$ step by step).
21. `grp.foundations.false-order-of-power-is-n-over-k`, nit. "Where the argument fails" used $\operatorname{lcm}$ and the identity $\operatorname{lcm}(n, k) = nk/\gcd(n, k)$, neither defined nor listed as arithmetic used without proof; it used the criterion silently; and it did not mention $k = 0$. Fixed: the paragraph now cites the criterion, says that $|g^k|$ is the least $m \ge 1$ with $n \mid mk$, takes the value $n/\gcd(n, k)$ from Proof A of [[grp.foundations.order-of-power]] without the lcm, and adds that for $k = 0$ the formula is undefined while $|g^0| = 1$. The script now asserts the values for $k = 0$ and $k = -1$ and the least $m$ for $1 \le n, k < 40$.
22. `x.grp.foundations.order-of-element.01`, nit. The Where else note used $\varphi(18)$ before $\varphi$ is defined (Exercises 12 and 15). Fixed: it is defined inline as the number of integers between $1$ and $18$ coprime to $18$.
23. `x.grp.foundations.order-of-element.03`, nit. "In fact all three are isomorphic" was asserted with no reason, and isomorphism is a borrowed notion. Fixed: the note now says what the word means here (a bijection respecting products), that the claim is not proved here, and that the check script confirms it by a search, which it does (`isomorphic(U15, U16)` and `isomorphic(U16, U20)`).
24. `x.grp.foundations.order-of-element.05`, unclear. The marking rule accepted lines using "laws of exponents, substitution and cancellation", which is narrower than the correct answers: a line using the rule for the inverse of a product is correct, and the rule's own third example is not a cancellation. Fixed: the rule now accepts any line deriving $(ba)^k = e$ from line (2) using only the group axioms and the rules for powers, without assuming that $a$ and $b$ commute and without using $|ab| = |ba|$ or its proof by conjugation, and gives the line with the inverse of a product as an example.
25. `x.grp.foundations.order-of-element.05`, nit. "This proof uses neither conjugation" was literally true but misleading: line (1) is equivalent to $(ba)^k = a^{-1} (ab)^k a$, part 1 of [[grp.foundations.order-of-conjugate]] for $x = a^{-1}$, by the same inner cancellation as Proof A there, while the comparison after that proof called Exercise 5 "a different idea". Fixed: the solution now says that it is not a new idea, shows the equivalence, and says that what it saves is the induction on $k$; the comparison after Proof B of [[grp.foundations.order-of-conjugate]] now calls it the same inner cancellation as Proof A, done in one step for one conjugate.
26. `x.grp.foundations.order-of-element.06`, gap. The second route used "every common divisor of $m$ and $n$ divides $\gcd(m, n)$", which is not among the arithmetic facts listed and is proved from Bézout's identity, so the closing claim that only the first route uses Bézout's identity misled; and "whichever of $m, -m, n, -n$ is positive" suggested exactly one. Fixed: the step is now justified by Bézout's identity ($c$ divides $m$ and $n$, hence $um + vn = d$); the closing sentence says that both routes use Bézout's identity and the second also the criterion; and the parenthesis reads "any positive one among $m, -m, n, -n$".
27. `x.grp.foundations.order-of-element.13`, unclear. In (b), "every positive power of $\zeta^j 2^k$ has modulus $2^{km}$" used $m$ without introducing it. Fixed: "for every $m \ge 1$ the power $(\zeta^j 2^k)^m = \zeta^{jm} 2^{km}$ has modulus $2^{km} \ne 1$, since $km \ne 0$". The Where else note is fixed under objection 16.
