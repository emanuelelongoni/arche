---
id: dev.grp.actions.orbit-equation.size-and-orbits
title: What does the size of a set say about the orbits in it?
status: draft
commission: the entry "equation" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.actions.orbit-equation.size-and-orbits/checks/
purpose: >-
  For a reader who can count the points of one orbit: what the size of a finite set says about
  all its orbits together. The orbit sizes add to the size of the set, and the orbits of one
  point, the fixed points, can be counted apart. The sum is then read modulo a number in two
  ways. A number that divides every orbit with more than one point leaves the fixed points; a
  prime that does not divide the size of the set leaves an orbit whose size it does not divide.
  The reader sees which of these statements need the group to be finite.
assumes:
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.orbit, capability: apply}
  - {atom: grp.actions.stabiliser, capability: read}
  - {atom: grp.actions.fixed-points, capability: read}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbit-size-divides-group-order, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-bijection, capability: apply}
  - {atom: grp.actions.stabilisers-conjugate, capability: read}
---

You know how to count the points of one orbit. If a group $G$ acts on a set $X$ and $x$ is a point of $X$, the orbit $G \cdot x$ has as many points as the stabiliser $G_x$ has cosets,

$$|G \cdot x| = [G : G_x] ,$$

and when $G$ is finite this number is $|G| / |G_x|$, a divisor of $|G|$. You know also that the orbits partition $X$: every point lies in exactly one of them.

When $X$ is finite and every orbit has the same number of points, $|X|$ is that number times the number of orbits. This development is about what remains true when the orbits are not of one size. They need not be.

::atom grp.actions.false-all-orbits-same-size

::atom grp.actions.false-all-orbits-same-size.witness

So the two facts that make the claim tempting, that the stabilisers along one orbit have one order and that each orbit size divides $|G|$, are both statements about one orbit at a time, and neither connects one orbit with another. What does connect the orbits is the set they lie in: they fill it without overlapping. Our question is how much can be drawn from that. If we know the number of points of $X$, and something about the group, what do we know about the orbits?

One example will be with us throughout. Let

$$g = (1\,2)(3\,4\,5) ,$$

a permutation of the seven points $1, 2, \dots, 7$ which leaves $6$ and $7$ where they are. Its powers are

$$e, \quad g = (1\,2)(3\,4\,5), \quad g^2 = (3\,5\,4), \quad g^3 = (1\,2), \quad g^4 = (3\,4\,5), \quad g^5 = (1\,2)(3\,5\,4) ,$$

and $g^6 = e$. These six permutations form a group $G$ of order $6$, which acts on the set $X$ of the seven points by permuting them.

::check check-01

## 1. The sum

The orbits of the example are

$$\lbrace 1, 2 \rbrace, \qquad \lbrace 3, 4, 5 \rbrace, \qquad \lbrace 6 \rbrace, \qquad \lbrace 7 \rbrace ,$$

and since every point lies in exactly one of them, $7 = 2 + 3 + 1 + 1$. That is all the equation of this section says. To state it for an arbitrary action we need a way of naming the orbits, and the simplest is to pick a point in each.

::atom grp.actions.orbit-representatives

In the example $\lbrace 1, 3, 6, 7 \rbrace$ is a set of orbit representatives, and so is $\lbrace 2, 5, 6, 7 \rbrace$. The points $6$ and $7$ are in both, as the definition says they must be: they are the fixed points, and a fixed point is the only point of its orbit. The set $\lbrace 1, 3 \rbrace$ is a set of representatives of the non-trivial orbits.

The second paragraph of the definition describes a fixed point in two ways, by its stabiliser and by its orbit. You will need to pass between them without thinking.

::check check-02

Now the equation.

::atom grp.actions.orbit-equation

In the example, with $R = \lbrace 1, 3, 6, 7 \rbrace$ and $R' = \lbrace 1, 3 \rbrace$, the indices are $[G : G_1] = 2$, $[G : G_3] = 3$ and $[G : G_6] = [G : G_7] = 1$, and the two sums read

$$7 = 2 + 3 + 1 + 1 = 2 + (2 + 3) .$$

In the second form the first $2$ is $|X^G|$, the number of fixed points, and the bracket holds the indices of the two representatives in $R'$.

::check check-03

The proof is the remark with which this section began, made with care about what indexes the sum.

::atom grp.actions.orbit-equation.proof-sum-over-orbits

::check check-04

The way the proof counts, orbit by orbit, is used well beyond this equation, and it has a name.

::atom tech.sum-over-orbits

The orbit equation is the case in which the function $f$ is constantly $1$: the total of $f$ on an orbit $O$ is then $|O|$, and the sum of $f$ on $X$ is $|X|$.

The statement began "the group $G$ may be infinite", and it is worth seeing exactly how far that goes.

::check check-05

So of the four steps only the last needs a finite group, and it proves only the last sentence of the statement. The two equalities, and the remark that every index in the second sum is at least $2$, hold for any group acting on a finite set. The indices are finite in any case, since each is the number of points of an orbit and an orbit is a subset of the finite set $X$.

Here is an infinite group acting on our seven points. Let the group $\mathbb{Z}$ of integers under addition act by

$$n \cdot x = g^n(x) .$$

This is an action: $0 \cdot x = g^0(x) = x$, and $(m + n) \cdot x = g^{m+n}(x) = g^m(g^n(x)) = m \cdot (n \cdot x)$. Every $g^n$ is one of the six elements of $G$, and every element of $G$ is $g^n$ for some $n$, so the orbits are the four we had before. The stabilisers, however, are now subgroups of $\mathbb{Z}$, and they are infinite.

::check check-06

The indices are $2, 3, 1, 1$ as before, and they add to $7$. The orders of the stabilisers, which for a finite group give the indices by division, are not available here, and were not needed.

## 2. A number that divides every large orbit

The orbit equation is an equation between whole numbers, and it has one term for each orbit. To write it down in full we must know the orbits, and then we know more than the equation says. Its use is in situations where we know much less: the size of $X$, and something that every term has in common.

For a finite group, the last sentence of the statement supplies something of that kind: every term divides $|G|$. So $|X|$ is a sum of divisors of $|G|$, of which exactly $|X^G|$ are equal to $1$. In the example, $7 = 1 + 1 + 2 + 3$ is a sum of divisors of $6$.

The first way to use common knowledge about the terms asks for a little more than that: one number that divides every term other than the ones.

::atom grp.actions.fixed-points-divisibility

Two points of notation. This statement writes $\operatorname{Fix}_G(X)$ for the set of fixed points, where the orbit equation wrote $X^G$; as the statement says, they are the same set. And the letter $k$ here is a modulus. It will be used for something else in section 3.

The proof reads the second form of the orbit equation modulo $k$.

::atom grp.actions.fixed-points-divisibility.proof-orbit-equation

Notice that the statement says nothing about why such a $k$ should exist, and for a given action there may be none of any use. In our example the orbits with more than one point have $2$ and $3$ points, and the only positive integer dividing both is $1$. Every integer is congruent to every other modulo $1$, so for this action the statement gives no information. When there is a $k$ greater than $1$, it does.

::check check-07

In that check three of the six numbers were excluded and three were not. The statement excludes; it does not promise that every number it leaves can occur, and where the check asserts that a number can occur, an action is exhibited.

The statement's "in particular" needs to be read with the same care: when $k$ divides $|X|$ it makes the number of fixed points a multiple of $k$, and $0$ is a multiple of $k$.

::check check-08

An example in which a number $k$ is plainly there.

::atom grp.actions.eg-scalars-on-vectors

In this example the letter $n$ is the length of a vector. The group $\mathbb{F}_7^\times$ has six elements, and nothing was asked of it beyond the sizes of its orbits. That is the point of stating the divisibility for an arbitrary $k$: the hypothesis is about the orbits, and it is for the situation to supply it.

## 3. A prime that does not divide the size of the set

The divisibility statement needed a number that divides every orbit with more than one point. Suppose we have no such number greater than $1$, and know only that a certain prime $p$ does not divide $|X|$. The sum can still be read. If $p$ divided every term, it would divide the sum; so $p$ does not divide some term. That is one orbit, of a size not divisible by $p$, and for a finite group the size of an orbit says something about the stabilisers of its points.

In the statement that follows, the letter $k$ is an exponent and no longer a modulus, and $n$ is the exponent of $p$ in $|G|$.

::atom grp.actions.orbit-of-size-prime-to-p

::atom grp.actions.orbit-of-size-prime-to-p.proof-sum-of-orbit-sizes

Try both forms on numbers before reading the example.

::check check-09

::atom grp.actions.eg-pairings-and-pairs-under-s4

Three cautions about what has been proved, each taken from the statement or from the remarks that close the proof.

First, assertions (b) and (d) say that a power of $p$ divides the order of a stabiliser. They do not say that the order is that power. In the example of the three pairings the stabiliser has order exactly $8 = 2^3$, and that was found by computing it, not from the statement.

Secondly, nothing here produces a fixed point. The orbit that is found has a size not divisible by $p$ (in the graded form, not divisible by $p^{k+1}$), and $1$ is only one such size: the orbit of the three pairings has $3$ points and that action has no fixed point at all.

Thirdly, the two halves of the statement use different hypotheses. The remarks after the proof observe that Steps 1 and 2, which find the orbit, do not use that $G$ is finite. The order of $G$ enters in Step 3, where the factors of $p$ are shared between the orbit and the stabiliser, and that step is also the only one to use that $p$ is prime.

Our running example shows the statement at work, and then shows that it needs a prime. There $|G| = 6 = 2 \cdot 3$ and $|X| = 7$, so the statement applies with $p = 2$ and again with $p = 3$, and in each case $n = 1$.

::check check-10

For $p = 2$ the orbits of odd size are $\lbrace 3, 4, 5 \rbrace$, $\lbrace 6 \rbrace$ and $\lbrace 7 \rbrace$, and the stabilisers of their points have orders $2$, $6$ and $6$, all even. For $p = 3$ the orbits of size not divisible by $3$ are $\lbrace 1, 2 \rbrace$, $\lbrace 6 \rbrace$ and $\lbrace 7 \rbrace$, with stabilisers of orders $3$, $6$ and $6$, all divisible by $3$.

Now put $6$ in the place of $p$. It is not a prime; it does not divide $7$; and $|G| = 6^1 \cdot 1$, so the exponent would again be $1$. Assertion (a) survives the substitution: the orbit $\lbrace 1, 2 \rbrace$ has a size not divisible by $6$. Assertion (b) does not: the stabiliser of the point $1$ has order $3$, which $6$ does not divide. The equation $6 = |G \cdot 1| \, |G_1| = 2 \cdot 3$ divides the number $6$ between the orbit and the stabiliser, so that it divides neither. Step 3 of the proof is where it is used that $p$ is prime: there the exponents of $p$ in the two factors are added.

The way of arguing in this section has a name too. Its account of how it differs from its neighbours mentions a technique for groups whose order is a power of a prime; we have not needed such groups and that technique is not used here.

::atom tech.orbit-sizes-divide-the-order

## 4. Two readings of one sum

Both statements of sections 2 and 3 are the orbit equation reduced modulo a number, and it is worth setting them side by side.

In section 2 the number $k$ divides every term of the sum except the terms equal to $1$. Reduction modulo $k$ removes every other term, and what is left is a count: the number of fixed points, modulo $k$. The hypothesis is about every orbit with more than one point, the conclusion is about the fixed points, and the group need not be finite.

In section 3 the prime $p$ fails to divide the sum. Then it fails to divide some term, and what is found is one orbit; nothing is learnt about the others, and the orbit found need not be a fixed point. The hypothesis is about $|X|$ alone, with no condition on the orbits. To go from the orbit to its stabiliser the proof uses that the group is finite and that $p$ is prime.

In our example the first reading had nothing to say, because no number greater than $1$ divides both $2$ and $3$, and the second applied twice.

The two readings ask for different things. The second asks only about the number $|X|$, and whether a prime divides it can be checked without knowing the orbits. The first asks about the orbits themselves: a single number, greater than $1$ if it is to tell us anything, that divides the size of every orbit with more than one point. The statement leaves it to the situation to supply that number. The question this leaves is which actions supply one for a reason that does not depend on knowing the orbits.

## Work

Two problems, the second longer than the first. In both the orbits are not known. Only the order of the group and the size of the set are given, the group is finite, and the equation must be read as a sum of divisors of its order.

::problem x.grp.actions.orbit-stabiliser.04

::problem x.grp.actions.transitive-and-regular.05
