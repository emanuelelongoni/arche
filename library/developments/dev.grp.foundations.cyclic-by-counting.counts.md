---
id: dev.grp.foundations.cyclic-by-counting.counts
title: Which counts betray a cyclic group?
status: draft
commission: counts in docs/proposals/levels/designs/cyclic.yaml
purpose: >-
  For a reader who knows the subgroups of a cyclic group: how many elements of each order there are, why a finite
  group is cyclic if the equations x^d = e have few solutions, and how to test a single element.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.subgroups-of-cyclic, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.cosets.order-of-element-divides, capability: apply}
---

Write down the twelve fractions

$$\tfrac{1}{12}, \tfrac{2}{12}, \tfrac{3}{12}, \ldots, \tfrac{12}{12}$$

in lowest terms, and sort them by their denominators. The denominators $1$ and $2$ occur [once each][^fractions], $3$, $4$ and $6$ occur twice each, and $12$ occurs four times.

[^fractions]: ![fractions]
  The fraction $\frac{k}{12}$ stands above $k$. The number at the left is its denominator in lowest terms.

Now take the residues modulo $12$ under addition, and sort them by their orders. For instance $8$ has order $3$, since $3 \cdot 8 = 24$ is the first positive multiple of $8$ that is divisible by $12$.

:::pause no
The fraction $\frac{8}{12}$ is $\frac{2}{3}$ in lowest terms. Is it an accident that the denominator is the order of $8$?
+++
That $d \cdot k$ is divisible by $12$ means that $d \cdot \frac{k}{12}$ is an integer. The least positive $d$ for which this is so is the denominator of $\frac{k}{12}$ in lowest terms.
:::

So both lists are the same: $d \cdot k$ is a multiple of $12$ exactly when $d \cdot \frac{k}{12}$ is an integer, and the least such $d$ is at once the order of $k$ and the denominator. The fraction $\frac{12}{12}$ belongs to the residue $12 = 0$, which has order $1$.

## How many elements of each order

Let $d$ divide $12$. The fractions on our list with the denominator $d$ in lowest terms are $\frac{a}{d}$ with $1 \le a \le d$, where $a$ and $d$ have no common divisor except $1$. All of these are on the list, for $\frac{a}{d}$ is $a \cdot \frac{12}{d}$ twelfths.

:::atom grp.foundations.totient | Euler's function
For $n \ge 1$ let $\varphi(n)$ be the number of integers $a$ with $1 \le a \le n$ and $\gcd(a, n) = 1$.
:::

So $\varphi(12) = 4$, from $1, 5, 7, 11$, and $\varphi(1) = 1$. For a prime $p$ we have $\varphi(p) = p - 1$.

:::aloud
$\varphi(n)$ | phi of n
$\sum_{d \mid n}$ | the sum over all d that divide n
:::

What we did with $12$ works for every $n \ge 1$. Every cyclic group with $n$ elements is isomorphic to the residues modulo $n$. And an element of order $d$ generates a subgroup with $d$ elements, of which there is only one.

:::atom grp.foundations.elements-of-order-d-in-cyclic | The orders in a cyclic group
Let $G$ be a cyclic group with $n$ elements. For each divisor $d$ of $n$ there are exactly $\varphi(d)$ elements of order $d$. They all lie in the one subgroup with $d$ elements, and each of them generates it.
:::

:::atom grp.foundations.generators-of-cyclic | The generators
Let $g$ have order $n$. The element $g^k$ generates $\langle g \rangle$ exactly when $\gcd(k, n) = 1$. So there are $\varphi(n)$ generators. If $g$ has infinite order, only $g$ and $g^{-1}$ generate $\langle g \rangle$, for $g$ is a power of $g^k$ only if $k$ divides $1$.
:::

Every fraction $\frac{k}{n}$ has one denominator in lowest terms, and every element has one order. So if we add up the numbers $\varphi(d)$ for all divisors $d$ of $n$, we have counted everything once.

:::atom grp.foundations.totient-sum | The sum over the divisors
For every $n \ge 1$

$$\sum_{d \mid n} \varphi(d) = n .$$
:::

For $n = 12$ this is $1 + 1 + 2 + 2 + 2 + 4 = 12$.

::drills orders

:::write guess short | A guess
In a cyclic group with $12$ elements the equation $x^d = e$ has exactly $d$ solutions for each divisor $d$ of $12$. Now let $G$ be another group with $12$ elements, and suppose that none of these equations has *more* than $d$ solutions in $G$. Must $G$ be cyclic? Say what you expect, and what you would count.
:::

## In any finite group

Let $G$ be any finite group. How many elements of order $d$ can it have? Each of them generates a cyclic subgroup with $d$ elements. In this subgroup there are $\varphi(d)$ elements of order $d$, and each of them generates the same subgroup. So the elements of order $d$ come in blocks.

:::atom grp.foundations.elements-of-order-d-multiple-of-phi | Blocks of $\varphi(d)$
In a finite group the number of elements of order $d$ is $\varphi(d)$ times the number of cyclic subgroups with $d$ elements.
:::

:::atom grp.foundations.eg-q8-and-a4-by-cyclic-subgroups | Two groups that are not cyclic
In the group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ of the quaternions one has $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$. The six elements $\pm i, \pm j, \pm k$ have the square $-1$, so they have order $4$. As $\varphi(4) = 2$, they form [three blocks][^blocks], $\pm i$, $\pm j$ and $\pm k$, and there are three cyclic subgroups with four elements.

A permutation is *even* if its cycles of even length are even in number. In $A_4$, the group of the even permutations of four points, there are eight elements of order $3$: one of the points stays, and the others go round in one of two directions. A subgroup with three elements is cyclic, for an element other than $e$ has order $3$. As $\varphi(3) = 2$, there are [four subgroups with three elements][^twelve].
:::

[^blocks]: ![blocks]
  On the left the elements of a cyclic group with eight elements, sorted by their orders, on the right those of $Q_8$. Each frame is a block, that is, the set of all generators of one cyclic subgroup.

[^twelve]: ![twelve]
  On the left a cyclic group with twelve elements, on the right $A_4$. In $A_4$ each of the three elements of order $2$ is a block of its own. It swaps two points, and also the other two.

::drills blocks

Compare $Q_8$ with a cyclic group with eight elements. In both there are eight elements to be placed. In the cyclic one there is one block for each divisor of $8$. In $Q_8$ the block for $8$ is missing, and so there must be more blocks for another divisor. What if there were never more than one block?

:::pause
Let $G$ be a finite group with $n$ elements, and suppose that for each divisor $d$ of $n$ there is at most one block of elements of order $d$. Show that $G$ has an element of order $n$.
+++
Every element has an order that divides $n$. So $n$ is the sum of the numbers of elements of order $d$, over all divisors $d$. Each of these numbers is $0$ or $\varphi(d)$. But the sum of all $\varphi(d)$ is already $n$. So none of them can be $0$, not even the one for $d = n$.
:::

:::atom grp.foundations.cyclic-by-order-counts | No block may be missing
Let $G$ be a finite group with $n$ elements. If for every divisor $d$ of $n$ there are at most $\varphi(d)$ elements of order $d$, then $G$ is cyclic.
:::

::drills squeeze

## Counting solutions

To use this statement one would have to know the orders of the elements. It is often easier to know something about the equation $x^d = e$. Its solutions are all elements whose order divides $d$.

:::pause
Suppose that the equation $x^d = e$ has at most $d$ solutions in $G$, and that $a$ is an element of order $d$. Where are all the other elements of order $d$?
+++
The $d$ elements $e, a, a^2, \ldots, a^{d-1}$ are solutions, for $(a^i)^d = (a^d)^i = e$. So they are all the solutions there are. Every element of order $d$ is a solution, so it is one of these powers.
:::

:::atom grp.foundations.at-most-phi-elements-of-order-d | At most one block
Let $x^d = e$ have at most $d$ solutions in a group $G$. Then $G$ has either no element of order $d$, or exactly $\varphi(d)$. In the second case they all generate the same subgroup.
:::

So few solutions give at most one block for each $d$, and then no block may be missing. This is the theorem.

:::atom grp.foundations.cyclic-by-counting | Few solutions
Let $G$ be a finite group with $n$ elements. Then $G$ is cyclic exactly when for every divisor $d$ of $n$ the equation $x^d = e$ has at most $d$ solutions in $G$.
:::

:::atom grp.foundations.cyclic-by-counting.proof-squeeze-against-the-totient-sum | The squeeze
If $G$ is cyclic, the solutions of $x^d = e$ form the one subgroup with $d$ elements. So there are $d$ of them.

Conversely, suppose that there are never more than $d$ solutions. Then for each divisor $d$ there are at most $\varphi(d)$ elements of order $d$. Every element has some divisor of $n$ as its order. So

$$n \le \sum_{d \mid n} \varphi(d) = n ,$$

and there must be equality in every place. In particular there are $\varphi(n) \ge 1$ elements [of order $n$][^places], and each of them generates $G$.
:::

[^places]: ![places]
  For $n = 12$. Each divisor $d$ has a frame with $\varphi(d)$ places for the elements of order $d$. If no frame overflows, the twelve elements all find a place, and there are only twelve places. So the frame for $12$ is full too.

::live grp-foundations/own-count

:::recall guess
Was your answer right, and did you count the same things?
:::

Nothing was assumed about commutativity. That $G$ is abelian comes out at the end. And the proof does not show us a generator. It only shows that there must be one.

:::atom grp.foundations.eg-solution-counts-mod-7-8-15 | Three groups of units
The residues modulo $m$ that have no common divisor with $m$ except $1$ form a group under multiplication, the *units* modulo $m$. We write $=$ for equality modulo $m$.

- Modulo $7$ there are six units. The equations $x^2 = 1$ and $x^3 = 1$ have the solutions $1, 6$ and $1, 2, 4$. For $d = 1$ and $d = 6$ there cannot be too many solutions. So the group is cyclic.
- Modulo $8$ there are the four units $1, 3, 5, 7$, and $x^2 = 1$ for all of them. So the group is not cyclic.
- Modulo $15$ there are eight units, and $x^2 = 1$ has the solutions $1, 4, 11, 14$. So the group is not cyclic.
:::

::drills enough

## How much must be tested?

One might hope that it is enough to look at the prime divisors.

:::atom grp.foundations.false-prime-exponents-suffice | Are the primes enough?
*"If a finite group has at most $p$ solutions of $x^p = e$ for every prime $p$, it is cyclic."*

In $Q_8$ only $1$ and $-1$ satisfy $x^2 = 1$, and for an odd prime $p$ only $1$ satisfies $x^p = 1$. But $Q_8$ is not cyclic. The equation $x^4 = 1$ has eight solutions.
:::

:::atom grp.foundations.false-counting-criterion-infinite | And for infinite groups?
*"If in a group the equation $x^d = e$ never has more than $d$ solutions, for $d \ge 1$, the group is cyclic."*

In the group $\mathbb{Q}$ under addition the equation is $dx = 0$, and it has one solution. But $\mathbb{Q}$ is not cyclic. A generator $g$ would not be $0$, and then $\frac{g}{2}$ is not a multiple of $g$.
:::

The proof compares a sum with the number $n$ of all elements. In an infinite group there is no such number.

The theorem also has a form that speaks of subgroups only.

:::atom grp.foundations.cyclic-iff-unique-subgroups | One subgroup of each size
A finite group is cyclic exactly when it has at most one subgroup with $d$ elements for each $d$.
:::

:::pause
Why does this follow from what we know?
+++
In a cyclic group there is only one subgroup for each divisor. Conversely, if there is at most one subgroup with $d$ elements, there is at most one cyclic subgroup with $d$ elements, so at most one block. Then none can be missing.
:::

## Testing one element

Take a group with $n$ elements, and an element $g$ of it. To see whether $g$ generates the group, you need not compute all its powers.

:::atom grp.foundations.generator-test | A short test
Let $G$ have $n$ elements. An element $g$ generates $G$ exactly when $g^{n/q} \neq e$ for every prime $q$ that divides $n$.
:::

For the order of $g$ divides $n$. If it is not $n$ itself, then it divides [$\frac{n}{q}$ for some prime $q$][^below], and then $g^{n/q} = e$. Conversely, if $g$ has order $n$, then $g^{n/q} \neq e$, since $\frac{n}{q}$ is positive and less than $n$.

[^below]: ![below]
  The divisors of $12$. A line goes up from a divisor to a larger one that it divides, with none in between. Each one other than $12$ divides $6$ or $4$, the dark ones. So the tests with $6$ and $4$ are enough.

:::pause
Modulo $13$ there are twelve units. Does $2$ generate them? Does $3$?
+++
The primes that divide $12$ are $2$ and $3$, so we compute the powers with the exponents $6$ and $4$. We have $2^4 = 16 = 3$ and $2^6 = 64 = 12$. Neither is $1$, so $2$ generates the group. But $3^3 = 27 = 1$, so $3^6 = 1$, and $3$ does not.
:::

::live grp-foundations/own-generator

::drills short-test

## What to take with you

- To count the elements of a finite group, sort them by their orders. The orders divide the size of the group, and the elements of order $d$ come in blocks of $\varphi(d)$.
- If the upper bounds for the parts of a sum add up to the sum itself, then every bound is reached. In this way one can show that something exists without finding it.
- To find out whether an element has order $n$, when you know that its order divides $n$, test the numbers $\frac{n}{q}$ only, for the primes $q$ that divide $n$.

:::write whole-proof proof | The squeeze from memory
Let $G$ be a finite group with $n$ elements, and suppose that for every divisor $d$ of $n$ the equation $x^d = e$ has at most $d$ solutions in $G$. Prove that $G$ is cyclic. You may use that the numbers $\varphi(d)$ for all divisors $d$ of $n$ add up to $n$, and that a cyclic group with $d$ elements has $\varphi(d)$ generators.
+++ hint
If there is an element $a$ of order $d$, what do you know about its powers and the equation $x^d = e$?
+++ hint
Sort all elements of $G$ by their orders, and compare two sums.
+++
Let $d$ divide $n$, and suppose that $G$ has an element $a$ of order $d$. The $d$ different powers of $a$ satisfy $x^d = e$. So by assumption they are all the solutions. Every element of order $d$ is a solution, so it lies in $\langle a \rangle$ and generates it. So there are exactly $\varphi(d)$ elements of order $d$. If there is no such $a$, there are none.

The order of each element divides $n$. So $n$ is the sum over all divisors $d$ of the number of elements of order $d$. Each of these numbers is at most $\varphi(d)$, and the sum of all $\varphi(d)$ is $n$. If one of them were smaller than $\varphi(d)$, the sum would be less than $n$. So $G$ has $\varphi(n) \ge 1$ elements of order $n$, and each of them generates $G$.
:::

## Problems

The order of a group is the number of its elements, $C_n$ is a cyclic group with $n$ elements, and $V_4$ is the group with four elements in which every square is $e$. $S_n$ is the group of all permutations of $n$ points, and a *transposition* exchanges two points and leaves the others. $S_4$ is the group of all permutations of four points, and $A_5$ the group of the even permutations of five points. The order of a permutation is the least common multiple of the lengths of its cycles.

::problem x.grp.foundations.generators-and-totient.11

::problem x.grp.foundations.generators-and-totient.05

::problem x.grp.foundations.cyclic-by-counting.17
