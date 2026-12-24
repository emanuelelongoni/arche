---
id: dev.grp.foundations.order-divides-group-order.circles
title: Why does the order of an element divide the order of a finite group?
status: draft
commission: divides in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows the order of an element: how multiplication by one element moves a finite group round in
  circles of equal length, and what one can conclude about large powers, about groups of prime order, and about
  which orders occur.
assumes:
  - {atom: grp.foundations.distinct-powers, capability: apply}
  - {atom: grp.foundations.finite-group-is-torsion, capability: apply}
  - {atom: grp.foundations.cancellation-right, capability: apply}
---

The residues $1, 2, 4, 7, 8, 11, 13, 14$ modulo $15$ are the ones that have no common divisor with $15$ except $1$. It is known that they form a group under multiplication. Draw an arrow from each of them to its double, and follow the arrows.

From $1$ one comes to $2$, $4$, $8$ and back to $1$. From $7$ one comes to $14$, to $13$, to $11$ and back to $7$. These are [two circles with four members][^double] each.

[^double]: ![double]
  Multiplication by $2$ modulo $15$.

:::pause
Multiply by $14$ instead. What picture do you get?
+++
As $14 = -1$, the residue $x$ goes to $-x$, and then back to $x$. So one gets four circles with two members: $1, 14$, and $2, 13$, and $4, 11$, and $7, 8$.
:::

In each of the two pictures all circles are equally long. The element $2$ has order $4$, and $14$ has order $2$. Are all circles always equally long, and is their length the order of the element?

## Walks from other places

Let $G$ be a finite group, and let $g$ be an element of order $n$. Begin at any $x$ in $G$, and multiply by $g$ from the left again and again:

$$x, \quad gx, \quad g^2x, \quad g^3x, \quad \ldots$$

When is $g^kx = x$? Cancel $x$. Then $g^k = e$. So the answer does not depend on $x$. This is the whole idea. The walk from $x$ comes back after exactly as many steps as the walk from $e$.

:::atom grp.foundations.order-divides-group-order | The order divides
Let $G$ be a finite group and $g$ an element of $G$. Then $|g|$ divides $|G|$, and $g^{|G|} = e$.
:::

:::atom grp.foundations.order-divides-group-order.proof-cycles-of-translation | Cut the group into circles
Let $n = |g|$. For $x$ in $G$ let $C(x)$ be the set of all $g^ix$ with $i$ in $\mathbb{Z}$. Call it the circle of $x$.

*Each circle has $n$ members.* We have $g^ix = g^jx$ exactly when $g^i = g^j$, and this holds exactly when $n$ divides $i - j$. So $x, gx, \ldots, g^{n-1}x$ are different, and they are all of $C(x)$.

*Two circles that meet are equal.* Let $g^ix = g^jy$. Then $y = g^{i-j}x$. So every $g^ky$ is some $g^lx$. This says that $C(y)$ is contained in $C(x)$, and in the same way $C(x)$ is contained in $C(y)$.

Each $x$ lies in its own circle. So the circles cut $G$ into parts with $n$ elements each. If there are $c$ of them, then $|G| = cn$. And $g^{|G|} = (g^n)^c = e$.
:::

The group need not be abelian. We have multiplied always from the same side.

:::atom grp.foundations.eg-cycles-of-left-multiplication-in-s3 | Six permutations
$S_3$ is the group of the permutations of $1, 2, 3$. Let $c = (1\,2\,3)$, which sends $1$ to $2$, $2$ to $3$ and $3$ to $1$, and let $a = (1\,2)$, which exchanges $1$ and $2$. Read products from right to left. The six elements are $e, c, c^2, a, ca, c^2a$.

Multiplication by $c$ from the left gives [two circles][^six] with three members, $\lbrace e, c, c^2 \rbrace$ and $\lbrace a, ca, c^2a \rbrace$. Multiplication by $a$ gives three circles with two members, $\lbrace e, a \rbrace$, $\lbrace c, ac \rbrace$ and $\lbrace c^2, ac^2 \rbrace$. Here $ac = c^2a$ and $ac^2 = ca$.
:::

[^six]: ![six]
  The six elements of $S_3$. The arrows multiply by $c$ from the left, the dashed lines by $a$.

:::pause
What are the circles if one adds $8$ again and again modulo $12$? How many are there?
+++
They are $\lbrace 0, 8, 4 \rbrace$, $\lbrace 1, 9, 5 \rbrace$, $\lbrace 2, 10, 6 \rbrace$ and $\lbrace 3, 11, 7 \rbrace$. The element $8$ has order $3$, so there are $12/3 = 4$ circles.
:::

:::atom grp.foundations.eg-translation-by-8-modulo-12 | Steps on a clock
Let $1 \le k \le n$. Adding $k$ modulo $n$ cuts the residues into $\gcd(n, k)$ circles with $\frac{n}{\gcd(n, k)}$ members each.
:::

For the residue $k$ has the order $\frac{n}{\gcd(n, k)}$. This is the length of each circle, and there are $n$ residues.

## Where cancelling was needed

Double all twelve residues modulo $12$, and not only those that can be inverted for multiplication.

:::pause
Follow the arrows from $1$. What is different now?
+++
One comes to $2$, $4$, $8$, and then to $16 = 4$. One is back at $4$, but never again at $1$. The walk [has a tail][^tail].
:::

[^tail]: ![tail]
  Another example of the same kind: doubling modulo $10$. On the left the walk from $5$, on the right the walk from $1$.

The residue $2$ has no inverse modulo $12$. So one cannot conclude from $2x = 2y$ that $x = y$, and two arrows can end at the same place. In a group exactly one arrow ends at each place, for $gx = y$ has exactly one solution $x$. So no walk has a tail, and in a finite group there are only circles.

## Large powers

The equation $g^{|G|} = e$ looks modest. But it shortens large calculations.

:::pause
What is the remainder of $7^{50}$ on division by $15$?
+++
The group has $8$ elements, so $7^8 = 1$. As $50 = 6 \cdot 8 + 2$, we get $7^{50} = 7^2 = 49 = 4$ modulo $15$.
:::

We did not have to know the order of $7$. It is enough to know the size of the group.

## Groups of prime order

:::pause
Let $G$ have a prime number $p$ of elements, and let $g \neq e$. What are the circles of $g$?
+++
The order of $g$ divides $p$ and is not $1$. So it is $p$, and there is only one circle. It contains $e$, so it consists of the powers of $g$. So every element of $G$ is a power of $g$.
:::

So in a group of prime order every element other than $e$ walks through all places, perhaps in another sequence. A group that consists of the powers of one element is called *cyclic*. Such a group is abelian, since $g^ig^j = g^{i+j} = g^jg^i$.

## Does every divisor occur?

Every order that occurs divides $|G|$. Does every divisor of $|G|$ occur as an order?

:::atom grp.foundations.false-element-of-group-order | Not every divisor
*"A group of order $n$ has an element of order $n$."*

The group $S_3$ has order $6$. Its elements have the orders $1, 2, 2, 2, 3, 3$. There is no element of order $6$.
:::

If there is an element of order $n = |G|$, its powers are already the whole group. So $G$ is cyclic, and $S_3$ is not.

But in $S_3$ the orders $2$ and $3$ occur. Perhaps every divisor *smaller* than $|G|$ is an order?

:::atom grp.foundations.false-order-divisible-by-four-gives-order-four | Not even the smaller ones
*"If $4$ divides $|G|$, then $G$ has an element of order $4$."*

Take the four symmetries of a rectangle that is not a square: to do nothing, the half turn, and two reflections. Each of them, done twice, does nothing. So there is no element of order $4$.
:::

Here $4$ is $|G|$ itself. But take the sequences of three zeros and ones, and add them place by place modulo $2$. This group has $8$ elements, and each sequence added to itself gives the zero sequence. So the divisor $4$ is not an order, although it is smaller than $8$.

It is known that every *prime* that divides $|G|$ is the order of some element. This is Cauchy's theorem. It needs another idea, since our circles say nothing about which elements exist.

## What to take with you

- If a finite set is cut into parts of equal size, this size divides the number of all elements. So look for a way to cut.
- To see that all circles are equally long, cancel the starting point.
- To find $g^k$ in a finite group, replace $k$ by its remainder on division by $|G|$.
- "The order divides $|G|$" excludes orders. It does not say that an order occurs.

## Problems

In the first and in the second problem the *units* modulo $n$ are the residues that have no common divisor with $n$ except $1$. They form a group under multiplication. For a residue class one often writes $\bar a$, the remainder of $a$. In the third problem you may use Cauchy's theorem.

::problem x.grp.foundations.order-of-element.03

::problem x.grp.foundations.order-of-power.11

::problem x.grp.foundations.exponents.13

::problem x.grp.foundations.exponents.14
