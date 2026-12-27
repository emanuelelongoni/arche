---
id: dev.grp.foundations.order-divides-group-order.circles
title: Why does the order of an element divide the order of a finite group?
status: draft
commission: divides in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows the order of an element: how multiplication by one element moves a finite group round in
  circles of equal length, and what one can conclude about large powers, about groups of prime order, and about
  which orders occur.
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.distinct-powers, capability: apply}
  - {atom: grp.foundations.finite-group-is-torsion, capability: apply}
  - {atom: grp.foundations.cancellation-right, capability: apply}
---

The residues $1, 2, 4, 7, 8, 11, 13, 14$ modulo $15$ are the ones that have no common divisor with $15$ except $1$. It is known that they form a group under multiplication. Draw an arrow from each of them to its double, and follow the arrows.

From $1$ one comes to $2$, $4$, $8$ and back to $1$. From $7$ one comes to $14$, to $13$, to $11$ and back to $7$. These are [two circles with four members][^double] each. (We say circle whenever the arrows lead back to the start, also if there are only two members or one.)

[^double]: ![double]
  Multiplication by $2$ modulo $15$.

:::pause
Multiply by $14$ instead. What picture do you get?
+++
As $14 = -1$, the residue $x$ goes to $-x$, and then back to $x$. So one gets [four circles][^fourteen] with two members: $1, 14$, and $2, 13$, and $4, 11$, and $7, 8$.
:::

[^fourteen]: ![fourteen]
  Multiplication by $14$ modulo $15$.

In each of the two pictures all circles are equally long. The element $2$ has order $4$, and $14$ has order $2$. Are all circles always equally long, and is their length the order of the element?

:::write guess short | A guess
Take any finite group and one of its elements, and draw the arrows of multiplication by this element. What do you expect of the circles? And if you are right, what follows for the number of elements of the group?
:::

## Walks from other places

Let $G$ be a finite group, and let $g$ be an element of order $n$. Begin at any $x$ in $G$, and multiply by $g$ from the left again and again:

$$x, \quad gx, \quad g^2x, \quad g^3x, \quad \ldots$$

When is $g^kx = x$? If one cancels $x$, this says $g^k = e$. So the answer does not depend on $x$. This is the whole idea. The walk from $x$ comes back after exactly as many steps as the walk from $e$.

:::aloud
$g^{|G|}$ | g to the order of G
:::

:::atom grp.foundations.order-divides-group-order | The order divides
Let $G$ be a finite group and $g$ an element of $G$. Then $|g|$ divides $|G|$, and $g^{|G|} = e$.
:::

:::atom grp.foundations.order-divides-group-order.proof-cycles-of-translation | Cut the group into circles
Let $n = |g|$. For $x$ in $G$ let $C(x)$ be the set of all $g^ix$ with $i$ in $\mathbb{Z}$. Call it the circle of $x$.

*Each circle has $n$ members.* We have $g^ix = g^jx$ exactly when $g^i = g^j$, and this holds exactly when $n$ divides $i - j$. So $x, gx, \ldots, g^{n-1}x$ are different, and they are all of $C(x)$.

*Two circles that meet are equal.* Let $g^ix = g^jy$. Then $y = g^{i-j}x$. So every $g^ky$ is some $g^lx$. This says that $C(y)$ is contained in $C(x)$, and in the same way $C(x)$ is contained in $C(y)$.

Each $x$ lies in its own circle. So the circles cut $G$ into parts with $n$ elements each. If there are $c$ of them, then $|G| = cn$. And $g^{|G|} = (g^n)^c = e$.
:::

:::recall guess
Did you expect circles of equal length? And did you see that the number of elements is then a multiple of this length?
:::

The group need not be abelian. We have always multiplied from the left.

:::atom grp.foundations.eg-cycles-of-left-multiplication-in-s3 | Six permutations
$S_3$ is the group of the permutations of $1, 2, 3$. Let $c = (1\,2\,3)$, which sends $1$ to $2$, $2$ to $3$ and $3$ to $1$, and let $a = (1\,2)$, which exchanges $1$ and $2$. Read products from right to left. The six elements are $e, c, c^2, a, ca, c^2a$.

Multiplication by $c$ from the left gives [two circles][^six] with three members, $\lbrace e, c, c^2 \rbrace$ and $\lbrace a, ca, c^2a \rbrace$. Multiplication by $a$ gives three circles with two members, $\lbrace e, a \rbrace$, $\lbrace c, ac \rbrace$ and $\lbrace c^2, ac^2 \rbrace$. Here $ac = c^2a$ and $ac^2 = ca$.
:::

[^six]: ![six]
  The six elements of $S_3$. The arrows multiply by $c$ from the left, the dashed lines by $a$. The dashed lines go both ways, since $aa = e$. The two circles of $c$ have dark and green dots.

:::pause
What are the circles if one adds $8$ again and again modulo $12$? How many are there?
+++
They are $\lbrace 0, 8, 4 \rbrace$, $\lbrace 1, 9, 5 \rbrace$, $\lbrace 2, 10, 6 \rbrace$ and $\lbrace 3, 11, 7 \rbrace$. The element $8$ has order $3$, so there are [$12/3 = 4$ circles][^eight].
:::

[^eight]: ![eight]
  The twelve residues modulo $12$. Each arrow adds $8$.

:::atom grp.foundations.eg-translation-by-8-modulo-12 | Steps on a clock
Let $1 \le k \le n$. Adding $k$ modulo $n$ cuts the residues into $\gcd(n, k)$ circles with $\frac{n}{\gcd(n, k)}$ members each.
:::

For let $d = \gcd(n, k)$. Then $n$ divides $mk$ exactly when $\frac nd$ divides $m\frac kd$, and so exactly when $\frac nd$ divides $m$, since $\frac nd$ and $\frac kd$ have no common divisor greater than $1$. So the residue $k$ has the order $\frac nd$. This is the length of each circle, and there are $n$ residues.

::live grp-foundations/own-circles

::drills cut-into-circles

## Where cancelling was needed

Now double modulo $12$, and take all twelve residues. They do not form a group under multiplication, and $2$ has no inverse.

:::pause
Follow the arrows from $1$. What is different now?
+++
One comes to $2$, $4$, $8$, and then to $16 = 4$. One is back at $4$, but never again at $1$. The walk [has a tail][^tail].
:::

[^tail]: ![tail]
  Another example of the same kind: doubling modulo $10$. On the left the walk from $5$, on the right the walk from $1$. Where the tail meets the circle, two arrows end.

As $2$ has no inverse modulo $12$, one cannot conclude from $2x = 2y$ that $x = y$, and two arrows can end at the same place. In a group exactly one arrow ends at each place, for $gx = y$ has exactly one solution $x$. So no walk has a tail, and in a finite group there are only circles.

::live grp-foundations/own-circles show=all

::drills arrows-with-tails

## Large powers

The equation $g^{|G|} = e$ looks modest. But it shortens large calculations.

:::pause
What is the remainder of $7^{50}$ on division by $15$?
+++
The group of the residues $1, 2, 4, 7, 8, 11, 13, 14$ has $8$ elements, so $7^8 = 1$. As $50 = 6 \cdot 8 + 2$, we get $7^{50} = 7^2 = 49 = 4$ modulo $15$.
:::

We did not have to know the order of $7$. It is enough to know the size of the group.

::drills large-powers

## Groups of prime order

:::pause
Let $G$ have a prime number $p$ of elements, and let $g \neq e$. Into which circles does multiplication by $g$ cut the group?
+++
The order of $g$ divides $p$ and is not $1$. So it is $p$, and there is only one circle. It contains $e$, so it consists of the powers of $g$. So every element of $G$ is a power of $g$.
:::

So in a group of prime order the walk of every element other than $e$ goes through the whole group. Different elements can visit it in a different sequence. A group that consists of the powers of one element is called *cyclic*. Such a group is abelian, since $g^ig^j = g^{i+j} = g^jg^i$.

::drills two-facts-one-order

## Does every divisor occur?

Every order that occurs divides $|G|$. Does every divisor of $|G|$ occur as an order?

:::atom grp.foundations.false-element-of-group-order | Not every divisor
*"A group of order $n$ has an element of order $n$."*

The group $S_3$ has order $6$. Its elements have the orders $1, 2, 2, 2, 3, 3$. There is no element of order $6$.
:::

If there is an element of order $n = |G|$, its powers are already the whole group, and $G$ is cyclic. Conversely, if $G$ consists of the powers of $g$, then $|g| = |G|$. So $S_3$ is not cyclic.

But in $S_3$ the orders $2$ and $3$ occur. Perhaps every divisor *smaller* than $|G|$ is an order?

:::atom grp.foundations.false-order-divisible-by-four-gives-order-four | Not even the smaller ones
*"If $4$ divides $|G|$, then $G$ has an element of order $4$."*

Take the four symmetries of a rectangle that is not a square: to do nothing, the half turn, and two reflections. Each of them, done twice, does nothing. So there is no element of order $4$.
:::

Here $4$ is $|G|$ itself. So this group does not yet answer the question about smaller divisors.

:::pause no
Has every group with eight elements an element of order $4$?
+++
Take the sequences of three zeros and ones, and add them place by place modulo $2$. This group has $8$ elements, and each sequence added to itself gives the zero sequence. So no element has order $4$.
:::

It is known that every *prime* that divides $|G|$ is the order of some element. This is Cauchy's theorem. It needs another idea, since our circles do not tell in general which orders occur.

::drills what-the-size-says

## What to take with you

- If a finite set is cut into parts of equal size, this size divides the number of all elements. So look for a way to cut.
- To see that all circles are equally long, cancel the starting point.
- To find $g^k$ in a finite group, replace $k$ by its remainder on division by $|G|$.
- "The order divides $|G|$" excludes orders. It does not say that an order occurs.

:::write whole-proof proof | A proof from memory
Let $G$ be a finite group and $g$ an element of $G$. Prove that the order of $g$ divides the number of elements of $G$.
+++ hint
Begin at any $x$ in $G$ and multiply by $g$ from the left again and again. How many elements do you meet? What if two of these walks have an element in common?
+++
As $G$ is finite, $g$ has a finite order $n$. For $x$ in $G$ let $C(x)$ be the set of all $g^ix$ with $i$ in $\mathbb{Z}$. By cancelling $x$ we see that $g^ix = g^jx$ exactly when $g^i = g^j$, that is, when $n$ divides $i - j$. So $C(x)$ has exactly the $n$ elements $x, gx, \ldots, g^{n-1}x$.

If $C(x)$ and $C(y)$ have an element $g^ix = g^jy$ in common, then $y = g^{i-j}x$. So each $g^ky = g^{k+i-j}x$ lies in $C(x)$, and in the same way $C(x)$ is contained in $C(y)$. So two of these sets are equal or have no common element. As $x$ lies in $C(x)$, they cover $G$. So $G$ is cut into parts with $n$ elements each, and $n$ divides $|G|$.
:::

## Problems

In the first and in the second problem the *units* modulo $n$ are the residues that have no common divisor with $n$ except $1$. They form a group under multiplication. In the second one $\bar a$ is the remainder of $a$ on division by $n$. In the third problem you may use Cauchy's theorem.

::problem x.grp.foundations.order-of-element.03

::problem x.grp.foundations.order-of-power.11

::problem x.grp.foundations.exponents.13

::problem x.grp.foundations.exponents.14
