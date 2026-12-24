---
id: dev.grp.classification.order-statistics.counting-orders
title: Which numbers tell two groups apart?
status: draft
commission: telling-apart in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows the groups with at most fifteen elements: how far one gets by counting the elements of each
  order. Up to order fifteen this settles everything, and at sixteen it fails. The reader learns to say what an
  agreement of numbers proves, and what it does not.
assumes:
  - {atom: grp.classification.order-up-to-15, capability: apply}
  - {atom: grp.classification.standard-invariants, capability: apply}
  - {atom: grp.products.order-in-product, capability: apply}
---

Somebody has examined two groups with sixteen elements. In both there are one element of order $1$, three of order $2$ and twelve of order $4$. Are the two groups isomorphic?

If they are, an isomorphism carries each element to one of the same order. So the numbers agree. Here they do agree. Does this say that there is an isomorphism?

:::pause
Before you look at groups with sixteen elements, look at groups with eight. In the group $D_4$ of the symmetries of a square and in the group $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ of the quaternions, with $i^2 = j^2 = k^2 = -1$, count the elements of each order.
+++
In $D_4$ there are $e$, the half turn and the four reflections with order $2$, and two quarter turns with order $4$. So the numbers for the orders $1$, $2$ and $4$ are $1$, $5$ and $2$.

In $Q_8$ only $-1$ has order $2$. The other six have order $4$. The numbers are $1$, $1$ and $6$.
:::

So here the counting tells the two groups apart. This is worth noting, since other numbers do not.

:::atom grp.classification.false-agreeing-invariants-isomorphic | Three things that agree
*Two groups that are not commutative, have equally many elements, and have centres with equally many elements, are isomorphic.*

This is false. $D_4$ and $Q_8$ have eight elements each, neither is commutative, and both have a centre with two elements. But $D_4$ has five elements of order $2$, and $Q_8$ has one.
:::

A number that is the same for isomorphic groups is called an *invariant*. If an invariant differs, the groups are not isomorphic. If it agrees, one knows nothing yet.

## Counting all orders

The numbers of elements of each order together are called the *order statistics* of a finite group. Here they are for the groups with twelve elements. $C_n$ is a cyclic group with $n$ elements, $D_6$ is the group of the symmetries of a regular hexagon, $\mathrm{Dic}_3$ is the dicyclic group, and $A_4$ is the group of the even permutations of four things.

:::atom grp.zoo.eg-order-statistics-of-order-12 | Five rows
| | $1$ | $2$ | $3$ | $4$ | $6$ | $12$ |
|---|---|---|---|---|---|---|
| $C_{12}$ | $1$ | $1$ | $2$ | $2$ | $2$ | $4$ |
| $C_6 \times C_2$ | $1$ | $3$ | $2$ | $0$ | $6$ | $0$ |
| $D_6$ | $1$ | $7$ | $2$ | $0$ | $2$ | $0$ |
| $\mathrm{Dic}_3$ | $1$ | $1$ | $2$ | $6$ | $2$ | $0$ |
| $A_4$ | $1$ | $3$ | $8$ | $0$ | $0$ | $0$ |
:::

No two rows agree. It is known that every group with twelve elements is one of these five. So now an agreement does prove something.

:::pause
A group has twelve elements, and exactly six of them have order $4$. Which group is it? What did you use?
+++
It is $\mathrm{Dic}_3$. We used that the list of the five groups is complete, and that only one row has a $6$ under $4$.
:::

One does not need all the numbers. [Two of them][^map] are enough here: how many elements of order $2$ there are, and the largest order of an element.

[^map]: ![map]
  The groups with eight elements (dark) and with twelve (green). To the right is the number of elements of order $2$, upwards the largest order of an element. No two groups lie on the same point.

:::atom grp.classification.false-involutions-complete-on-order-8 | One number for the order eight
*Two groups with eight elements that have equally many elements of order $2$ are isomorphic.*

This is false. In $C_8$ and in $Q_8$ there is one element of order $2$. For the three other groups with eight elements the numbers are $3$, $5$ and $7$. So only for the number $1$ a second question is needed.
:::

## Up to fifteen

:::atom grp.classification.order-statistics-complete-up-to-15 | Enough up to fifteen
Two groups with at most $15$ elements that have the same order statistics are isomorphic.
:::

:::atom grp.classification.order-statistics-complete-up-to-15.proof-compare-rows | Compare the rows
The sum of all the numbers is the number of elements. So the two groups have the same order $n$, and both are in the list of the groups with at most $15$ elements. We compare the groups in the list that have the same order.

For $n = 1$, $2$, $3$, $5$, $7$, $11$, $13$ and $15$ there is only one group.

For the other $n$ look at the pair (number of elements of order $2$, largest order of an element).

| $n$ | pairs |
|---|---|
| $4$ | $C_4$: $(1, 4)$, $V_4$: $(3, 2)$ |
| $6$ | $C_6$: $(1, 6)$, $S_3$: $(3, 3)$ |
| $8$ | $C_8$: $(1, 8)$, $C_4 \times C_2$: $(3, 4)$, $C_2 \times C_2 \times C_2$: $(7, 2)$, $D_4$: $(5, 4)$, $Q_8$: $(1, 4)$ |
| $9$ | $C_9$: $(0, 9)$, $C_3 \times C_3$: $(0, 3)$ |
| $10$ | $C_{10}$: $(1, 10)$, $D_5$: $(5, 5)$ |
| $12$ | $C_{12}$: $(1, 12)$, $C_6 \times C_2$: $(3, 6)$, $D_6$: $(7, 6)$, $\mathrm{Dic}_3$: $(1, 6)$, $A_4$: $(3, 3)$ |
| $14$ | $C_{14}$: $(1, 14)$, $D_7$: $(7, 7)$ |

In no row does a pair appear twice.
:::

The proof has two parts of different kinds. That the pairs differ is a small calculation. That the list is complete is the work of a whole theory, and without it the statement could not be proved in this way.

## Sixteen

Now back to the two groups at the beginning. Take the group $C_4 \times C_4$ of pairs of residues modulo $4$, and the group $C_2 \times Q_8$.

:::pause
Count the elements of order $2$ in both groups. For this, find the elements whose square is the identity.
+++
In $C_4 \times C_4$ twice $(x, y)$ is $(0, 0)$ exactly when $x$ and $y$ are $0$ or $2$. These are four elements, and one is the identity. So three have order $2$.

In $C_2 \times Q_8$ the square of $(c, q)$ is the identity exactly when $q = \pm 1$. Again these are four elements, and three have order $2$.

In both groups the fourth power of each element is the identity. So the other twelve have order $4$.
:::

The numbers are those from the beginning. But one group is commutative, and the other is not.

:::atom grp.zoo.smallest-equal-order-statistics | The first failure
The groups $C_4 \times C_4$ and $C_2 \times Q_8$ have the same order statistics, and they are not isomorphic. For groups with fewer than $16$ elements this does not happen.
:::

So which number does tell them apart? In a commutative group one can count that all pairs of elements commute. There is also a number that looks at each element alone, as the order does. [Which elements are squares?][^squares]

[^squares]: ![squares]
  The sixteen elements of $C_4 \times C_4$ and of $C_2 \times Q_8$. The green dots are squares of elements.

:::pause
How many squares are there in the two groups?
+++
In $C_4 \times C_4$ the doubles are the pairs of $0$ and $2$. There are four. In $C_2 \times Q_8$ a square is $(0, 1)$ or $(0, -1)$, if we write $C_2$ as the residues modulo $2$. There are two.

In $C_4 \times C_4$ each square is the square of four elements. In $C_2 \times Q_8$ the element $(0, 1)$ is the square of four elements, and $(0, -1)$ of twelve.
:::

The order statistics know *how many* elements have order $4$. They do not know how the squares of these elements are distributed over the elements of order $2$.

## What to take with you

- A different number proves that two groups are not isomorphic. Equal numbers prove nothing by themselves.
- Equal numbers prove an isomorphism if one has a complete list, and no two groups in the list share these numbers.
- If all your numbers agree, ask what they do not see. Then look for a number that sees it.

## Problems

An *involution* is an element of order $2$. Two elements $x$ and $gxg^{-1}$ are called conjugate, and the elements that are conjugate to $x$ form its *conjugacy class*. In the last problem the *centre* consists of the elements that commute with all others.

::problem x.grp.classification.order-8.03

::problem x.grp.classification.five-groups-of-order-12.05

::problem x.grp.classification.what-classifying-means.13

::problem x.grp.classification.orders-16-to-31-and-counting.05
