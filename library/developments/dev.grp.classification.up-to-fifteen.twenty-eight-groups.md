---
id: dev.grp.classification.up-to-fifteen.twenty-eight-groups
title: What are the groups of order up to fifteen?
status: draft
commission: up-to-fifteen in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows Lagrange's theorem, normal subgroups and the Sylow counts: a complete list of the groups with
  at most fifteen elements. Most orders are settled by a general theorem. The orders eight and twelve need a closer
  look, and each brings a group that is easy to overlook.
assumes:
  - {atom: grp.cosets.index-two-normal, capability: apply}
  - {atom: grp.pgroups.order-p-squared-classification, capability: state}
  - {atom: grp.sylow.order-pq, capability: state}
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.classification.order-p-squared-q-scheme, capability: read}
---

How many groups are there with at most fifteen elements? Two groups count as one if they are isomorphic, that is, if one gets the second from the first by renaming the elements.

Several orders are quickly done. A group with one element is trivial. If the order is a prime, any element other than $e$ generates the group, so the group is cyclic. This settles $2$, $3$, $5$, $7$, $11$ and $13$, with one group each. For the square of a prime $p$ there are two groups, $C_{p^2}$ and $C_p \times C_p$. This settles $4$ and $9$. (Here $C_n$ is a cyclic group with $n$ elements.) And a group with $15$ elements is cyclic.

:::atom grp.classification.false-one-group-iff-prime | One group only for primes
*If $n > 1$ and there is only one group with $n$ elements, then $n$ is a prime.*

This is false. The number $15$ is not a prime, and there is only one group with $15$ elements. The groups $C_3 \times C_5$ and $C_{15}$ look different, but they are isomorphic, since $3$ and $5$ have no common divisor except $1$.
:::

The orders $6$, $8$, $10$, $12$ and $14$ are left.

## Twice a prime

Let $p$ be an odd prime. You know two groups with $2p$ elements, the cyclic group $C_{2p}$ and the group $D_p$ of the symmetries of a regular polygon with $p$ corners. For $p = 3$ the second one is $S_3$. Are there more?

:::atom grp.classification.order-2p | Two groups
Let $p$ be an odd prime. A group with $2p$ elements is isomorphic to $C_{2p}$ or to $D_p$, and not to both.
:::

:::atom grp.classification.order-2p.proof-count-involutions | Look at the other half
By Cauchy's theorem there is an element $a$ of order $p$. Let $A = \langle a \rangle$. It is [one half of the group][^halves].

A second subgroup $Q$ of order $p$ would have only $e$ in common with $A$. Then the products of an element of $A$ and one of $Q$ would be $p^2$ different elements, and $p^2 > 2p$. So $A$ contains all elements of order $p$.

An element outside $A$ therefore has order $2$ or $2p$. If one of them has order $2p$, the group is cyclic.

Otherwise all of them have order $2$. Let $b$ be one of them. Then $ab$ is also outside $A$, so $abab = e$, and $bab^{-1} = bab = a^{-1}$. So the elements are the $a^i$ and $a^ib$, and one calculates with them as with the turns and reflections of the polygon.

In $D_p$ there are $p$ reflections, and in $C_{2p}$ there is only one element of order $2$.
:::

[^halves]: ![halves]
  The group $D_5$. The turns form one half, and all five elements in the other half have order $2$.

So there are two groups for each of the orders $6$, $10$ and $14$.

## Eight

Let $G$ have $8$ elements. The order of an element is $1$, $2$, $4$ or $8$. Let $m$ be the largest order that occurs.

If $m = 8$, then $G = C_8$.

:::pause
Let $m = 2$. So $x^2 = e$ for all $x$. Why is $G$ commutative, and what is $G$?
+++
From $xyxy = e$ we get $xy = y^{-1}x^{-1} = yx$, since each element is its own inverse.

Choose $x \neq e$, then $y$ outside $\lbrace e, x \rbrace$, then $z$ outside $\lbrace e, x, y, xy \rbrace$. The eight products $x^iy^jz^k$ with exponents $0$ and $1$ are different, and they multiply like triples of residues modulo $2$. So $G = C_2 \times C_2 \times C_2$.
:::

Now let $m = 4$, and let $a$ have order $4$. The subgroup $A = \langle a \rangle$ has index $2$. So it is normal, and the square of every element lies in it. Choose $b$ outside $A$. Then the eight elements are the $a^i$ and the $a^ib$. To calculate with them [one needs only two facts][^fork]: what $bab^{-1}$ is, and what $b^2$ is.

[^fork]: ![fork]
  The groups with eight elements, first by the largest order $m$ of an element, then by $bab^{-1}$, then by $b^2$.

:::pause
Which values are possible for $bab^{-1}$ and for $b^2$?
+++
$bab^{-1}$ lies in $A$ and has order $4$ like $a$. So it is $a$ or $a^{-1}$.

$b^2$ lies in $A$. If it were $a$ or $a^{-1}$, it would have order $4$, and $b$ would have order $8$. So it is $e$ or $a^2$.
:::

If $bab^{-1} = a$, the group is commutative. If moreover $b^2 = a^2$, replace $b$ by $ab$. This is also outside $A$, and $(ab)^2 = a^2b^2 = a^4 = e$. So we may assume $b^2 = e$, and the group is $C_4 \times C_2$.

If $bab^{-1} = a^{-1}$, such a replacement does not help. All elements outside $A$ have the same square:
$$(a^ib)^2 = a^i \cdot ba^ib^{-1} \cdot b^2 = a^i a^{-i} b^2 = b^2 .$$

So here the two values of $b^2$ belong to different groups.

:::atom grp.classification.nonabelian-order-8 | Two groups that are not commutative
Let $G$ have $8$ elements and not be commutative. Then $G$ has an element $a$ of order $4$, and $bab^{-1} = a^{-1}$ for every $b$ outside $\langle a \rangle$.

If one of these elements $b$ has order $2$, then all four have, and $G$ is isomorphic to $D_4$.

Otherwise $b^2 = a^2$ for all of them, and $G$ is isomorphic to $Q_8$.
:::

The first is the group of the symmetries of a square. Does the second one exist?

:::atom grp.classification.pair-d4-and-q8 | The square and the quaternions
In $D_4$ let $a$ be a quarter turn and $b$ a reflection. Then $bab^{-1} = a^{-1}$ and $b^2 = e$.

The group $Q_8$ consists of $\pm 1$, $\pm i$, $\pm j$ and $\pm k$. Here $\pm 1$ commute with everything, $i^2 = j^2 = k^2 = -1$, and $ij = k = -ji$. Let $a = i$ and $b = j$. Then $jij^{-1} = -i = i^{-1}$, and $j^2 = -1 = i^2$.
:::

:::atom grp.classification.order-8 | Five groups
A group with $8$ elements is isomorphic to exactly one of $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$.
:::

:::pause
We have shown that there are no others. How do you see that no two of these five are isomorphic? Count the elements of order $2$.
+++
The numbers are $1$, $3$, $7$, $5$ and $1$. Only $C_8$ and $Q_8$ agree. One of them is commutative, and the other is not.
:::

## Twelve

For the order $12 = 2^2 \cdot 3$ one can use the plan for the orders $p^2q$. Either the group has one subgroup of order $3$, or it has four, since their number divides $4$ and leaves the remainder $1$ on division by $3$.

:::atom grp.classification.order-12-normal-sylow | One or four
A group with $12$ elements has one subgroup of order $3$, or it has four and is isomorphic to $A_4$.
:::

Here $A_4$ is the group of the even permutations of four things. Four things are at hand, the four subgroups of order $3$.

:::atom grp.classification.order-12-normal-sylow.proof-act-on-sylow-3-subgroups | Permute the four subgroups
Let $G$ have four subgroups of order $3$. For $g$ in $G$ the map $H \mapsto gHg^{-1}$ permutes them. This gives a homomorphism from $G$ to the group $S_4$ of all permutations of four things.

By Sylow's theorem each of the four can be carried to each other one. So by the orbit-stabiliser theorem the elements $g$ with $gHg^{-1} = H$ form a subgroup with $12 : 4 = 3$ elements. It contains $H$, so it is $H$.

If $g$ leaves all four subgroups where they are, it lies in all four. So $g = e$, and the homomorphism is injective.

So $G$ is isomorphic to a subgroup of $S_4$ with $12$ elements. It has index $2$, and so it contains the squares of all permutations. Each three-cycle $c$ is a square, $c = (c^2)^2$. So the subgroup contains all three-cycles. They generate $A_4$, which has $12$ elements too.
:::

If there is one subgroup $\langle a \rangle$ of order $3$, it is normal. Each element of a subgroup $H$ of order $4$ commutes with $a$ or inverts it, and $H$ is $C_4$ or $V_4 = C_2 \times C_2$. This gives four groups.

:::atom grp.classification.order-12 | Five groups
A group with $12$ elements is isomorphic to exactly one of the following.

| | subgroups of order $3$ | subgroups of order $4$ | commutative |
|---|---|---|---|
| $A_4$ | four | $V_4$ | no |
| $C_{12}$ | one | $C_4$ | yes |
| $\mathrm{Dic}_3$ | one | $C_4$ | no |
| $C_6 \times C_2$ | one | $V_4$ | yes |
| $D_6$ | one | $V_4$ | no |
:::

No two rows of the table agree, so no two of the groups are isomorphic. The *dicyclic group* $\mathrm{Dic}_3$ is the one that is easy to overlook. It is to $D_6$ what $Q_8$ is to $D_4$.

:::atom grp.classification.pair-d6-and-dic3 | The hexagon and its shadow
Both groups are generated by an element $a$ of order $6$ and an element $b$ with $bab^{-1} = a^{-1}$.

In $D_6$, the group of the symmetries of a regular hexagon, $a$ is a turn by $60°$ and $b$ a reflection. So $b^2 = e$.

In $\mathrm{Dic}_3$ we have $b^2 = a^3$. One finds this group among the complex $2 \times 2$ matrices. Let $\omega$ be a complex number with $\omega^3 = -1$ and $\omega \neq -1$, and let
$$a = \begin{pmatrix} \omega & 0 \\ 0 & \omega^{-1} \end{pmatrix}, \qquad b = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} .$$
:::

:::pause
How many elements of order $2$ do the two groups have?
+++
As for the order $8$, all elements $a^ib$ have the same square $b^2$. In $D_6$ the six reflections have order $2$, and so has $a^3$. These are seven. In $\mathrm{Dic}_3$ the six elements $a^ib$ have order $4$. So there is only one, $a^3$.
:::

:::atom grp.classification.eg-a4-not-d6 | A gap in $A_4$
The group $D_6$ has a subgroup of order $6$, for example the six turns. The group $A_4$ has none.

For such a subgroup would have index $2$, and it would contain all squares. Every three-cycle is a square, as we have seen, and there are eight of them. These are too many.
:::

So $A_4$ shows that a group need not have a subgroup for every divisor of its order.

## The list

:::atom grp.classification.order-up-to-15 | Twenty-eight groups
Up to isomorphism these are all groups with at most $15$ elements.

| order | groups |
|---|---|
| $1$, $2$, $3$, $5$, $7$, $11$, $13$, $15$ | the cyclic group |
| $4$ | $C_4$, $V_4$ |
| $6$ | $C_6$, $S_3$ |
| $8$ | $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$, $Q_8$ |
| $9$ | $C_9$, $C_3 \times C_3$ |
| $10$ | $C_{10}$, $D_5$ |
| $12$ | $C_{12}$, $C_6 \times C_2$, $A_4$, $D_6$, $\mathrm{Dic}_3$ |
| $14$ | $C_{14}$, $D_7$ |
:::

[Twenty of them][^list] are commutative. Among the other eight, $Q_8$ is special. Each of its subgroups other than $\lbrace 1 \rbrace$ contains $-1$. So it has no two subgroups other than $\lbrace 1 \rbrace$ that meet only in $1$, and it cannot be put together from a normal subgroup and a second subgroup, as we did for the order $12$.

[^list]: ![list]
  One dot for each group, above its order. The hollow dots are the groups that are not commutative.

## What to take with you

- Find a large cyclic or normal subgroup first. Then ask what an element outside it does by conjugation, and what its powers are.
- A subgroup of index $2$ contains all squares.
- If a group has a few subgroups that are conjugate to each other, let the group permute them. In this way one recognises it as a group of permutations.
- In a list of groups give for each two of them a property in which they differ.

## Problems

$\operatorname{Aut}(G)$ is the group of the automorphisms of $G$, and $\operatorname{Inn}(G)$ consists of the automorphisms $x \mapsto gxg^{-1}$ with $g$ in $G$. The centre $Z(G)$ consists of the elements that commute with all others, and a subgroup is *trivial* if it is $\lbrace e \rbrace$. Permutations are multiplied from right to left.

::problem x.grp.classification.list-up-to-15.01

::problem x.grp.classification.list-up-to-15.03

::problem x.grp.classification.order-8.07

::problem x.grp.classification.list-up-to-15.07

::problem x.grp.classification.list-up-to-15.10
