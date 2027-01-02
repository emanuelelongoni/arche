---
id: dev.grp.classification.up-to-fifteen.twenty-eight-groups
title: What are the groups of order up to fifteen?
status: draft
commission: up-to-fifteen in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows Lagrange's theorem, normal subgroups and Sylow's theorems: a complete list of the groups with
  at most fifteen elements. Most orders are settled by a general theorem. The orders eight and twelve need a closer
  look, and each brings a group that is easy to overlook.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.cosets.index-two-normal, capability: apply}
  - {atom: grp.pgroups.order-p-squared-classification, capability: state}
  - {atom: grp.sylow.order-pq, capability: state}
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.existence, capability: apply}
  - {atom: grp.sylow.conjugacy, capability: apply}
  - {atom: grp.actions.cauchy, capability: apply}
  - {atom: grp.classification.order-p-squared-q-scheme, capability: read}
---

How many groups are there with at most fifteen elements? Two groups count as one if they are isomorphic, that is, if one gets the second from the first, with its multiplication, by renaming the elements. When we say below that a group *is* $C_8$ or $D_4$, we mean that it is isomorphic to it.

:::write guess short | A guess
How many groups with at most fifteen elements do you expect in all, and how many that are not commutative? For which numbers of elements will there be the most?
:::

Several orders are quickly done. A group with one element is trivial. If the order is a prime, any element other than $e$ generates the group, so the group is cyclic. This settles $2$, $3$, $5$, $7$, $11$ and $13$, with one group each. It is known that for the square of a prime $p$ there are two groups, $C_{p^2}$ and $C_p \times C_p$. This settles $4$ and $9$. (Here $C_n$ is a cyclic group with $n$ elements.) It is also known that a group with $15$ elements is cyclic. The Sylow counts leave only one subgroup of order $3$ and one of order $5$. Together these have seven elements, and all elements of the orders $1$, $3$ and $5$ are among them. So each of the other eight has order $15$.

:::atom grp.classification.false-one-group-iff-prime | One group only for primes
*If $n > 1$ and there is only one group with $n$ elements, then $n$ is a prime.*

This is false. The number $15$ is not a prime, and there is only one group with $15$ elements. The groups $C_3 \times C_5$ and $C_{15}$ look different, but they are isomorphic, since $3$ and $5$ have no common divisor except $1$. For then a pair of generators has order $15$.
:::

The orders $6$, $8$, $10$, $12$ and $14$ are left.

## Twice a prime

Let $p$ be an odd prime. You know two groups with $2p$ elements, the cyclic group $C_{2p}$ and the group $D_p$ of the symmetries of a regular polygon with $p$ corners. For $p = 3$ the second one is $S_3$. Are there more?

:::atom grp.classification.order-2p | Two groups
Let $p$ be an odd prime. A group with $2p$ elements is isomorphic to $C_{2p}$ or to $D_p$, and not to both.
:::

:::atom grp.classification.order-2p.proof-count-involutions | Look at the other half
By Cauchy's theorem there is an element $a$ of order $p$. Let $A = \langle a \rangle$. It is [one half of the group][^halves].

A second subgroup $Q$ of order $p$ would have only $e$ in common with $A$. Then the products of an element of $A$ and one of $Q$ would be $p^2$ different elements. For if $xy = x'y'$ with $x, x'$ in $A$ and $y, y'$ in $Q$, then $x'^{-1}x = y'y^{-1}$ lies in both, so it is $e$. But $p^2 > 2p$. So $A$ contains all elements of order $p$.

An element outside $A$ therefore has order $2$ or $2p$. If one of them has order $2p$, the group is cyclic.

Otherwise all of them have order $2$. Let $b$ be one of them. Then $ab$ is also outside $A$, so $abab = e$, and $bab^{-1} = bab = a^{-1}$. So the $2p$ elements are the $a^i$ and $a^ib$ with $0 \le i < p$, and $ba^i = a^{-i}b$. By this rule and $b^2 = e$ one can multiply any two of them. The turns and reflections of the polygon follow the same rules, since a reflection inverts each turn.

In $D_p$ there are $p$ reflections, and in $C_{2p}$ there is only one element of order $2$.
:::

::drills the-other-half

[^halves]: ![halves]
  The group $D_5$. The turns form one half. The arrows between them lead from $x$ to $ax$, where $a$ is the turn by one fifth of a circle. All five elements in the other half have order $2$.

So there are two groups for each of the orders $6$, $10$ and $14$.

## Eight

Let $G$ have $8$ elements. The order of an element is $1$, $2$, $4$ or $8$. Let $m$ be the largest order that occurs.

If $m = 8$, then $G = C_8$.

:::pause
Let $m = 2$. So $x^2 = e$ for all $x$. Why is $G$ commutative, and what is $G$?
+++
From $xyxy = e$ we get $xy = y^{-1}x^{-1} = yx$, since each element is its own inverse.

Choose $x \neq e$, then $y$ outside $\lbrace e, x \rbrace$, then $z$ outside $\lbrace e, x, y, xy \rbrace$, which is a subgroup. So no product of $z$ with one of these four is among the four. The eight products $x^iy^jz^k$ with exponents $0$ and $1$ are therefore different, and they multiply like triples of residues modulo $2$. So $G = C_2 \times C_2 \times C_2$.
:::

Now let $m = 4$, and let $a$ have order $4$. The subgroup $A = \langle a \rangle$ has index $2$. So it is normal. Choose $b$ outside $A$. Then the eight elements are the $a^i$ and the $a^ib$. To calculate with them one needs only two facts: what $bab^{-1}$ is, and what $b^2$ is. For with $bab^{-1} = a^r$ one has $ba^i = a^{ri}b$, so one can write each product as $a^i$ or $a^ib$ again.

:::pause
Which values are possible for $bab^{-1}$ and for $b^2$?
+++
$bab^{-1}$ lies in $A$ and has order $4$ like $a$. So it is $a$ or $a^{-1}$.

$b^2$ lies in $A$, since [a subgroup of index $2$ contains the square of every element](/atom/grp.cosets.index-two-contains-squares): in the group $G/A$ of order $2$ every square is the identity. If $b^2$ were $a$ or $a^{-1}$, it would have order $4$, and $b$ would have order $8$, but $m = 4$. So it is $e$ or $a^2$.
:::

If $bab^{-1} = a$, the group is commutative. If moreover $b^2 = a^2$, replace $b$ by $ab$. This is also outside $A$, and $(ab)^2 = a^2b^2 = a^4 = e$. So we may assume $b^2 = e$, and the group is $C_4 \times C_2$.

If $bab^{-1} = a^{-1}$, such a replacement does not help. All elements outside $A$ have the same square:
$$(a^ib)^2 = a^i \cdot ba^ib^{-1} \cdot b^2 = a^i a^{-i} b^2 = b^2 .$$

So the group has five elements of order $2$ if $b^2 = e$, [and only one][^minus] if $b^2 = a^2$. Here the two values belong to [different groups][^fork].

[^minus]: ![minus]
  The light dots are $e$ and $a^2$. Each of the other six elements is joined to its square. On the left $b^2 = e$, on the right $b^2 = a^2$.

[^fork]: ![fork]
  The groups with eight elements, first by the largest order $m$ of an element, then by $bab^{-1}$, then by $b^2$. For $bab^{-1} = a$ both values of $b^2$ lead to the same group.

:::atom grp.classification.nonabelian-order-8 | Two groups that are not commutative
Let $G$ have $8$ elements and not be commutative. Then $G$ has an element of order $4$. Let $a$ be any such element. Then $bab^{-1} = a^{-1}$ for every $b$ outside $\langle a \rangle$.

If one of these four elements $b$ has order $2$, then all four have, and $G$ is isomorphic to $D_4$.

Otherwise $b^2 = a^2$ for all of them, and $G$ is isomorphic to the *quaternion group* $Q_8$, which is described below.
:::

The first is the group of the symmetries of a square. Does the second one exist?

:::atom grp.classification.pair-d4-and-q8 | The square and the quaternions
In $D_4$ let $a$ be a quarter turn and $b$ a reflection. Then $bab^{-1} = a^{-1}$ and $b^2 = e$.

The group $Q_8$ consists of $\pm 1$, $\pm i$, $\pm j$ and $\pm k$. Here $\pm 1$ commute with everything, $i^2 = j^2 = k^2 = -1$, and $ij = k = -ji$. Let $a = i$ and $b = j$. Then $jij^{-1} = -i = i^{-1}$, and $j^2 = -1 = i^2$.
:::

That such a multiplication exists one sees from matrices. Over the complex numbers take
$$i = \begin{pmatrix} \sqrt{-1} & 0 \\ 0 & -\sqrt{-1} \end{pmatrix}, \qquad j = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad k = ij .$$
Here $1$ is the identity matrix. One calculates $i^2 = j^2 = -1$ and $ji = -ij$. So $k^2 = ijij = -i^2j^2 = -1$. The eight matrices $\pm 1$, $\pm i$, $\pm j$ and $\pm k$ are different. By the three rules the product of any two of them is again one of them, and so is the inverse of each.

:::atom grp.classification.order-8 | Five groups
A group with $8$ elements is isomorphic to exactly one of $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$.
:::

:::pause
We have shown that there are no others. How do you see that no two of these five are isomorphic?
+++
Count the elements of order $2$. The numbers are $1$, $3$, $7$, $5$ and $1$. Only $C_8$ and $Q_8$ agree. One of them is commutative, and the other is not.
:::

::drills eight

## Twelve

Let $G$ have $12 = 2^2 \cdot 3$ elements. By Sylow's theorems it has a subgroup of order $3$, and either one or four of them, since their number divides $4$ and leaves the remainder $1$ on division by $3$.

:::atom grp.classification.order-12-normal-sylow | One or four
A group with $12$ elements has one subgroup of order $3$, or it has four and is isomorphic to $A_4$.
:::

Here $A_4$ is the group of the even permutations of four things. Besides $e$ it has eight three-cycles, two for each thing that stays in its place, and three products of two disjoint exchanges. Four things are at hand, the four subgroups of order $3$. We [let the group permute them][^tetra]. This is the technique of [acting on subgroups by conjugation](/atom/tech.act-by-conjugation-on-subgroups).

[^tetra]: ![tetra]
  A turn of a regular tetrahedron by a third of a circle, about the axis (drawn schematically) through one corner (light dot) and the middle of the opposite face. It leaves this corner in its place and moves the three others round. Each corner stands for the subgroup of the turns about its axis.

:::atom grp.classification.order-12-normal-sylow.proof-act-on-sylow-3-subgroups | Permute the four subgroups
Let $G$ have four subgroups of order $3$. For $g$ in $G$ the map $H \mapsto gHg^{-1}$ permutes them. This gives a homomorphism from $G$ to the group $S_4$ of all permutations of four things.

By Sylow's theorem each of the four can be carried to each other one by such a map. So by the orbit-stabiliser theorem the elements $g$ with $gHg^{-1} = H$ form a subgroup with $12/4 = 3$ elements. It contains $H$, so it is $H$.

If $g$ leaves all four subgroups where they are, it lies in all four. Two different subgroups of order $3$ have only $e$ in common. So $g = e$, and the homomorphism is injective.

So $G$ is isomorphic to a subgroup of $S_4$ with $12$ elements. It has index $2$ in $S_4$, and so it contains the squares of all permutations. Each three-cycle $c$ is a square, $c = (c^2)^2$. So the subgroup contains all eight three-cycles. So does $A_4$, which has $12$ elements too. The elements that lie in both form a subgroup. It has at least nine elements, and its order divides $12$. So it has $12$ elements, and the two are equal.
:::

:::note
*Another way in.* One can also count: four subgroups of order $3$ contain eight elements of order $3$, and four elements are left over. A subgroup of order $4$ exists by Sylow's theorem, and it contains no element of order $3$. So it consists of these four elements, and it is the only one. This is shorter and leads to a normal subgroup, but it does not yet name the group. To permute the four subgroups leads at once to the name of the group.
:::

Now let there be only one subgroup $\langle c \rangle$ of order $3$. It is normal. Let $K$ be a subgroup of order $4$, which exists by Sylow's theorem. It has only $e$ in common with $\langle c \rangle$. So the twelve products of a power of $c$ and an element of $K$ are different, and they are all of $G$. Each element $k$ of $K$ commutes with $c$ or inverts it, since $kck^{-1}$ is $c$ or $c^{-1}$. If one knows $K$ and which of its elements invert $c$, one can multiply any two of the products. And $K$ is $C_4$ or $V_4 = C_2 \times C_2$.

Let $K = C_4$, and let $b$ generate $K$. If $b$ commutes with $c$, then $cb$ has order $12$, and $G = C_{12}$. If $b$ inverts $c$, we get a group that is called the *dicyclic group* $\mathrm{Dic}_3$. In this case $b^2$ commutes with $c$, so $a = cb^2$ has order $6$. And $a^3 = b^2$ and $bab^{-1} = c^{-1}b^2 = a^{-1}$. As $c = a^4$, the elements $a$ and $b$ generate the group.

Let $K = V_4$. If all its elements commute with $c$, then $G = C_3 \times C_2 \times C_2 = C_6 \times C_2$. Otherwise one of the three elements of order $2$ commutes with $c$ and the two others invert it. For each of the three is the product of the two others. Such a product commutes with $c$ if both factors do or if both invert it, and inverts $c$ if only one of them does. It does not matter which of the three commutes with $c$. For each has the square $e$ and the product of two different ones is the third, so every permutation of the three is an automorphism of $V_4$. This group is $D_6$, the group of the symmetries of a regular hexagon. There the turn by a third of a circle is $c$. The half turn commutes with it, and a reflection inverts it. The half turn and a reflection commute, so they generate a $V_4$.

:::atom grp.classification.order-12 | Five groups
A group with $12$ elements is isomorphic to exactly one of the following.

| | number of subgroups of order $3$ | type of the subgroups of order $4$ | commutative |
|---|---|---|---|
| $A_4$ | four | $V_4$ | no |
| $C_{12}$ | one | $C_4$ | yes |
| $\mathrm{Dic}_3$ | one | $C_4$ | no |
| $C_6 \times C_2$ | one | $V_4$ | yes |
| $D_6$ | one | $V_4$ | no |
:::

In the last four groups $\langle c \rangle$ is normal, so it is the only subgroup of order $3$. All subgroups of order $4$ in one group are conjugate, so they have one type. An isomorphism changes nothing in the three columns. No two rows of the table agree, so no two of the groups are isomorphic. The group $\mathrm{Dic}_3$ is easy to overlook. It is to $D_6$ what $Q_8$ is to $D_4$.

:::atom grp.classification.pair-d6-and-dic3 | The hexagon and the dicyclic group
Both groups are generated by an element $a$ of order $6$ and an element $b$ outside $\langle a \rangle$ with $bab^{-1} = a^{-1}$.

In $D_6$ let $a$ be a turn by $60°$ and $b$ a reflection. Then $b^2 = e$.

In $\mathrm{Dic}_3$ we have $b^2 = a^3$. One finds this group among the complex $2 \times 2$ matrices. Let $\omega$ be a complex number with $\omega^3 = -1$ and $\omega \neq -1$, and let
$$a = \begin{pmatrix} \omega & 0 \\ 0 & \omega^{-1} \end{pmatrix}, \qquad b = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} .$$
Then $a^3$ and $b^2$ are both the negative of the identity matrix, and $bab^{-1} = a^{-1}$. As $\omega^2 \neq 1$ and $\omega^3 = -1$, the order of $a$ is $6$. The six powers of $a$ are diagonal and the six products $a^ib$ are not. So these are twelve different matrices, and by the rules they form a group. In it $c = a^4$ has order $3$, and $b$ has order $4$ and inverts $c$.
:::

:::pause
How many elements of order $2$ do the two groups have?
+++
As with the order $8$, all six elements $a^ib$ have the same square $b^2$. In $D_6$ the six reflections have order $2$, and so has $a^3$. These are seven. In $\mathrm{Dic}_3$ the six elements $a^ib$ have order $4$. So there is only one, $a^3$.
:::

::drills twelve

::live grp-classification/outside

:::pause no
The number $6$ divides $12$. Must each group with $12$ elements have a subgroup with $6$ elements?
+++
In $C_{12}$ take the powers of the square of a generator, in $C_6 \times C_2$ the first factor, in $D_6$ the six turns, and in $\mathrm{Dic}_3$ the powers of $a$. The group $A_4$ is the exception.
:::

:::atom grp.classification.eg-a4-not-d6 | A gap in $A_4$
The group $D_6$ has a subgroup of order $6$, for example the six turns. The group $A_4$ has none.

For such a subgroup would have index $2$, and it would contain all squares. Every three-cycle is a square, as we have seen, and there are eight of them. These are too many.
:::

So $A_4$ shows that a group need not have a subgroup for every divisor of its order.

::drills index-two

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

:::recall guess
There are $28$ groups, and eight of them are not commutative. The numbers $8$ and $12$ have the most, with five each. Among the numbers up to $15$ these are the ones with the most prime factors, three each, if one counts repetitions.
:::

[Twenty of them][^list] are commutative. The other eight are not.

[^list]: ![list]
  One dot for each group, above its order. The hollow dots are the groups that are not commutative.

## What to take with you

- Look first for a large normal subgroup. A cyclic subgroup of index $2$ is always normal, and then one element outside it is enough. Ask what it does by conjugation, and what its square is.
- A subgroup of index $2$ contains all squares.
- If a subgroup has only a few conjugates, let the group permute all of them. This gives a homomorphism to a group of permutations. If only $e$ carries each of them to itself, the group is isomorphic to a group of permutations of these subgroups.
- To show that nothing appears twice in a list of groups, name for any two of them a property that only one of them has and that does not depend on the names of the elements, such as the number of elements of order $2$.

:::write whole-proof proof | One proof from memory
Let $p$ be an odd prime, and let $G$ have $2p$ elements and not be cyclic. Prove that $G$ is generated by an element $a$ of order $p$ and an element $b$ of order $2$ with $bab^{-1} = a^{-1}$. Why does this determine $G$?
+++ hint
Take an element of order $p$. What can be the order of an element that is not a power of it?
+++
By Cauchy's theorem there is an element $a$ of order $p$. Let $A = \langle a \rangle$. If an element of order $p$ lay outside $A$, it would generate a subgroup $Q$ with $A \cap Q = \lbrace e \rbrace$, and the products of an element of $A$ and one of $Q$ would be $p^2$ different elements. But $p^2 > 2p$.

So an element outside $A$ has order $2$ or $2p$. Order $2p$ is excluded, since $G$ is not cyclic. Let $b$ be one of these elements. Then $b$ and $ab$ lie outside $A$, so $b^2 = e$ and $abab = e$. This gives $bab^{-1} = bab = a^{-1}$.

The $2p$ elements $a^i$ and $a^ib$ with $0 \le i < p$ are different, so they are all, and $a$ and $b$ generate $G$. The rules $a^p = e$, $b^2 = e$ and $ba^i = a^{-i}b$ say how to multiply any two of them. So between two such groups the map that carries $a^i$ to $a^i$ and $a^ib$ to $a^ib$ is an isomorphism.
:::

## Problems

*Abelian* means commutative, and an *involution* is an element of order $2$. In $D_n$, with $n \ge 3$, let $r$ be the turn by $\frac1n$ of a circle and $s$ a reflection. $\operatorname{Aut}(G)$ is the group of the automorphisms of $G$, and $\operatorname{Inn}(G)$ consists of the automorphisms $x \mapsto gxg^{-1}$ with $g$ in $G$. $C_2^3$ is $C_2 \times C_2 \times C_2$. The centre $Z(G)$ consists of the elements that commute with all others, and a subgroup is *trivial* if it is $\lbrace e \rbrace$. Permutations are multiplied from right to left.

::problem x.grp.classification.list-up-to-15.01

::problem x.grp.classification.list-up-to-15.03

::problem x.grp.classification.order-8.07

::problem x.grp.classification.list-up-to-15.07

::problem x.grp.classification.list-up-to-15.10
