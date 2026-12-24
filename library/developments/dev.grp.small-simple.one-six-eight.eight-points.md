---
id: dev.grp.small-simple.one-six-eight.eight-points
title: How is a simple group of order $168$ pinned down?
status: draft
commission: order-168 in docs/proposals/levels/designs/no-simple-order.yaml
purpose: >-
  For a reader who knows Sylow's theorems and the group of fractional linear maps modulo seven: how the word simple
  and the number 168 alone put coordinates on eight subgroups and so leave only one possible group.
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.sylow-count-factorial, capability: apply}
  - {atom: grp.zoo.psl2-f7-classes-and-simplicity, capability: state}
  - {atom: grp.extensions.burnside-normal-complement, capability: state}
---

Let $G$ be a simple group with $168 = 2^3 \cdot 3 \cdot 7$ elements. Nothing else is known. We know one such group. It is $PSL_2(\mathbb{F}_7)$, and it consists of the maps

$$z \mapsto \frac{az + b}{cz + d}, \qquad ad - bc = 1,$$

on the eight points $0, 1, \ldots, 6, \infty$, where one computes modulo $7$. Is $G$ this group? Then there should be eight things in $G$, and we should be able to give them numbers, so that every element of $G$ becomes a fraction.

## What the order gives

Let $n_p$ be the number of Sylow $p$-subgroups. The number $n_7$ divides $24$ and is $1$ modulo $7$. So it is $1$ or $8$. If it were $1$, the subgroup would be normal. So there are eight. These are our eight things.

The group $G$ moves them by conjugation. The elements that move none of them form a normal subgroup. It is not $G$, since any two Sylow subgroups are conjugate and there are eight. So it is $\lbrace e \rbrace$, and $G$ is a group of permutations of eight things.

:::pause
Why has $G$ no element of order $21$?
+++
The order of a permutation is the least common multiple of the lengths of its cycles. For the order $21$ some length must be a multiple of $7$. As there are only eight points, it is $7$ itself. Another length must be a multiple of $3$. But outside a cycle of length $7$ only one point is left.
:::

:::atom grp.sylow.simple-168-first-facts | First facts
Let $G$ be a simple group of order $168$, and let $P$ be a Sylow $7$-subgroup.

1. $G$ has no subgroup of index $2$, $3$, $4$, $5$ or $6$.
2. There are $8$ Sylow $7$-subgroups. The normaliser $N_G(P)$ has $21$ elements.
3. $N_G(P)$ is not abelian, and only the elements of $P$ commute with all of $P$.
4. The number of Sylow $3$-subgroups is $7$ or $28$. The number of Sylow $2$-subgroups is $7$ or $21$.
:::

:::atom grp.sylow.simple-168-first-facts.proof-factorials-and-eight-points | Few things cannot be moved
*Part 1.* If $H$ has index $k$ with $1 < k < 7$, then $G$ moves the $k$ cosets of $H$. As $G$ is simple, it is isomorphic to a subgroup of $S_k$. So $168$ divides $k!$. But $7$ does not divide $k!$ for $k < 7$.

*Part 2.* There are eight of them, and they are all conjugate. So the index of the normaliser is $8$.

*Part 3.* A group with $21$ elements contains an element $x$ of order $7$ and an element $y$ of order $3$. If $N_G(P)$ were abelian, $xy$ would have order $21$. There is no such element. The elements that commute with all of $P$ form a subgroup of $N_G(P)$ that contains $P$. So it has $7$ or $21$ elements. If it had $21$, then $y$ would commute with $x$, and $xy$ would again have order $21$. So it is $P$.

*Part 4.* The number of Sylow $3$-subgroups divides $56$ and is $1$ modulo $3$. So it is $1$, $4$, $7$ or $28$. It is not $1$, as $G$ is simple, and not $4$, by part 1. The number of Sylow $2$-subgroups divides $21$. It is not $1$ and not $3$ for the same reasons.
:::

Two questions are open: $7$ or $28$, and $7$ or $21$. The order and these simple counts do not settle them. We leave them and look at the eight points.

## Seven points in a circle

Take a Sylow $7$-subgroup $P$, and call it, as a point, $\infty$. Let $p$ generate $P$.

:::pause
How does $p$ move the eight points?
+++
It fixes the point $\infty$, since $pPp^{-1} = P$. The permutation $p$ has order $7$, so it has a cycle of length $7$. So the other seven points form one cycle.
:::

Give one of the seven points the number $0$, and go on along the cycle. Then [$p$ is the map $z \mapsto z + 1$][^circle]. So the first choice of numbers is made, and it comes from the group.

[^circle]: ![circle]
  The subgroup $P$ fixes itself and turns the other seven round. The number $0$ can be given to any of them.

The stabiliser of the point $\infty$ is the normaliser $N_G(P)$ with its $21$ elements. What are the elements outside $P$?

:::pause
Let $u$ be an element of $N_G(P)$, so that $upu^{-1} = p^a$ for some $a$. Show that $u$ is a map $z \mapsto az + b$.
+++
From $up = p^au$ we get $u(z + 1) = u(z) + a$ for all residues $z$. Let $b = u(0)$. Then $u(1) = a + b$, $u(2) = 2a + b$, and so on.
:::

So $N_G(P)$ consists of maps $z \mapsto az + b$. All seven translations are among them, so with one map all maps with the same $a$ occur. As there are $21$ elements, there are three possible numbers $a$. They form a subgroup of order $3$ of the non-zero residues, and the only one is $\lbrace 1, 2, 4 \rbrace$.

So $G$ contains $q : z \mapsto 2z$. Out of $168$ elements we know $21$. We need only one more, if it is well chosen.

## An element that exchanges two points

The map $q$ fixes the points $0$ and $\infty$. The remaining ones it moves in the two cycles $1 \mapsto 2 \mapsto 4 \mapsto 1$ and $3 \mapsto 6 \mapsto 5 \mapsto 3$.

$G$ moves every point to every other. And the elements that fix $\infty$ move $0$ to all the other points. So every pair of different points can be carried to $(\infty, 0)$. The elements that fix both are the maps $z \mapsto az$ with $a = 1, 2, 4$. They form the subgroup $Q$ generated by $q$.

:::pause
How many Sylow $3$-subgroups are there?
+++
$Q$ has order $3$, so it is one of them, and the others are its conjugates. Each of them fixes exactly two points, as $Q$ does. And each pair of points belongs to exactly one of them, namely to the group of the elements that fix both. There are $\binom{8}{2} = 28$ pairs. So the number is $28$, and not $7$.
:::

So the normaliser $N_G(Q)$ has $168/28 = 6$ elements. It contains an element $t$ of order $2$. This $t$ carries the set $\lbrace 0, \infty \rbrace$ of the points fixed by $Q$ to itself. It does not fix both, since only $Q$ does this, and $Q$ has no element of order $2$. So $t$ [exchanges $0$ and $\infty$][^exchange].

[^exchange]: ![exchange]
  The two cycles of $q$, and the two points that $q$ fixes. An element $t$ exchanges these two points.

Does $t$ commute with $q$? Here we need a theorem of Burnside, which we use without proof. *Suppose that a Sylow subgroup $Q$ of a finite group $G$ lies in the centre of its normaliser. Then there is a normal subgroup $N$ with $N \cap Q = \lbrace e \rbrace$ such that every element of $G$ is a product $nq$ with $n$ in $N$ and $q$ in $Q$.* If $t$ commuted with $q$, the group $N_G(Q)$ would be abelian. So $G$ would have a normal subgroup with $168/3 = 56$ elements. But $G$ is simple. So $tqt^{-1}$ is not $q$, and it must be $q^{-1}$.

:::atom grp.small-simple.one-six-eight | Only one group
Every simple group of order $168$ is isomorphic to $PSL_2(\mathbb{F}_7)$. One can number its eight Sylow $7$-subgroups by $0, 1, \ldots, 6, \infty$ so that the group acts on them by conjugation as the group generated by

$$z \mapsto z + 1, \qquad z \mapsto 2z, \qquad z \mapsto -\frac{1}{z} .$$
:::

:::atom grp.small-simple.one-six-eight.proof | The last element is a fraction
We have found $p$, $q$ and $t$. What is $t$ on the other six points? As $tqt^{-1} = q^{-1}$, it carries each cycle of $q$ to a cycle of $q$ and reverses the direction of the arrows.

*The two cycles are exchanged.* Every element of $G$ is an even permutation of the eight points, for the even ones form a subgroup of index $1$ or $2$, and $G$ has none of index $2$. If $t$ carried each of the two cycles to itself, it would reverse a circle of three points. So it would exchange two of them and fix the third, in each cycle. With $0$ and $\infty$ this makes three exchanged pairs, and $t$ would be odd.

*A formula.* So $a = t(1)$ is one of $3$, $5$, $6$. From $tq = q^{-1}t$ we get $t(2z) = \frac{t(z)}{2}$. So $t(2) = \frac{a}{2}$ and $t(4) = \frac{a}{4}$. Hence $t(z) = \frac{a}{z}$ for $z = 1, 2, 4$. As $t$ has order $2$, the same formula holds for the other three points.

*The right number.* With $t$ also $tq$ and $tq^2$ are in $G$. They send $z$ to $\frac{a}{2z}$ and to $\frac{a}{4z}$. The numbers $a$, $\frac{a}{2}$ and $\frac{a}{4}$ are $3$, $5$ and $6$ in some order. And $6 = -1$. So $G$ contains $z \mapsto -\frac{1}{z}$.

The maps $z \mapsto z + 1$ and $z \mapsto -\frac{1}{z}$ alone generate $PSL_2(\mathbb{F}_7)$. This is elimination for matrices with two rows. And $PSL_2(\mathbb{F}_7)$ has $168$ elements. So $G$ is this group.
:::

Let $GL_3(\mathbb{F}_2)$ be the group of the invertible $3 \times 3$ matrices with entries $0$ and $1$, where one computes modulo $2$. It has $168$ elements too, and it is known to be simple. So by the theorem it must be isomorphic to $PSL_2(\mathbb{F}_7)$, although it does not look like it.

## The question that was left

:::atom grp.classification.eg-order-168-sylow-numbers | The numbers of Sylow subgroups
The order alone leaves $n_7 = 8$, and for $n_3$ the numbers $7$ and $28$, and for $n_2$ the numbers $7$ and $21$. In $PSL_2(\mathbb{F}_7)$ they are $n_7 = 8$, $n_3 = 28$ and $n_2 = 21$.
:::

For $n_2$ the first facts left $7$ and $21$. Now that we know the group, it is enough to look, and the best place to look is $GL_3(\mathbb{F}_2)$. Take a vector $v \neq 0$ and a subspace of dimension two that contains it. Such a pair is called a *flag*. There are seven vectors $v$ and three subspaces for each, so there are $21$ flags. An invertible matrix can carry any flag to any other. So the matrices that keep a given flag form a subgroup with $168/21 = 8$ elements.

Can two flags have the same subgroup? If the flag is $e_1$ and the span of $e_1$ and $e_2$, the subgroup consists of the upper triangular matrices. These fix no vector $v \neq 0$ except $e_1$, and they keep no subspace of dimension two except this one. So the subgroup determines the flag. So there are at least $21$ Sylow $2$-subgroups, and more are not possible.

## The plan in general

We let the unknown group move something, and then we found out what the movements are. In the same way one shows that a simple group with $60$ elements is $A_5$.

| | order $60$ | order $168$ |
|---|---|---|
| things to be moved | five | eight |
| found as | cosets of a subgroup of index $5$ | Sylow $7$-subgroups |
| what remains | nothing, for $A_5$ is all even permutations | to say *which* permutations |

With $60$ elements the group fills all the room that it has. With $168$ it is a small part of the $20160$ even permutations of eight points. So the points need coordinates. They come from the group itself: a translation from an element of order $7$, a multiplication from its normaliser, and an inversion from the normaliser of the multiplication.

:::pause
At which places did we use that $G$ is simple?
+++
For the number eight. To see $G$ as a group of permutations. To exclude the indices from $2$ to $6$. To see that all permutations are even. And in the theorem of Burnside. There are groups with $168$ elements that are not simple and have eight Sylow $7$-subgroups. For them the proof breaks at one of the other places.
:::

## What to take with you

- To identify a group from few data, let it move something, and choose the names of the things so that known elements become simple formulas.
- If $u$ normalises the subgroup generated by a cycle $z \mapsto z + 1$ of all residues, then $u$ is of the form $z \mapsto az + b$.
- If a count leaves two possibilities, go on. The structure found later may decide.
- To find an element that exchanges two points, look in the normaliser of the group that fixes both.

## Problems

In the first problem you may use what has been shown on this page. The second is about a proof that is much shorter than ours. For the last one, it helps to know that there is a field $\mathbb{F}_8$ with eight elements, in which $x + x = 0$ for all $x$.

::problem x.grp.sylow.order-60-and-168.14

::problem x.grp.linear.exceptional-isomorphisms.05

::problem x.grp.classification.simple-groups-up-to-200.11
