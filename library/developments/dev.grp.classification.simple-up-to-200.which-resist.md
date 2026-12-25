---
id: dev.grp.classification.simple-up-to-200.which-resist
title: Which orders up to two hundred resist the simple tests?
status: draft
commission: up-to-two-hundred in docs/proposals/levels/designs/no-simple-order.yaml
purpose: >-
  For a reader who can run the simple tests on the order of a simple group: what to do with the orders that pass them.
  Counting elements, looking at the common part of two Sylow subgroups, and working inside an alternating group
  remove all but two.
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.classification.simple-order-filters, capability: apply}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.permutations.an-simple, capability: state}
---

How large must a group be to be simple and not abelian? We go through the orders up to $200$.

Let $G$ be such a group and $n$ its order. For a prime $p$ that divides $n$, let $n_p$ be the number of Sylow $p$-subgroups. We know four tests that $n$ must pass:

1. $n$ is not a power of a prime.
2. $n$ is not twice an odd number.
3. For each prime $p$ that divides $n$, Sylow's theorem allows a number $n_p$ greater than $1$.
4. For each such $p$, $n$ divides $\frac{k!}{2}$ for some allowed number $k = n_p > 1$. For $G$ moves its Sylow $p$-subgroups, and so it is a subgroup of $A_k$.

One can do this by hand, or let a computer do it. [Eight orders][^sieve] up to $200$ pass:

$$56,\ 60,\ 105,\ 120,\ 132,\ 144,\ 168,\ 180 .$$

[^sieve]: ![sieve]
  The orders between $50$ and $200$ that pass the four tests. For the two dark ones we know a simple group.

We know a simple group with $60$ elements, namely $A_5$, and one with $168$. The second is $PSL_2(\mathbb{F}_7)$, the group of the $2 \times 2$ matrices of determinant $1$ over the residues modulo $7$, where $A$ and $-A$ count as the same. What about the others?

## Is there room?

:::pause
A simple group of order $56 = 8 \cdot 7$ would have eight subgroups of order $7$. How many elements are left for the subgroups of order $8$?
+++
Two different subgroups of order $7$ have only $e$ in common. So there are $8 \cdot 6 = 48$ elements of order $7$, and $8$ others. A Sylow $2$-subgroup has eight elements, none of order $7$. So it consists of just these eight. So there is only one, and it is normal.
:::

The same idea removes $105 = 3 \cdot 5 \cdot 7$. Here $n_7$ divides $15$ and is $1$ modulo $7$, so it would be $15$. And $n_5$ divides $21$ and is $1$ modulo $5$, so it would be $21$. That makes $15 \cdot 6 = 90$ elements of order $7$ and $21 \cdot 4 = 84$ of order $5$. [There is no room for them][^room].

[^room]: ![room]
  The elements of order $7$ and of order $5$ that a simple group of order $105$ would need. The red line marks how many elements there are.

:::pause
Remove $132 = 4 \cdot 3 \cdot 11$ in the same way.
+++
$n_{11}$ divides $12$ and is $1$ modulo $11$, so it is $12$. This gives $120$ elements of order $11$. And $n_3$ divides $44$ and is $1$ modulo $3$, so it is $1$, $4$ or $22$. It is not $1$, as $G$ is simple. It is not $4$, for $132$ does not divide $\frac{4!}{2} = 12$. So it is $22$, and this gives $44$ elements of order $3$. Together these are more than $132$.
:::

This works well if a prime divides the order only once. For then two different Sylow subgroups have only $e$ in common, and one can count. The three orders that are left are harder: $120$, $144$ and $180$.

## Look inside the alternating group

:::pause
Let $G$ be simple of order $120 = 8 \cdot 3 \cdot 5$. How many Sylow $5$-subgroups are there, and where can $G$ be found?
+++
$n_5$ divides $24$ and is $1$ modulo $5$, so it is $6$. So $G$ is isomorphic to a subgroup of $A_6$, which has $360$ elements.
:::

The fourth test is content with this, since $120$ divides $360$. But $360 / 120$ is only $3$.

:::atom grp.classification.no-simple-of-order-120 | Order $120$
No group of order $120$ is simple.
:::

:::atom grp.classification.no-simple-of-order-120.proof-index-three-in-a6 | Too large to be a subgroup
Suppose that $G$ is simple. Then $A_6$ has a subgroup $G'$ of index $3$. Let $A_6$ move the three cosets of $G'$. This is a homomorphism from $A_6$ to $S_3$. It is not trivial, since the elements outside $G'$ move the coset $G'$. It is not injective, since $A_6$ has $360$ elements and $S_3$ has six. So its kernel is a normal subgroup of $A_6$, different from $\lbrace e \rbrace$ and from $A_6$. But $A_6$ is simple.
:::

The simple group that we wanted to exclude was not attacked directly. We placed it in a larger simple group, about which we know more, and the larger one refused.

:::pause
A simple group $A$ has a subgroup of index $k > 1$. What follows for the number of elements of $A$?
+++
$A$ moves the $k$ cosets, and not all its elements leave them in place. As it is simple, it is isomorphic to a subgroup of $S_k$. So $|A|$ divides $k!$. For $|A| = 360$ this excludes $k = 2, 3, 4, 5$.
:::

## Look where two subgroups meet

For $144 = 16 \cdot 9$ the Sylow $3$-subgroups have nine elements. Two of them can have more than $e$ in common. So one cannot simply count.

Let $G$ be simple of order $144$. The number $n_3$ divides $16$ and is $1$ modulo $3$, so it is $4$ or $16$. It is not $4$, since $144$ does not divide $12$. So there are sixteen.

Take one of them, $P$, and let it move the sixteen by conjugation. It fixes itself. How large are the other orbits?

:::pause
Let $Q$ be another Sylow $3$-subgroup. The elements $x$ of $P$ with $xQx^{-1} = Q$ are just those in $P \cap Q$. Why? And what is the size of the orbit of $Q$?
+++
Let $xQx^{-1} = Q$. Then $Q$ and $x$ generate a group in which $Q$ is normal, and the number of its elements is a power of $3$. It cannot be larger than $Q$. So $x$ lies in $Q$. The converse is clear. So the orbit of $Q$ has $\frac{9}{|P \cap Q|}$ elements.
:::

If $P$ had only $e$ in common with each of the others, every other orbit would have nine elements. But the $15$ others cannot be divided into sets of nine. So there is a $Q$ for which $D = P \cap Q$ has three elements.

Now look at [the normaliser of $D$][^meet]. Groups with nine elements are abelian. So everything in $P$ normalises $D$, and everything in $Q$ as well.

[^meet]: ![meet]
  Two Sylow $3$-subgroups that share $D$. The group $N$ of all elements that normalise $D$ contains both, and so it is large.

:::atom grp.classification.eg-order-144 | Order $144$
No group of order $144$ is simple. For the normaliser $N$ of $D$ contains all products of an element of $P$ and one of $Q$. There are $\frac{9 \cdot 9}{3} = 27$ of them. The order of $N$ is a multiple of $9$, it divides $144$, and it is at least $27$. So it is $36$, $72$ or $144$. If it is $144$, then $D$ is normal in $G$. If not, $G$ has a subgroup of index $4$ or $2$, and then $144$ would have to divide $4!$ or $2!$.
:::

That is a new test. If two abelian Sylow subgroups have more than $e$ in common, the normaliser of the common part contains both of them. Often this is too large for a simple group.

## Two cases and two ideas

Let $G$ be simple of order $180 = 4 \cdot 9 \cdot 5$. The number $n_5$ divides $36$ and is $1$ modulo $5$, and it is not $1$. So it is $6$ or $36$.

:::pause
Let $n_5 = 6$. Look inside the alternating group.
+++
Then $G$ is isomorphic to a subgroup of $A_6$ of index $\frac{360}{180} = 2$. A subgroup of index $2$ is normal. But $A_6$ is simple.
:::

If $n_5 = 36$, there are $36 \cdot 4 = 144$ elements of order $5$, and only $36$ others.

:::atom grp.classification.no-simple-of-order-180 | Order $180$
No group of order $180$ is simple.
:::

:::atom grp.classification.no-simple-of-order-180.proof-sylow-3-intersection | First too many, then too large
The case $n_5 = 6$ is done. Let $n_5 = 36$. The number $n_3$ divides $20$ and is $1$ modulo $3$. It is not $1$, so it is $4$ or $10$. And it is not $4$, since $180$ does not divide $12$. So there are ten Sylow $3$-subgroups, each with nine elements.

If any two of them had only $e$ in common, there would be $10 \cdot 8 = 80$ elements of order $3$ or $9$. But only $35$ elements except $e$ are left. So there are two, $P$ and $Q$, for which $D = P \cap Q$ has three elements.

As before, the normaliser $N$ of $D$ contains $P$ and $Q$, and it has at least $27$ elements. Its order is a multiple of $9$ and divides $180$. So it is $36$, $45$, $90$ or $180$. If it is $180$, then $D$ is normal in $G$. Otherwise $G$ has a subgroup of index $5$, $4$ or $2$. Then $G$ is a subgroup of $A_5$, $A_4$ or $A_2$. But these have fewer than $180$ elements.
:::

So the overlap of two subgroups can be found in two ways: from the sizes of orbits, as for $144$, or from lack of room, as for $180$.

## What remains

:::atom grp.classification.simple-up-to-200 | The simple groups up to $200$
A simple group that is not abelian and has at most $200$ elements has $60$ or $168$ elements. Both orders occur, with the groups $A_5$ and $PSL_2(\mathbb{F}_7)$.
:::

:::atom grp.classification.simple-up-to-200.proof-sieve-then-hand-cases | Sieve first, then work
Fewer than $60$ elements: only the order $56$ passes the four tests, and it has been removed. From $60$ to $200$ only the orders $60$, $105$, $120$, $132$, $144$, $168$ and $180$ pass the four tests. For $105$ and $132$ there is no room, and the other three have just been removed. The groups $A_5$ and $PSL_2(\mathbb{F}_7)$ are simple.
:::

One can say more. Each of the two orders belongs to only one simple group. This needs its own proofs.

We have always said "not abelian". This is not pedantry.

:::atom grp.classification.false-simple-order-not-prime-power | Without "not abelian"
*"The order of a simple group is never a power of a prime, and never twice an odd number."*

The cyclic groups $C_5$ and $C_2$ refute this. A group whose order is a prime $p$ has no subgroups except $\lbrace e \rbrace$ and itself. So it is simple. The first test uses that a group whose order is a power of a prime has a centre that is not $\lbrace e \rbrace$. In a simple group the centre is then everything, and that is a contradiction only if the group is not abelian.
:::

:::pause
Look back at the three hard orders. Which of the tools would you try first on the next order that passes the tests?
+++
There is no fixed rule. If a prime divides the order just once, count its elements. If a number $n_p$ is small, look into the alternating group, and compare the orders. If the square of a prime divides the order, ask whether two Sylow subgroups must overlap. It is worth writing down first all numbers $n_p$ that are allowed.
:::

## What to take with you

- To exclude many cases, use cheap tests first. Keep the hard arguments for what is left.
- To show that there is no room, count elements whose orders are different, so that nothing is counted twice.
- If a small group lies in a larger one that you know well, ask what the larger one says about a subgroup of this index.
- If two subgroups must overlap, look at everything that normalises the overlap.

## Problems

The first problem gives a second way to begin with the order $144$. The third is about a group that is not simple, so that one can see where the argument for $180$ would break. Here $\operatorname{Syl}_p(G)$ is the set of the Sylow $p$-subgroups of $G$.

::problem x.grp.classification.simple-groups-up-to-200.03

::problem x.grp.classification.simple-groups-up-to-200.06

::problem x.grp.classification.simple-groups-up-to-200.07

::problem x.grp.classification.simple-groups-up-to-200.12
