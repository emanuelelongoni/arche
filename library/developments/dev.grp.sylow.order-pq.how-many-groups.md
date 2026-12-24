---
id: dev.grp.sylow.order-pq.how-many-groups
title: How many groups have fifteen elements?
status: draft
commission: the entry "fifteen" in docs/vision/maps/one-prime.md (inquiry "one prime at a time", the spine)
checks: dev.grp.sylow.order-pq.how-many-groups/checks/
purpose: >-
  The first use of the Sylow counts on a group of which nothing is known but its order. Fifteen elements
  leave only the cyclic group; twenty-one leave room for one more, and the room is a multiplier modulo 7.
  The reader sees that a count can forbid and cannot build, meets the affine maps that do the building, and
  ends with the numbers for which there is only one group.
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.conjugacy, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.normaliser, capability: read}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: state}
---

Suppose someone tells us that a group has fifteen elements, and nothing else. What can it be?

Ask first about the prime $5$. The number of Sylow $5$-subgroups divides $3$ and is $1$ modulo $5$, so it is $1$. For the prime $3$ the number divides $5$ and is $1$ modulo $3$, and again it is $1$. So the group has one subgroup of order $5$ and one of order $3$.

Now [count what they hold][^fifteen]. An element of order $5$ generates a subgroup of order $5$, and there is only one, so there are four such elements. In the same way there are two elements of order $3$. With the identity that makes seven.

There are eight more. Their orders divide $15$, and $1$, $3$ and $5$ are used up. So they have order $15$, and one of them is enough to generate the whole group. A group with fifteen elements is cyclic. There is no other.

[^fifteen]: ![fifteen]
  One element of order $1$, two of order $3$, four of order $5$. The rest have no order left to take but $15$.

How much of this was special to $15$? Take two primes $p < q$ and a group with $pq$ elements. The number of subgroups of order $q$ divides $p$, which is less than $q$, so to be $1$ modulo $q$ it must be $1$. If there is only one subgroup of order $p$ as well, the elements of order $1$, $p$ and $q$ are

$$1 + (p - 1) + (q - 1) = p + q - 1$$

in number. This is less than $pq$, so something is left over, and it generates the group.

::check check-01

## Twenty-one

So everything hangs on the smaller prime. The number of subgroups of order $p$ divides $q$, so it is $1$ or $q$. It can be $q$ only when $q$ is $1$ modulo $p$. For $15$ this fails, since $5$ is $2$ modulo $3$. But $7$ is $1$ modulo $3$. A group with $21$ elements has one subgroup of order $7$, and it might have seven of order $3$.

Might it? The arithmetic has not objected, but that is all it has done. If there is such a group, somebody has to produce it.

Let us work out what it would look like. It would move its seven subgroups of order $3$ by conjugation, and any of them to any other. So let us look for a group that moves seven points, in which the three elements that keep a point form a subgroup of order $3$. The elements of order $7$ can turn the points round. Number the points by $\mathbb{Z}/7$, and let these elements be the maps $x \mapsto x + d$.

Then we need a map of order $3$ that keeps the point $0$ and gets on well with the turning. [Doubling][^doubling] will do: $1 \mapsto 2 \mapsto 4 \mapsto 8 = 1$, and three doublings multiply by $8$, which is $1$. So take the maps

$$x \mapsto cx + d, \qquad c \in \lbrace 1, 2, 4 \rbrace, \quad d \in \mathbb{Z}/7 .$$

There are $3 \cdot 7 = 21$. Doing one after another multiplies the numbers $c$, and $1, 2, 4$ multiply among themselves, so these maps form a group. It is not abelian: doubling and then adding $1$ is not the same as adding $1$ and then doubling.

[^doubling]: ![doubling]
  Doubling modulo $7$. The point $0$ stays, and the other six go round in two triangles.

Where are the seven subgroups? If $c$ is not $1$, the equation $cx + d = x$ has exactly one solution, because one can divide by $1 - c$ modulo $7$. So each of the fourteen maps with $c \ne 1$ keeps exactly one point. Each point is kept by two of them, together with the identity. There are the seven subgroups of order $3$, one for each point, and $1 + 6 + 14 = 21$.

::check check-02

:::pause
Try to do the same for $15$, with five points and a multiplier modulo $5$. Where does it stop?
+++
We would need a number $c$ other than $1$ with $c^3 = 1$ modulo $5$. The cubes of $1, 2, 3, 4$ are $1, 3, 2, 4$, so there is none. The nonzero numbers modulo $5$ form a group of four elements under multiplication, and $3$ does not divide $4$. That is the same obstacle that the count of Sylow subgroups met.
:::

:::atom grp.sylow.affine-group-of-order-pq | The group that uses the room
Let $p < q$ be primes such that $p$ divides $q - 1$. The numbers $c$ modulo $q$ with $c^p = 1$ are $p$ in number and form a group under multiplication. The maps

$$x \mapsto cx + d, \qquad c^p = 1, \quad d \in \mathbb{Z}/q,$$

form a group of order $pq$, and it is not abelian.
:::

## Is that all of them?

We made one group with $21$ elements that is not cyclic. There may be others. We chose doubling, for instance, and we could have chosen to multiply by $4$.

That choice makes no difference, because $4 = 2 \cdot 2$. The group that contains doubling contains doubling twice, and the other way round $4 \cdot 4 = 2$. It is one set of maps. But perhaps there is a group of quite another kind, in which nobody has written numbers on anything.

Let $G$ have $pq$ elements and not be cyclic. We know only what has been shown: there is one subgroup $Q$ of order $q$, and there are $q$ subgroups of order $p$. Choose a generator $a$ of $Q$, and choose one of the others, $P$, with a generator $b$. Since $Q$ is the only subgroup of its order, conjugation by $b$ takes it to itself. So $bab^{-1}$ is some power of $a$,

$$bab^{-1} = a^s .$$

Now number the subgroups of order $p$. Let $P_0$ be $P$, and let $P_i = a^i P a^{-i}$ for $i$ in $\mathbb{Z}/q$. If two of these were equal, some power of $a$ other than $e$ would keep $P$ under conjugation. So would all of $Q$, which that power generates, and so would $P$ itself. Then $P$ would be normal, and there would be only one. So the $P_i$ are $q$ different subgroups, and they are all there are. [How do $a$ and $b$ move them?][^labels]

- Conjugating $P_i$ by $a$ gives $P_{i+1}$.
- Conjugating $P_i$ by $b$ gives $(ba^ib^{-1})\, P\, (ba^{-i}b^{-1}) = a^{si} P a^{-si} = P_{si}$.

[^labels]: The numbers were not in the group. They came in when we chose $a$ and $P$, and another choice would only number the same subgroups differently.

There are the maps again. Whatever $G$ is, $a$ acts on the labels as $x \mapsto x + 1$ and $b$ acts as $x \mapsto sx$. The number $s$ is not $1$, since otherwise $a$ and $b$ would commute and $P$ would be the only one of its kind. And $s^p = 1$, since $b^p = e$. So $1, s, \dots, s^{p-1}$ are $p$ different solutions of $c^p = 1$. An equation of degree $p$ has no more than $p$ solutions modulo a prime, so these are all of them. The $pq$ elements $a^ib^j$ of $G$ act as the maps $x \mapsto s^jx + i$, which are all different. So $G$ is the group we made, and no trace is left of our choices.

:::atom grp.sylow.order-pq | The groups of order $pq$
Let $p < q$ be primes. If $p$ does not divide $q - 1$, every group with $pq$ elements is cyclic. If $p$ divides $q - 1$, there are exactly two groups with $pq$ elements, up to isomorphism: the cyclic one, and the group of maps $x \mapsto cx + d$ on $\mathbb{Z}/q$ with $c^p = 1$. The second has one subgroup of order $q$ and $q$ subgroups of order $p$.
:::

:::pause
For $p = 2$ the condition always holds, so for every odd prime $q$ there are two groups with $2q$ elements. Which group is the second?
+++
The solutions of $c^2 = 1$ are $1$ and $-1$. So the maps are $x \mapsto x + d$ and $x \mapsto -x + d$. Put the numbers modulo $q$ at the corners of a regular polygon with $q$ sides, and these are its rotations and its reflections. It is the dihedral group. Each reflection keeps one corner, and that is why there are $q$ subgroups of order $2$.
:::

::check check-03

## Which numbers have only one group?

Fifteen is such a number, and every prime is another. There is always the cyclic group, so the question is when a number leaves room for a second.

We know two ways to make room. If $p^2$ divides $n$, say $n = p^2m$, then $C_p \times C_{pm}$ has $n$ elements and is not cyclic, since it has too many elements of order $p$. And if two primes $p$ and $q$ divide $n$ and $p$ divides $q - 1$, take the group of maps of order $pq$, and multiply it by a cyclic group with $n/pq$ elements.

So if $n$ has only one group, then $n$ is a product of different primes, and none of them divides another one less $1$. These conditions look at the primes two at a time. Could three primes conspire where no two of them can?

:::atom grp.classification.cyclic-orders | One group only
Every group with $n$ elements is cyclic exactly when $n$ is a product of different primes and no prime factor $p$ of $n$ divides $q - 1$ for another prime factor $q$. The condition can also be written as $\gcd(n, \varphi(n)) = 1$.
:::

They cannot. The reason is once more a count, and a very short one. Let $n$ satisfy the condition, and suppose that $G$ is a group with $n$ elements that is not cyclic, with $n$ as small as possible. Every proper subgroup of $G$ then satisfies the condition too, and is smaller, so it is cyclic. One can check that $G$ [has no normal subgroup][^normal] apart from the trivial two.

[^normal]: If $K$ were one, $K$ and $G/K$ would be cyclic of orders without a common factor. An element that generates $G/K$ would act on $K$ through a group of order $\varphi(|K|)$, and by the condition only trivially. Then everything would commute, and $G$ would be cyclic.

Take two different maximal subgroups. They are cyclic, so an element that lies in both commutes with both, and so with all of $G$. The centre of $G$ is normal, so it is trivial. Hence two maximal subgroups have only $e$ in common.

Let $M$ be a maximal subgroup with $m$ elements. It is not normal, so its normaliser is $M$ itself, and it has $n/m$ conjugates. Outside $e$ they hold together

$$\frac{n}{m}(m - 1) = n - \frac{n}{m} \ge \frac{n}{2}$$

elements. But they do not hold all $n - 1$, as $n/m$ is at least $2$. So [some element is left over][^halves]. It lies in a maximal subgroup of another family, and the conjugates of that one hold at least $n/2$ elements more. So $G$ has at least $n$ elements besides $e$, which is one too many.

[^halves]: ![halves]
  Each family of conjugates fills at least half of the group. Two families, and the identity has no place.

::check check-04

## What to take with you

- When Sylow's theorem gives $1$ for a prime that divides the order only once, the elements of that order are counted. Add them up, and see how many of the group's elements are still without an order.
- If the arithmetic allows a second number, it has allowed it and no more. Look for a group in which that many things are moved, and try to build it.
- When a group has been built with choices in it, see whether the choices show in the result. Here a different multiplier was a different generator of the same group.
- To show that an unknown group is a known one, let it act on its own Sylow subgroups, and read off what it does to the labels.

## Problems

The last asks for a small number, and most of the work is in showing that nothing smaller will do.

::problem x.grp.sylow.order-pq.03

::problem x.grp.sylow.order-pq.13

::problem x.grp.sylow.order-pq.06
