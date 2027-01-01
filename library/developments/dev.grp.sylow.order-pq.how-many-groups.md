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
mathematics: dev.grp.sylow.order-pq.how-many-groups/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.conjugacy, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.normaliser, capability: read}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: state}
---

Suppose someone tells us that a group has fifteen elements, and nothing else. What can it be? We count isomorphic groups as one.

:::write guess short | A guess
How many different groups do you expect with $15$ elements, and how many with $21$? Both numbers are products of two odd primes. What could make a difference between them?
:::

Ask first about the prime $5$. The number of Sylow $5$-subgroups divides $3$ and is $1$ modulo $5$, so it is $1$. For the prime $3$ the number divides $5$ and is $1$ modulo $3$, and again it is $1$. So the group has one subgroup of order $5$ and one of order $3$.

Now [count what they hold][^fifteen]. An element of order $5$ generates a subgroup of order $5$, and there is only one, so there are four such elements. In the same way there are two elements of order $3$. With the identity that makes seven.

There are eight more. Their orders divide $15$, and $1$, $3$ and $5$ are used up. So they have order $15$, and one of them is enough to generate the whole group. A group with fifteen elements is cyclic. There is no other.

[^fifteen]: ![fifteen]
  One element of order $1$, two of order $3$, four of order $5$. The rest have no order left to take but $15$.

How much of this was special to $15$? Take two primes $p < q$ and a group with $pq$ elements. The number of subgroups of order $q$ divides $p$, which is less than $q$, so to be $1$ modulo $q$ it must be $1$. If there is only one subgroup of order $p$ as well, the elements of order $1$, $p$ and $q$ are

$$1 + (p - 1) + (q - 1) = p + q - 1$$

in number. This is less than $pq$, since $pq - (p + q - 1) = (p - 1)(q - 1)$. So something is left over, and it generates the group.

There is a second way to see this. Let $a$ generate the only subgroup of order $q$, and $b$ the only one of order $p$. Both subgroups are normal. So $aba^{-1}b^{-1}$ lies in both, as the brackets $a(ba^{-1}b^{-1})$ and $(aba^{-1})b^{-1}$ show. The orders $p$ and $q$ have no common factor, so the two subgroups have only $e$ in common, and $aba^{-1}b^{-1} = e$. So $a$ and $b$ commute. Since their orders have no common factor, $ab$ has order $pq$. The count shows that there must be a generator, and [this argument][^two-ways] names one.

::proofs two-proofs

[^two-ways]: The first way is to [count elements by their orders](/atom/tech.count-elements-by-order). The second asks what [two normal subgroups](/atom/grp.cosets.disjoint-normals-commute) do to each other. It also works for normal subgroups that are not cyclic: if they have only $e$ in common, every element of the one commutes with every element of the other.

::drills left-over

## Twenty-one

So everything hangs on the smaller prime. The number of subgroups of order $p$ divides $q$, so it is $1$ or $q$. It can be $q$ only when $q$ is $1$ modulo $p$. For $15$ this fails, since $5$ is $2$ modulo $3$. But $7$ is $1$ modulo $3$. A group with $21$ elements has one subgroup of order $7$, and it has one or seven of order $3$. If it has one, it is cyclic.

Can it have seven? The arithmetic has not objected, but that is all it has done. If there is such a group, somebody has to produce it.

Let us work out what it would look like. It would move its seven subgroups of order $3$ by conjugation, and any of them to any other. So let us look for a group that moves seven points, and any of them to any other. By the orbit-stabiliser theorem $21/7 = 3$ of its elements keep a given point, and they form a subgroup of order $3$. The subgroup of order $7$ can turn the points round. Number the points by $\mathbb{Z}/7$, and let this subgroup consist of the maps $x \mapsto x + d$.

Then we need a map of order $3$ that keeps the point $0$ and under conjugation carries turnings to turnings. [Doubling][^doubling] will do: $1 \mapsto 2 \mapsto 4 \mapsto 8 = 1$ modulo $7$, and three doublings multiply by $8$, which is $1$. So take the maps

$$x \mapsto cx + d, \qquad c \in \lbrace 1, 2, 4 \rbrace, \quad d \in \mathbb{Z}/7 .$$

There are $3 \cdot 7 = 21$. Doing one after another multiplies the numbers $c$, and $1, 2, 4$ multiply among themselves, so these maps form a group. It is not abelian: doubling and then adding $1$ is not the same as adding $1$ and then doubling.

[^doubling]: ![doubling]
  Doubling modulo $7$. The point $0$ stays, and the other six go round in two triangles, one of filled dots and one of open dots.

Where are the seven subgroups? If $c$ is not $1$, the equation $cx + d = x$ has exactly one solution, because one can divide by $1 - c$ modulo $7$. So each of the fourteen maps with $c \ne 1$ keeps exactly one point. The point $t$ is kept exactly when $d = (1 - c)t$. So for each point there is one such map with $c = 2$ and one with $c = 4$. Together with the identity they form a subgroup. These are the seven subgroups of order $3$, one for each point, and $1 + 6 + 14 = 21$.

:::pause
Try to do the same for $15$, with five points and a multiplier modulo $5$. Where does it stop?
+++
We would need a number $c$ other than $1$ with $c^3 = 1$ modulo $5$. The cubes of $1, 2, 3, 4$ are $1, 3, 2, 4$, so there is none. The nonzero numbers modulo $5$ form a group of four elements under multiplication, and $3$ does not divide $4$. That is [the same obstacle][^clocks] that the count of Sylow subgroups met.
:::

:::atom grp.sylow.affine-group-of-order-pq | The group that uses the room
Let $p < q$ be primes such that $p$ divides $q - 1$. The numbers $c$ modulo $q$ with $c^p = 1$ are $p$ in number and form a group under multiplication. The maps

$$x \mapsto cx + d, \qquad c^p = 1, \quad d \in \mathbb{Z}/q,$$

form a group of order $pq$, and it is not abelian.
:::

Why are there $p$ such numbers? The $q - 1$ numbers other than $0$ form a group under multiplication. As $p$ divides $q - 1$, Cauchy's theorem gives a number $c$ of order $p$. Its $p$ powers are solutions of $c^p = 1$, and an equation of degree $p$ has at most $p$ solutions modulo a prime. And if $c \ne 1$, the maps $x \mapsto cx$ and $x \mapsto x + 1$ do not commute. One order gives $cx + 1$ and the other $cx + c$.

[^clocks]: ![clocks]
  The residues other than $0$ modulo $5$ and modulo $7$. One step clockwise multiplies by $2$ on the left and by $3$ on the right. The dark dots are the solutions of $c^3 = 1$.

::drills multipliers

::live grp-sylow/affine show=maps

## Is that all of them?

We made one group with $21$ elements that is not cyclic. There may be others. We chose doubling, for instance, and we could have chosen to multiply by $4$.

:::pause no
Modulo $7$, take all maps that one gets from $x \mapsto x + 1$ and $x \mapsto 4x$. Is this a different group from the one with doubling?
+++
The group that contains doubling contains doubling twice, and $2 \cdot 2 = 4$. The other way round $4 \cdot 4 = 16$, which is $2$ modulo $7$. So it is one and the same set of maps.
:::

But perhaps there is a group of quite another kind, in which nobody has written numbers on anything.

Let $G$ have $pq$ elements and not be cyclic. We know only what has been shown: there is one subgroup $Q$ of order $q$, and there are $q$ subgroups of order $p$. Choose a generator $a$ of $Q$, and choose one of the others, $P$, with a generator $b$. Since $Q$ is the only subgroup of its order, conjugation by $b$ takes it to itself. So $bab^{-1}$ is some power of $a$,

$$bab^{-1} = a^s .$$

Now number the subgroups of order $p$. Let $P_0$ be $P$, and let $P_i = a^i P a^{-i}$ for $i$ in $\mathbb{Z}/q$. If two of these were equal, some power of $a$ other than $e$ would keep $P$ under conjugation. So would all of $Q$, which that power generates, and so would $P$ itself. As $P$ and $Q$ generate $G$, $P$ would then be normal, and there would be only one. So the $P_i$ are $q$ different subgroups, and they are all there are, since the number of subgroups of order $p$ is at most $q$. [How do $a$ and $b$ move them?][^labels]

- Conjugating $P_i$ by $a$ gives $P_{i+1}$.
- As $b$ lies in $P$, we have $bPb^{-1} = P$. So conjugating $P_i$ by $b$ gives $(ba^ib^{-1})\, P\, (ba^{-i}b^{-1}) = a^{si} P a^{-si} = P_{si}$.

[^labels]: The numbers were not in the group. They came in when we chose $a$ and $P$, and another choice would only number the same subgroups differently.

There are the maps again. Whatever $G$ is, $a$ acts on the labels as $x \mapsto x + 1$ and $b$ acts as $x \mapsto sx$. The number $s$ is not $1$, since otherwise $a$ and $b$ would commute and $P$ would be the only one of its kind. And $s^p = 1$ modulo $q$, since $b^p = e$. Since $p$ is a prime, $1, s, \dots, s^{p-1}$ are $p$ different solutions of $c^p = 1$. An equation of degree $p$ has no more than $p$ solutions modulo a prime, so these are all of them. The products $a^ib^j$ act as the maps $x \mapsto s^jx + i$. These are $pq$ different maps, so the products are $pq$ different elements, and that is all of $G$. So $G$ is the group we made, and no trace is left of our choices.

:::atom grp.sylow.order-pq | The groups of order $pq$
Let $p < q$ be primes. If $p$ does not divide $q - 1$, every group with $pq$ elements is cyclic. If $p$ divides $q - 1$, there are exactly two groups with $pq$ elements, up to isomorphism: the cyclic one, and the group of maps $x \mapsto cx + d$ on $\mathbb{Z}/q$ with $c^p = 1$. The second has one subgroup of order $q$ and $q$ subgroups of order $p$.
:::

:::pause
For $p = 2$ the condition always holds, so for every odd prime $q$ there are two groups with $2q$ elements. Which group is the second?
+++
The solutions of $c^2 = 1$ are $1$ and $-1$. So the maps are $x \mapsto x + d$ and $x \mapsto -x + d$. Put the numbers modulo $q$ at the corners of a regular polygon with $q$ sides, and these are its rotations and its reflections. It is the [dihedral group](/atom/grp.zoo.dn). As $q$ is odd, [each reflection keeps one corner](/atom/grp.zoo.dn-axis-convention), and that is why there are $q$ subgroups of order $2$.
:::

:::recall guess
Fifteen leaves one group, and twenty-one leaves two. Did you suspect the smaller prime, and the larger one less $1$?
:::

::drills choices

## Two letters and three rules

One can calculate in this group without the points. For $a$ and $b$ as before we have
$$a^q = e, \qquad b^p = e, \qquad ba = a^sb .$$
The third rule is $bab^{-1} = a^s$, written so that one sees what it is good for. It brings a letter $b$ past a letter $a$. With it [every product of the two letters can be sorted][^sorted], first the powers of $a$ and then those of $b$. The first two rules make the exponents small. So whatever two elements obey these rules, they generate at most the $pq$ elements $a^ib^j$ with $0 \le i < q$ and $0 \le j < p$.

[^sorted]: ![sorted]
  The $21$ elements $a^ib^j$ for $q = 7$, $p = 3$ and $s = 2$, one row for each $j$ and one column for each $i$. The lower left dot is $e$. The lines join $x$ in one row with $bx$ in the next, and each step doubles $i$. The lines from the last row back to the first are not drawn.

At most: but do the rules leave that many? A rule can have consequences that one did not intend.

:::pause
Take $q = 7$, $p = 3$ and $s = 3$. So $a^7 = e$, $b^3 = e$ and $bab^{-1} = a^3$. Conjugate $a$ by $b$ three times. What do you learn about $a$?
+++
On the one hand $b^3ab^{-3} = a$, since $b^3 = e$. On the other hand the exponent is multiplied by $3$ each time, so $b^3ab^{-3} = a^{27} = a^6$. So $a^5 = e$. Together with $a^7 = e$ this gives $a = e$. At most $e$, $b$ and $b^2$ are left.
:::

If $s^p = 1$ modulo $q$, such a collapse cannot happen. To prove this we give an example. It is not enough that we have sorted the letters and met no collapse. If $s = 1$ modulo $q$, take a cyclic group with $pq$ elements, and in it $a$ of order $q$ and $b$ of order $p$. Otherwise take the maps $x \mapsto x + 1$ and $x \mapsto sx$. They obey the three rules, and the product $a^ib^j$ is the map $x \mapsto s^jx + i$. In both groups the $pq$ products are different. So the rules [cannot force two of them to be equal][^elsewhere]. And the rules say how to multiply any two of these products, so two groups with $pq$ elements are isomorphic if both are generated by such $a$ and $b$ with the same $s$.

[^elsewhere]: One example defeats every possible calculation with the rules. The other direction is true as well. If two products cannot be shown equal by calculating with given rules, there is always [an example in which they are different](/read/dev.alg.laws.derivation.rock-scissors-paper). In the argument given there, take $a$ and $b$ as names of two fixed elements. Other terms may be put in place of the variables in the laws of a group, but not in place of $a$ and $b$.

:::atom grp.sylow.order-pq-presentation | What the rules leave
Let $p < q$ be primes and let $s^p = 1$ modulo $q$. The largest group that is generated by two elements $a$ and $b$ with
$$a^q = e, \qquad b^p = e, \qquad bab^{-1} = a^s$$
has exactly $pq$ elements, the products $a^ib^j$ with $0 \le i < q$ and $0 \le j < p$. If $s = 1$ modulo $q$, it is cyclic. Otherwise it is the group of maps $x \mapsto cx + d$ on $\mathbb{Z}/q$ with $c^p = 1$.
:::

:::note
*From above and from below.* To sort the letters shows that there are not more than $pq$ elements. [An example](/atom/tech.detect-in-a-concrete-model) shows that there are not fewer. Neither half can do the work of the other.
:::

::drills rules

::live grp-sylow/affine show=rules

## Which numbers have only one group?

Fifteen is such a number, and every prime is another. There is always the cyclic group, so the question is when a number leaves room for a second.

We know two ways to make room. If $p^2$ divides $n$, say $n = p^2m$, write $C_k$ for a cyclic group with $k$ elements. Then $C_p \times C_{pm}$ has $n$ elements and is not cyclic, since it has too many elements of order $p$. And if two primes $p$ and $q$ divide $n$ and $p$ divides $q - 1$, take the group of maps of order $pq$, and multiply it by a cyclic group with $n/pq$ elements.

So if $n$ has only one group, then $n$ is a product of different primes, and no prime factor $p$ divides $q - 1$ for another prime factor $q$. These conditions look at the primes two at a time. Could three primes conspire where no two of them can?

:::atom grp.classification.cyclic-orders | One group only
Let $n > 1$. Every group with $n$ elements is cyclic exactly when $n$ is a product of different primes and no prime factor $p$ of $n$ divides $q - 1$ for another prime factor $q$. The condition can also be written as $\gcd(n, \varphi(n)) = 1$.
:::

Here $\varphi(n)$ is the number of residues modulo $n$ that have no common factor with $n$. If the prime factors of $n$ are different, it is the product of the numbers $q - 1$. And if $p^2$ divides $n$, then $p$ divides $\varphi(n)$.

So three primes cannot conspire. The reason is once more a count, and a very short one. Let $n$ satisfy the condition, and suppose that $G$ is a group with $n$ elements that is not cyclic, with $n$ as small as possible. Every proper subgroup of $G$ then satisfies the condition too, and is smaller, so it is cyclic. One can check that $G$ [has no normal subgroup][^normal] apart from the trivial two.

[^normal]: If $K$ were one, $K$ and $G/K$ would be cyclic of orders without a common factor. $G$ acts on $K$ by conjugation, and $K$ has $\varphi(|K|)$ automorphisms. This number divides $\varphi(n)$, so it has no common factor with $n$. The number of automorphisms that occur divides both, so it is $1$, and the action is trivial. So $K$ lies in the centre. As $G/K$ is cyclic, $G$ would be abelian, and since $n$ is a product of different primes, cyclic.

Take two different maximal subgroups. They are cyclic, so an element that lies in both commutes with both. Together they generate $G$, so it lies in the centre of $G$. The centre is normal, so it is $\lbrace e \rbrace$ or $G$. It is not $G$, for then every subgroup would be normal, $G$ would have no subgroups but the trivial two, and it would be cyclic. So it is $\lbrace e \rbrace$. Hence two maximal subgroups have only $e$ in common.

Let $M$ be a maximal subgroup with $m$ elements. Here $m > 1$, for if only $\lbrace e \rbrace$ were below $G$, any element other than $e$ would generate $G$. So $M$ is not normal, its normaliser is $M$ itself, and it has $n/m$ conjugates. Outside $e$ they hold together

$$\frac{n}{m}(m - 1) = n - \frac{n}{m} \ge \frac{n}{2}$$

elements. But they do not hold all $n - 1$, as $n/m$ is at least $2$. So [some element is left over][^halves]. It lies in a maximal subgroup of another family, and the conjugates of that one hold at least $n/2$ elements more. So $G$ has at least $n$ elements besides $e$, which is one too many. This way of arguing is called the method of the [smallest counterexample](/atom/tech.take-a-minimal-counterexample).

[^halves]: ![halves]
  Each family of conjugates needs at least $n/2$ places. The line on the right marks the $n - 1$ elements other than $e$. Two families do not fit.

::drills one-group

::live grp-sylow/single

## What to take with you

- When Sylow's theorem gives $1$ for a prime that divides the order only once, the elements of that order are counted. Add them up, and see how many of the group's elements are still without an order.
- If the arithmetic allows a second number, this does not show that such a group exists. Look for a group in which that many things are moved, and try to build it.
- When a group has been built with choices in it, see whether the choices show in the result. Here a different multiplier was only a different generator of the same subgroup of order $p$.
- To show that an unknown group is a known one, try to let it act on its own Sylow subgroups. If different elements move them differently, the labels show the whole group.
- Rules for generators bound a group from above. That nothing collapses is shown by an example in which the rules hold.

:::write whole-proof proof | One proof from memory
Let $p < q$ be primes such that $p$ does not divide $q - 1$. Prove that every group with $pq$ elements is cyclic. Then mark the place where you used that $p$ does not divide $q - 1$.
+++ hint
How many subgroups of order $q$ are there, and how many of order $p$? Which elements do they contain?
+++
The number of subgroups of order $q$ divides $p$ and is $1$ modulo $q$. As $p < q$, it is $1$. The number of subgroups of order $p$ divides $q$, so it is $1$ or $q$, and it is $1$ modulo $p$. If it were $q$, then $p$ would divide $q - 1$. *Here the condition is used.* So it is $1$.

An element of order $q$ generates the subgroup of order $q$, so there are $q - 1$ such elements, and in the same way $p - 1$ of order $p$. With $e$ these are $p + q - 1$ elements, and
$$pq - (p + q - 1) = (p - 1)(q - 1) > 0 .$$
So there is another element. By Lagrange's theorem its order divides $pq$, and it is not $1$, $p$ or $q$. So it is $pq$, and the element generates the group.
:::

## Problems

$S_n$ is the group of all permutations of $n$ things, and $\mathrm{Aff}_p(q)$ stands for the group of maps $x \mapsto cx + d$ on $\mathbb{Z}/q$ with $c^p = 1$. The last problem asks for a small number, and most of the work is in showing that nothing smaller will do.

::problem x.grp.sylow.order-pq.03

::problem x.grp.sylow.order-pq.13

::problem x.grp.sylow.order-pq.06
