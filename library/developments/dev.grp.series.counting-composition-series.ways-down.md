---
id: dev.grp.series.counting-composition-series.ways-down
title: In how many ways can a group be taken apart?
status: draft
commission: the reading "which-groups-can-taken-apart" of the inquiry "jordan-holder" in docs/proposals/levels
mathematics: dev.grp.series.counting-composition-series.ways-down/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Here are two groups with $1024$ elements. Each has ten pieces with two elements.

The cyclic one can be taken apart in only one way.

The other one is the product of ten groups with two elements. It can be taken apart in $10\,414\,855\,105\,976\,475$ ways.

:::write guess line
Where does this number come from? Begin with the product of two groups with two elements, and then three. And how many ways are there for the cyclic group with $60$ elements?
:::

## The first step decides

A way to take a group apart is [a composition series](/read/dev.grp.series.jordan-holder.two-routes-down). For the group with one element there is nothing to do, and this is one way. In every other finite group $G$ a composition series begins with a first step, to a normal subgroup $M \ne G$ that is as large as possible: no normal subgroup of $G$ lies strictly between $M$ and $G$. After that one has to take $M$ apart, and this can be done in any of the ways for $M$. So one only has to add.

:::atom grp.series.counting-composition-series | Add over the first steps
Let $c(G)$ be the number of composition series of a finite group $G$. Then $c(\lbrace e \rbrace) = 1$, and for every other $G$
$$c(G) = \sum_M c(M),$$
where $M$ runs over the maximal normal subgroups of $G$.

For the product of $n$ cyclic groups with $p$ elements, $p$ prime, it follows that
$$c(C_p^n) = \prod_{i=1}^n \frac{p^i - 1}{p - 1} .$$
If the numbers of elements of $A$ and $B$ have no common divisor except $1$, then
$$c(A \times B) = \binom{l(A) + l(B)}{l(A)}\,c(A)\,c(B),$$
where $l$ is the number of factors.
:::

The product of two groups with two elements has three subgroups with two elements, and each has one way. So there are $3$ ways.

:::pause
How many ways has the product $C_2 \times C_2 \times C_2$?
+++
A maximal subgroup has four elements and is a copy of $C_2 \times C_2$, with $3$ ways. There are seven of them. So there are $7 \cdot 3 = 21$ ways.
:::

Why seven? Write the elements as triples $(x_1, x_2, x_3)$ of numbers modulo $2$. A subgroup with index two is the set of solutions of *one linear equation*, such as $x_1 + x_3 = 0$. The equation is given by three coefficients that are not all zero. Conversely the left side of each such equation takes both values $0$ and $1$, so its solutions are a subgroup with index two. The solutions determine the equation, because the left side is $0$ on them and $1$ everywhere else. So there are $2^3 - 1 = 7$.

For ten factors there are $2^{10} - 1$ first steps, then $2^9 - 1$, and so on:
$$\begin{aligned} &1023 \cdot 511 \cdot 255 \cdot 127 \cdot 63 \cdot 31 \cdot 15 \cdot 7 \cdot 3 \cdot 1 \\ &\qquad = 10\,414\,855\,105\,976\,475 . \end{aligned}$$

::drills first-step

## Orders of prime factors

[For every divisor $d$ of $n$ the cyclic group with $n$ elements has exactly one subgroup with $d$ elements](/read/dev.grp.foundations.subgroups-of-cyclic.every-divisor). So a way down is a chain of divisors in which each step divides by one prime number. For $60$ one can begin with $30$, $20$ or $12$. In the end one has divided by $2, 2, 3, 5$, in some order. And every order is possible.

:::atom grp.series.composition-series-of-cyclic-groups | Cyclic groups
Let $n = p_1^{a_1} \cdots p_k^{a_k}$ with different primes $p_j$. The composition series of the cyclic group with $n$ elements correspond to the orders in which one can write the prime factors of $n$. So there are
$$\frac{(a_1 + \dots + a_k)!}{a_1! \cdots a_k!}$$
of them.
:::

For $60 = 2 \cdot 2 \cdot 3 \cdot 5$ these are $\frac{4!}{2!} = 12$ ways. [One can see them as paths][^sixty] in the picture of the divisors. For $1024$ the picture is a single line, and there is one path.

[^sixty]: ![sixty]
  The divisors of $60$, and beside each the number of ways from it down to $1$. At the bottom stands $1$, for the one way to stay there. Every other number is the sum of the numbers that are joined to it one step below.

::live grp-pieces/ways

::drills orders

## Only one way

Which groups have exactly one way? Each simple group, of course. The cyclic groups with $p^a$ elements. And others.

:::pause
How many ways has $S_{100}$? And $S_3$?
+++
One each. $S_{100}$ has only the [normal subgroups](/read/dev.grp.permutations.normal-subgroups-of-sn.two-notes) $\lbrace e \rbrace$, $A_{100}$ and $S_{100}$, and $A_{100}$ is simple. In $S_3$ the only step is to $A_3$, and $A_3$ has three elements.
:::

:::atom grp.series.false-unique-composition-series-implies-cyclic | Only one way, so cyclic?
"A finite group with only one composition series is cyclic."

No. $S_3$ has only one and is not commutative.
:::

For commutative groups it is right. There all subgroups are normal, and if any two of them are comparable, an element of the largest possible order generates everything.

How does one recognise such a group? By comparing the groups that occur on routes.

:::atom grp.series.unique-composition-series | When there is no choice
A finite group has exactly one composition series exactly if of any two of its subnormal subgroups one contains the other.
:::

*If there is only one complete route,* then every subnormal subgroup lies on it. For from $G$ to a subnormal subgroup $H$ there is a chain of steps, each to a normal subgroup, and one can go on from $H$ to $\lbrace e \rbrace$. Strike out repetitions. In a finite group one can insert further groups, each normal in the one before, until no new one can be inserted. This gives a complete route through $H$, and it is the only one. And of two groups on one route one contains the other.

*If any two are comparable,* and $G$ has more than one element, there is exactly one first step. There is a maximal normal subgroup because $G$ is finite, and two different ones do not contain each other. The same is true for the next group, whose subnormal subgroups are also subnormal in $G$, until one arrives at $\lbrace e \rbrace$. So there is never a choice.

## Which orders are possible?

For a finite cyclic group the pieces can be taken off in every order. That is not always so.

:::atom grp.series.false-every-order-of-factors-occurs | Every order?
"Every order of the composition factors of a group belongs to some composition series."

No. In $S_3$ one can first take off the piece with two elements and then the one with three. The other order does not occur, because $S_3$ has no normal subgroup with two elements.
:::

So the number of ways tells something that [the list of pieces](/read/dev.grp.pieces.large-lower-piece.two-blocks) does not. $C_6$ and $S_3$ have the same list $2, 3$. But $C_6$ has two ways and $S_3$ has one.

:::recall guess
Three ways for two factors, twenty-one for three, twelve for the cyclic group with $60$ elements. And the long number is a product of ten numbers, each one less than a power of two.
:::

:::note
*If $p$ were $1$.* For a cyclic group whose number of elements is a product of $n$ different primes there are $n!$ ways. For $C_p^n$ there are
$$1\,(1 + p)(1 + p + p^2) \cdots (1 + \dots + p^{n-1})$$
ways. If one writes $1$ in place of $p$, this is $1 \cdot 2 \cdot 3 \cdots n = n!$ again. There is no field with one element, so for the time being this is only a likeness. But it is a likeness that returns so often that one should remember it.
:::

:::write whole-proof proof | The recursion and the long number
(a) Show that $c(G) = \sum_M c(M)$ for a finite group $G \ne \lbrace e \rbrace$, where $M$ runs over the maximal normal subgroups.

(b) Show that the group of all $(x_1, \dots, x_n)$ with entries modulo $p$ has exactly $\frac{p^n - 1}{p - 1}$ subgroups of index $p$, and find $c(C_p^n)$.
+++ hint
For (b): a subgroup of index $p$ is a kernel. Of what?
+++ hint
Which linear equations have the same solutions?
+++
(a) A composition series $G > G_1 > \dots$ has a simple quotient $G/G_1$. By the correspondence for quotients this says that $G_1$ is a maximal normal subgroup. What follows after $G$ is a composition series of $G_1$. Conversely, if $M$ is a maximal normal subgroup, put $G$ in front of any composition series of $M$. This gives one of $G$. If $M = \lbrace e \rbrace$, the series of $M$ consists of $M$ alone, and one gets $G > \lbrace e \rbrace$. So the series of $G$ that begin with $M$ correspond to those of $M$.

(b) Subgroups are the same as subspaces here, since a multiple by a number modulo $p$ is a repeated sum. A subgroup $U$ of index $p$ is the kernel of a homomorphism onto a group with $p$ elements, so it is the set of solutions of an equation $a_1x_1 + \dots + a_nx_n = 0$ with coefficients that are not all $0$. Conversely, let such an equation have $a_j \ne 0$. If one takes $x_j = t/a_j$ and all other coordinates $0$, the left side has the value $t$, for any prescribed $t$ modulo $p$. So the map is onto, and its kernel has index $p$. There are $p^n - 1$ such equations. Two of them have the same solutions exactly if they are multiples of one another: if both have the kernel $U$, take a vector $v$ outside $U$. The two values at $v$ are different from $0$, so a multiple of the first has the same value at $v$ as the second. Then the two agree on $U$ and at $v$, so everywhere. So always $p - 1$ equations give the same subgroup, and there are $\frac{p^n - 1}{p - 1}$ subgroups.

For $n = 0$ there is one series. Let $n \ge 1$. All subgroups are normal. The maximal ones are exactly those of index $p$: a group whose index is a prime number lies in no other one except the whole. And if $U$ is a subspace of dimension less than $n - 1$, then $U$ and one vector outside $U$ span a larger subspace that is still not everything. So the first steps are the $\frac{p^n - 1}{p - 1}$ subgroups that we have counted. Each of them is a vector space of dimension $n - 1$, so it is a copy of $C_p^{n-1}$. So $c(C_p^n) = \frac{p^n - 1}{p - 1}\,c(C_p^{n-1})$, and with $c(\lbrace e \rbrace) = 1$ the product follows.
:::

## What to take with you

- To count the complete routes of a finite group with more than one element, add over the first steps. The rest is the same question for groups with fewer elements. The group with one element has one complete route, with no steps.
- A subgroup of index $p$ in $C_p^n$ is given by a linear equation $a_1x_1 + \dots + a_nx_n = 0$ in which not all $a_i$ are $0$. Two equations give the same one if they differ by a factor other than $0$.
- If a group has a composition series, its pieces are a list without order. Which orders occur is a property of the group.
- A finite group has only one way exactly if all its subnormal subgroups lie in one line: of any two, one contains the other.

## Problems

:::write city proof | Paths through a city
In a city the streets form a grid. You want to go from one corner to another that lies $a$ blocks to the east and $b$ blocks to the south, on a shortest way.

(a) Let $p$ and $q$ be two different primes. Show that the shortest ways correspond to the composition series of the cyclic group with $p^aq^b$ elements.

(b) Where can you be after $r$ blocks, with $0 \le r \le a + b$? Use this to show that
$$\sum_i \binom{r}{i}\binom{a + b - r}{a - i} = \binom{a + b}{a} .$$

(c) What does this say about the groups?
+++ hint
How many ways lead to the corner that lies $i$ blocks to the east and $r - i$ blocks to the south?
+++
(a) A subgroup is known by its index $p^iq^j$ with $0 \le i \le a$, $0 \le j \le b$. Let this be the corner that lies $i$ blocks to the east and $j$ to the south. A step of a composition series multiplies the index by $p$ or by $q$, so it is a block to the east or to the south.

(b) After $r$ blocks one stands $i$ blocks to the east and $r - i$ to the south, for exactly one $i$. Here $0 \le i \le a$ and $0 \le r - i \le b$. For $r = 0$ and for $r = a + b$ only one corner is possible, and between them often several. To this corner lead $\binom ri$ shortest ways, because one chooses which of the $r$ blocks go east. From there $a - i$ of the remaining $a + b - r$ blocks must go east, which gives $\binom{a + b - r}{a - i}$ ways. Here a binomial coefficient is $0$ if the corner does not exist or cannot be on the way. The sum over $i$ counts all shortest ways, and there are $\binom{a+b}{a}$.

(c) Every composition series of the group passes, after $r$ steps, through exactly one subgroup $U$ whose index has $r$ prime factors. If $G$ is the group, the number of series through $U$ is $c(G/U) \cdot c(U)$. The sum over these $U$ is $c(G)$.
:::

::problem x.grp.series.composition-factors-in-practice.12
