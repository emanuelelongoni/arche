---
id: dev.grp.solvable.orders.harmless-numbers
title: Which numbers of elements allow only solvable groups?
status: draft
commission: the reading "which-orders-make-every-group" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.orders.harmless-numbers/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

There are exactly $6065$ groups with at most $200$ elements, if one counts groups that differ only in the names of their elements once. *How many of them are not solvable?*

:::write guess line
A half, a tenth, a hundredth? You know one with $60$ elements, the group $A_5$ of the even permutations of five letters. Use it to make others. Which numbers of elements do you reach?
:::

There are only $6$, [counted with a computer][^six]. So among a thousand small groups one meets about one that is not solvable. And they have only four different orders: $60$, $120$, $168$ and $180$. All other orders up to $200$ seem to be harmless: whatever group one takes with so many elements, it is solvable. *How can one see from a number alone that it is harmless?*

[^six]: One with $60$ elements, three with $120$, one with $168$ and one with $180$. The program GAP has a list of all small groups. There `AllSmallGroups(Size, [1..200])` gives the $6065$ groups, and one asks each of them with `IsSolvableGroup`.

## What stands in the way

Let $G$ be a finite group that is not solvable. If it has a normal subgroup $N$ other than $\{e\}$ and $G$, then one takes it apart into $N$ and $G/N$. [If both were solvable, $G$ would be too](/read/dev.grp.solvable.rounds.four-books). So one of the two is not solvable, and it is smaller. [Go on with this one.][^apart]

[^apart]: ![apart]
  The group $S_5$ falls apart into $A_5$ and a group with two elements.

:::pause
Where does this end? And what do you know about the number of elements of the group at the end?
+++
The groups get smaller, so it ends. At the end stands a group that is not solvable and has no normal subgroup except $\{e\}$ and itself. So it is a simple group, and it is not commutative. The number of its elements divides $|G|$, because in each step $|N|$ and $|G/N|$ divide the number of elements before.
:::

*A finite group that is not solvable contains a simple group that is not commutative, in [one of its layers](/read/dev.grp.series.jordan-holder.two-routes-down).* So if no such simple group has an order that divides $n$, every group with $n$ elements is solvable. And the other way round?

:::pause
Let $S$ be a simple group that is not commutative, and let $|S|$ divide $n$. Find a group with $n$ elements that is not solvable.
+++
Fill up with a cyclic group: $S \times C_{n/|S|}$ has $n$ elements. It contains a copy of $S$. A simple group that is not commutative is equal to its derived subgroup, so it is not solvable. And subgroups of solvable groups are solvable.
:::

:::atom grp.layers.orders | Orders that allow only solvable groups
Let $n \ge 1$. Every group with $n$ elements is solvable if and only if no simple group that is not commutative has an order that divides $n$.
:::

It is a mistake to ask only for simple groups with exactly $n$ elements.

:::atom grp.solvable.false-reduction-without-divisor-closure | Is it enough to look at n itself?
If there is no simple group with $n$ elements that is not commutative, then every group with $n$ elements is solvable.
:::

This is false for $n = 120$. [No simple group has $120$ elements][^onetwenty], but $S_5$ is not solvable. *One has to ask the divisors too.* Here it is $60$.

[^onetwenty]: Such a group would have six subgroups with five elements. Moving these around, it would be a subgroup of $A_6$ of index $3$. But $A_6$ is simple and has more than six elements, so it cannot move three cosets.

So one can go through whole sets of orders at once. Let $D$ be a set of numbers that contains with each number all its divisors. If no simple group that is not commutative has its order in $D$, then [all groups with an order in $D$ are solvable](/atom/grp.solvable.solvable-orders-reduce-to-simple).

:::pause
Which of these sets contain with each number all its divisors: the odd numbers, the numbers below $60$, the numbers $2^a \cdot 3^b$ with whole $a, b \ge 0$, the multiples of $6$?
+++
The first three. The multiples of $6$ do not, since $3$ divides $6$ and is not a multiple of $6$.
:::

## Sixty

How far does one get? A whole theory shows [how a number forbids a simple group](/read/dev.grp.sylow.simple-orders.what-a-number-forbids). It says that below $60$ there is no simple group that is not commutative.

:::atom grp.solvable.order-below-60-solvable | Below sixty
Every group with fewer than $60$ elements is solvable.
:::

:::pause
And with exactly $60$ elements? You may use that [every simple group with $60$ elements is a copy of $A_5$](/read/dev.grp.sylow.order-sixty.only-one-simple-group).
+++
Let $G$ have $60$ elements and not be solvable. If it had a normal subgroup $N$ other than $\{e\}$ and $G$, then $N$ and $G/N$ would have fewer than $60$ elements. So both would be solvable, and $G$ too. So $G$ is simple, and it is a copy of $A_5$.
:::

:::atom grp.solvable.smallest-nonsolvable-group | The first one
A group with at most $60$ elements that is not solvable is a copy of $A_5$.
:::

## Up to a thousand

Up to $1000$ there are [only five orders of simple groups that are not commutative][^five], namely $60, 168, 360, 504$ and $660$. With the theorem one can now mark the numbers up to $1000$ that allow a group that is not solvable.

[^five]: That the list is complete is a long piece of work. It was done by hand in the $1890$s, by Frank Cole, William Burnside and others, and we take it over here.

:::pause
Three of the five numbers are multiples of $60$. Which one is left over apart from $168$? How many numbers up to $1000$ are marked?
+++
$504 = 3 \cdot 168$. So $360$ and $660$ are multiples of $60$, and $504$ is one of $168$. Hence the marked numbers are the multiples of $60$ and of $168$. There are $16$ and $5$ of them up to $1000$. The multiples of both are the multiples of $60 \cdot 168 / 12 = 840$, because $12$ is the greatest common divisor of $60$ and $168$. Up to $1000$ this is only $840$ itself. So $16 + 5 - 1 = 20$ numbers are marked.
:::

::live grp-solvable/orders

*Only $20$ of the first $1000$ numbers allow a group that is not solvable.* The other $980$ are harmless.

::drills orders

## Large sets of harmless numbers

There are theorems that declare infinitely many numbers harmless.

- If the prime factors of $n$ are at most two different ones, every group with $n$ elements is solvable. This is [Burnside's theorem](/read/dev.grp.extensions.prime-power-class.two-primes). It was proved in $1904$ with traces of matrices.
- If $n$ is odd, every group with $n$ elements is solvable. [Walter Feit and John Thompson](/atom/grp.solvable.feit-thompson) proved this in $1963$. The proof fills $255$ pages, and [nobody knows a short one][^ft]. We only quote it.

[^ft]: William Burnside had suspected it more than fifty years before. In $2012$ Georges Gonthier and others finished a proof that a computer has checked in every step. It follows later, revised versions of the original proof.

:::pause
What does the theorem of Feit and Thompson say about simple groups?
+++
The odd numbers contain with each number all its divisors. So it says the same as this: no finite simple group that is not commutative has an odd number of elements. By the theorems of [Cauchy](/read/dev.grp.actions.cauchy.rotating-tuples) and Lagrange one can also say that every *finite* simple group that is not commutative contains an element $x \ne e$ with $x^2 = e$.
:::

:::write whole-proof proof | The theorem, with nothing in front of you
Let $D$ be a set of positive integers that contains with each number all its divisors, and suppose that no simple group that is not commutative has its order in $D$. Prove that every group whose order lies in $D$ is solvable.
+++ hint
Suppose there is a counterexample, and take one with the fewest elements.
+++
Suppose not, and among the groups with order in $D$ that are not solvable let $G$ be one with the fewest elements. $G$ is not commutative, because commutative groups are solvable. So by assumption $G$ is not simple. As $G \ne \{e\}$, there is a normal subgroup $N$ with $\{e\} \ne N \ne G$.

The numbers $|N|$ and $|G/N|$ divide $|G|$, so they lie in $D$. Both are smaller than $|G|$. By the choice of $G$ the groups $N$ and $G/N$ are solvable. But then $G$ is solvable. This is a contradiction.
:::

:::recall guess
This was your guess about the share:
:::

Six groups of $6065$ are about one in a thousand. And only the multiples of $60$ and of $168$ can have one at all, up to $1000$. How many numbers are these?

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- All groups with $n$ elements are solvable exactly if no simple group that is not commutative has an order that divides $n$.
- Ask the divisors, not only $n$ itself.
- The proof takes a counterexample with the fewest elements. It has to be simple.
- The smallest group that is not solvable is $A_5$ with $60$ elements.
- Up to $1000$ only the multiples of $60$ and of $168$ allow a group that is not solvable.
:::

## Problems

::problem x.grp.solvable.orders-and-symmetric-groups.10

:::write three-primes proof | A product of three different primes
Let $p < q < r$ be primes. Show that every group with $pqr$ elements is solvable. You may use Sylow's theorem.
+++ hint
Count the elements of the orders $r$, $q$ and $p$ in a simple group.
+++
The divisors of $pqr$ are $1$, the primes, the products of two of them and $pqr$. A group with a prime number of elements is commutative. In a group with a product of two different primes the Sylow subgroup for the larger prime is normal, so the group is not simple. So let $G$ be simple with $pqr$ elements.

The number of subgroups with $r$ elements is not $1$, it divides $pq$, and it is $1$ more than a multiple of $r$. As $p, q < r$, it is $pq$. These subgroups meet only in $e$, so they contain $pq(r - 1)$ elements of order $r$. The number of subgroups with $q$ elements is not $1$, it divides $pr$, and it is $1$ more than a multiple of $q$. As $p < q$, it is at least $r$. This gives at least $r(q - 1)$ elements of order $q$. The number of subgroups with $p$ elements is not $1$ and divides $qr$, so it is at least $q$. This gives at least $q(p - 1)$ elements of order $p$. Together with $e$ there are at least

$$\begin{aligned} & pq(r-1) + r(q-1) + q(p-1) + 1 \\ & \quad = pqr + qr - r - q + 1 \\ & \quad = pqr + (q-1)(r-1) \end{aligned}$$

elements. This is more than $pqr$. So such a simple group does not exist, and the theorem applies.
:::

::problem x.grp.solvable.orders-and-symmetric-groups.17
