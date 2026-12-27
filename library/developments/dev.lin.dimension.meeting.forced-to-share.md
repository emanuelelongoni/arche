---
id: dev.lin.dimension.meeting.forced-to-share
title: How much must two subspaces share?
status: draft
commission: the reading "how-two-subspaces-meet" of the inquiry "dimension" in docs/proposals/levels (issue 1297)
checks: dev.lin.dimension.meeting.forced-to-share/checks/
mathematics: dev.lin.dimension.meeting.forced-to-share/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two different planes through the origin of space have [a whole line in common][^planes]. Try to put them so that they meet in one point only. It cannot be done.

[^planes]: ![planes]
  Two planes through the origin, and the line that they share.

In a space of four dimensions it can. Take the plane of all $(x, y, 0, 0)$ and the plane of all $(0, 0, z, w)$. They share the point $(0, 0, 0, 0)$ and nothing else. Nobody can see this, and yet it is quite certain.

Now take a space of ten dimensions, and in it two subspaces of dimension $7$. You may choose them as you like.

:::write guess line
How small can you make what the two have in common? Guess a dimension, and say why in one line.
:::

## Adding pairs

Let $U$ and $W$ be subspaces of a space. All vectors $u + w$ with $u$ in $U$ and $w$ in $W$ form a subspace, the *sum* $U + W$. How large is it?

Look at the *pairs* $(u, w)$. They form a space too, written $U \times W$, if one adds and scales in both places. Let $u_1, \dots, u_m$ be a basis of $U$ and $w_1, \dots, w_n$ one of $W$, both finite. Every pair $(u, w)$ is the sum of $(u, 0)$ and $(0, w)$, and $u$ and $w$ have exactly one name each in their bases. So every pair is a combination of the pairs $(u_i, 0)$ and $(0, w_j)$ in exactly one way, and these are a basis. So the pairs have dimension $\dim U + \dim W$.

Now add: $f(u, w) = u + w$. This is a linear map from the pairs onto $U + W$. What does it lose? We have $u + w = 0$ exactly if $w = -u$. Then $u$ lies in $U$, and since $u = -w$ it lies in $W$ too. So the kernel consists of the pairs $(x, -x)$ with $x$ in both subspaces. It has the same dimension as $U \cap W$, because $x \mapsto (x, -x)$ is an isomorphism between the two.

[What is lost and what is left](/read/dev.lin.dimension.equal.two-for-one) add up to the whole. That is all.

:::atom lin.dimension.grassmann | The dimension formula for two subspaces
Let $U$ and $W$ be finite-dimensional subspaces of a vector space. Then $U \cap W$ and $U + W$ are finite-dimensional, and [the four numbers][^diamond] satisfy

$$\begin{aligned} & \dim (U + W) + \dim (U \cap W) \\ & \quad = \dim U + \dim W . \end{aligned}$$
:::

[^diamond]: ![diamond]
  Four subspaces, each at the height of its dimension. The two dashed lines are equally steep: from $U \cap W$ to $U$ one climbs as far as from $W$ to $U + W$.

And how does this answer the question? Let both subspaces lie in a space $V$ of finite dimension. Then the sum lies in $V$ too, so its dimension is at most $\dim V$. So

$$\dim (U \cap W) \ge \dim U + \dim W - \dim V .$$

:::aloud
$U \cap W$ | U intersected with W
$U \times W$ | U times W
:::

In ten dimensions two subspaces of dimension $7$ share at least dimension $4$. There is no room for them to share less. And $4$ occurs: if $e_1, \dots, e_{10}$ is a basis, then the span of the first seven vectors and the span of the last seven share the span of $e_4, \dots, e_7$. In space two planes share at least $2 + 2 - 3 = 1$. In four dimensions this gives $2 + 2 - 4 = 0$, and we have seen that $0$ occurs.

::live lin-dimension/room

:::pause
Let $V$ have dimension $n$, and let $H_1, \dots, H_k$ be subspaces of dimension $n - 1$. How small can their intersection be? What does this say about $k$ equations?
+++
With one more $H$ the dimension of the intersection $D$ falls by at most $1$: $\dim (D \cap H) \ge \dim D + (n - 1) - n$. So after $k$ steps it is at least $n - k$. For $k \le n$ this occurs: in $K^n$ let $H_i$ consist of the vectors whose entry number $i$ is $0$. For $k > n$ the intersection can be $\{0\}$.

The solutions of one equation $a_1x_1 + \dots + a_nx_n = 0$, with coefficients that are not all $0$, have dimension $n - 1$. So $k$ such equations have solutions of dimension at least $n - k$. If $k < n$, there is a solution other than $0$.
:::

::drills pairs

## What is left without $W$

If one [makes a subspace $W$ zero](/read/dev.lin.spaces.quotient.make-it-zero), how large is the space $V/W$ that remains?

:::atom lin.dimension.quotient | The dimension of a quotient space
Let $V$ be a finite-dimensional vector space, and let $W$ be a subspace of $V$. Then

$$\dim (V/W) = \dim V - \dim W .$$
:::

For the map that sends $v$ to its class $v + W$ is linear, it reaches everything, and it loses exactly $W$.

The quotient is a new space. But inside $V$ too there is something that can stand for "the rest".

:::atom lin.dimension.complement | Every subspace has a complement
Let $V$ be a vector space, of any dimension, and let $W$ be a subspace. There is a subspace $C$ with $W + C = V$ and $W \cap C = \{0\}$. Such a $C$ is called a *complement* of $W$. Every vector of $V$ is then $w + c$ for exactly one $w \in W$ and one $c \in C$.
:::

This was [proved with bases](/read/dev.lin.bases.existence.always-a-basis). What is new is the count. In finite dimension the formula for two subspaces gives $\dim V + 0 = \dim W + \dim C$. So *all* complements of $W$ have the same dimension, $\dim V - \dim W$. There are in general many of them, and none is better than the others. (Only $\{0\}$ and $V$ have just one.) The quotient is there only once.

::drills rest

## Three subspaces

The formula for two subspaces looks like a rule for counting sets. If two sets are put together, one counts both and subtracts what was counted twice. For three sets there is such a rule too. So one expects:

:::atom lin.dimension.false-three-subspaces | Inclusion and exclusion for three subspaces?
For all finite-dimensional subspaces $U$, $V$, $W$ of a vector space

$$\begin{aligned} & \dim (U + V + W) \\ & = \dim U + \dim V + \dim W \\ & \quad - \dim (U \cap V) - \dim (U \cap W) \\ & \quad - \dim (V \cap W) + \dim (U \cap V \cap W) . \end{aligned}$$
:::

:::pause
This is false. Find a counterexample that is as small as possible.
+++
Take [three different lines][^three] through $0$ in a plane. Any two meet only in $0$. So the right side is $1 + 1 + 1 = 3$. But the sum is the plane, of dimension $2$.

It cannot be done in a smaller space. In dimension $0$ or $1$ the only subspaces are $\{0\}$ and the whole, and for them the formula holds.
:::

[^three]: ![three]
  Three lines in a plane. The third lies in the sum of the first two, and meets neither outside of $0$.

Could *another* formula with the same seven dimensions on the right be true, a cleverer one? No. Compare the three lines in the plane with the three axes in space. In both cases all three dimensions are $1$, and all intersections have dimension $0$. But the first sum has dimension $2$, and the second has dimension $3$. So the dimension of the sum of three subspaces is *not decided* by those of the subspaces and of their intersections.

Where does the reason break down? Take three sets $A$, $B$ and $C$. The part of $C$ that lies in $A$ or $B$ is made of the part in $A$ and the part in $B$. For subspaces the part of $W$ that lies in $U + V$ can be larger than the sum of the part in $U$ and the part in $V$. The third line lies wholly in $U + V$, and its parts in $U$ and in $V$ are only $\{0\}$.

::live lin-dimension/three-flats

::drills three

## Dimension without a single vector

We found the dimension by counting vectors in a basis. Can one see it without naming a vector?

Think of a finite set. How many elements has it? Begin with the empty set, and make it larger step by step, up to the whole. If one goes as slowly as possible, the number of steps is the number of elements. One counts the elements, and never speaks of one.

:::atom lin.exchange.chains | The dimension is the length of the longest chain of subspaces
Let $V$ be a vector space over a field. A *chain* of length $k$ consists of subspaces $U_0 \subsetneq U_1 \subsetneq \dots \subsetneq U_k$.

- If $V$ has finite dimension $n$, then every chain has length at most $n$, and [there is one of length $n$][^chain]. A chain that is shorter can be made longer by adding a subspace, at an end or in between.
- If $V$ has no finite basis, there are chains of every finite length.
:::

:::aloud
$U_0 \subsetneq U_1$ | U nought is contained in U one, and not equal to it
:::

[^chain]: ![chain]
  A chain of length $3$ in space: the origin, a line, a plane, and the whole space. The numbers are the dimensions.

:::pause
Why is no chain longer than $n$? And where is there room, if a chain is shorter?
+++
A subspace of $U_{i+1}$ that has the same dimension is all of $U_{i+1}$. So the dimension grows by at least $1$ in each step, and it never exceeds $n$.

If a chain is shorter than $n$, then it does not begin with $\{0\}$, or it does not end with $V$, or some step grows by at least $2$. Otherwise the dimension would climb from $0$ to $n$ by ones, and that takes $n$ steps. In the first two cases add $\{0\}$ or $V$. In the last one take a basis of the smaller subspace, and add *one* vector of the larger one that is not in the smaller one. The span of all these vectors lies strictly between the two.

And if $V$ has no finite basis? Begin with $\{0\}$ and add a vector that is not yet reached, again and again. A finite number of vectors never spans $V$, so this does not stop.
:::

This is more than a curiosity. In other parts of mathematics there need not be bases, but there are still chains. There one *defines* a dimension like this. And [groups have chains of subgroups][^groups] too, if you have met them.

[^groups]: One takes chains from $\{1\}$ to the whole group in which each subgroup is normal in the next, and into which no further one can be inserted. Then each step is not only a number, but a group. What two such chains have in common is said by the [theorem of Jordan and Hölder](/inquiry/jordan-holder).

::drills chains

:::write whole-proof proof | Two subspaces
Let $U$ and $W$ be finite-dimensional subspaces of a vector space. Prove without looking back that $\dim (U + W) + \dim (U \cap W) = \dim U + \dim W$. Then let both lie in a space $V$ of finite dimension with $\dim U + \dim W > \dim V$. Prove that they share a vector other than $0$.
+++ hint
Which linear map goes from the pairs $(u, w)$ to $U + W$? What is its kernel?
+++
Let $U \times W$ be the space of the pairs $(u, w)$. If $(u_i)$ and $(w_j)$ are bases of $U$ and $W$, then every pair is $(u, w) = \sum a_i (u_i, 0) + \sum b_j (0, w_j)$ with exactly one choice of the numbers. So the pairs $(u_i, 0)$ and $(0, w_j)$ are a basis, and $\dim (U \times W) = \dim U + \dim W$.

The map $f(u, w) = u + w$ from $U \times W$ to $U + W$ is linear, and it is surjective by the definition of $U + W$. If $f(u, w) = 0$, then $u = -w$ lies in $U \cap W$. So the kernel consists of the pairs $(x, -x)$ with $x \in U \cap W$. The map $x \mapsto (x, -x)$ is an isomorphism from $U \cap W$ to the kernel, so both have the same dimension.

The dimensions of kernel and image add up to that of $U \times W$. This is the formula.

Now $U + W$ is a subspace of $V$, so $\dim (U + W) \le \dim V$. So $\dim (U \cap W) \ge \dim U + \dim W - \dim V > 0$, and $U \cap W$ is not $\{0\}$.
:::

:::recall guess
This was your guess for ten dimensions:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The dimensions of the sum and of the intersection add up to $\dim U + \dim W$. The reason is the map that adds pairs.
- If the dimensions of two subspaces add up to more than that of the space, they share more than $0$. One knows it without seeing it.
- A quotient and every complement have the dimension that is missing.
- For three subspaces the dimensions of the intersections do not decide that of the sum.
- A finite dimension is the length of the longest chains of subspaces.
:::

## Problems

:::note
![beats]
One drummer repeats after $4$ beats, the other after $6$. The height of a bar is the loudness. Dark bars show the pattern once, pale ones its repetition.
:::

:::write drummers proof | Two drummers
At every beat a drummer strikes with some loudness, a real number. The first drummer repeats a pattern of $4$ beats for ever, the second a pattern of $6$ beats. You hear them one after the other, each from the first beat. After how many beats can you be sure that they play the same?

Let $U$ be the space of all sequences $a_0, a_1, a_2, \dots$ of real numbers with $a_{n+4} = a_n$ for all $n$, and $W$ the space of those with $a_{n+6} = a_n$.

(a) Find $\dim U$, $\dim W$, $\dim (U \cap W)$ and $\dim (U + W)$.

(b) Show that $7$ beats are not enough: there are a sequence in $U$ and a different one in $W$ that agree in the first $7$ beats.

(c) Show that $8$ beats are enough.
+++ hint
For (a): a sequence in both spaces also satisfies $a_{n+2} = a_{n+6-4} = a_n$. Why?
+++ hint
For (b): take the map from $U + W$ to $\mathbb{R}^7$ that keeps the first seven entries. What does it lose?
+++ hint
For (c): show that every sequence $s$ in $U + W$ satisfies $s_{n+8} = -s_{n+6} + s_{n+2} + s_n$. Check it for $U$ and for $W$.
+++
(a) A sequence in $U$ is decided by its first $4$ entries, which can be anything. So $\dim U = 4$, and in the same way $\dim W = 6$. Let $a$ lie in both. Then $a_{n+2} = a_{n+2+4} = a_{n+6} = a_n$. So $a$ repeats after $2$ beats. Conversely such a sequence lies in both spaces. So $\dim (U \cap W) = 2$, and $\dim (U + W) = 4 + 6 - 2 = 8$.

(b) The map that keeps the first $7$ entries goes from a space of dimension $8$ to one of dimension $7$. So its kernel is not $\{0\}$. There are $a$ in $U$ and $b$ in $W$ such that $a + b$ is not the sequence $0$, but its first $7$ entries are $0$. Then $a$ and $-b$ agree in the first $7$ beats, and they are different.

(c) Let $s$ be in $U$. Then $s_{n+8} = s_n$ and $s_{n+6} = s_{n+2}$, so $s_{n+8} = -s_{n+6} + s_{n+2} + s_n$. Let $s$ be in $W$. Then $s_{n+8} = s_{n+2}$ and $s_{n+6} = s_n$, and the same equation holds. So it holds for sums too. Now let $a$ in $U$ and $b$ in $W$ agree in the first $8$ beats. Then $s = a - b$ lies in $U + W$, and its first $8$ entries are $0$. By the equation the next one is $0$, and so on. So $a = b$.

With periods $p$ and $q$ the answer is $p + q - d$ beats, where $d$ is the greatest number that divides both. This is not proved here. Can you do it?
:::

:::write no-common-factor proof | Two polynomials without a common factor
Let $f$ and $g$ be polynomials of degree $m \ge 1$ and $n \ge 1$ over a field. Suppose that no polynomial of degree at least $1$ divides both. Show that there are polynomials $a$ of degree less than $n$ and $b$ of degree less than $m$ with

$$af + bg = 1 .$$

You may use that for such $f$ and $g$ every polynomial that is divisible by both is divisible by $fg$.
+++ hint
All multiples $af$ with $\deg a < n$ form a space, and so do all $bg$ with $\deg b < m$. In which space do both lie?
+++
Let $V$ be the space of the polynomials of degree less than $m + n$, with $0$ among them. So $\dim V = m + n$. Let $U$ be the set of all $af$ with $a = 0$ or $\deg a < n$, and $W$ the set of all $bg$ with $b = 0$ or $\deg b < m$. Both are subspaces of $V$. The map $a \mapsto af$ is injective, so $\dim U = n$, and in the same way $\dim W = m$.

A polynomial in $U \cap W$ is divisible by $f$ and by $g$, so by $fg$, which has degree $m + n$. But its own degree is less than $m + n$. So it is $0$, and $\dim (U \cap W) = 0$.

By the formula $\dim (U + W) = n + m = \dim V$. So $U + W = V$. In particular $1$ lies in $U + W$, and this is the claim. As $U \cap W = \{0\}$, there is even only one such pair.

For two whole numbers whose only positive common divisor is $1$ [there are such $a$ and $b$ too](/read/dev.nt.division.linear-equation.reached-from-two), but not only one pair. There one finds them by dividing again and again. Here we did not have to find them: two spaces share only $0$, and their dimensions add up to that of the whole, so together they fill it.
:::
