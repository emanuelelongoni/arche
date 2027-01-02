---
id: dev.grp.series.composition-series-iff-chain-conditions.no-last-piece
title: What can stop the dismantling from ending?
status: draft
commission: the reading "what-can-stop-dismantling-from" of the inquiry "jordan-holder" in docs/proposals/levels
mathematics: dev.grp.series.composition-series-iff-chain-conditions.no-last-piece/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the whole numbers $\mathbb Z$ with addition and divide by the even numbers. One piece with two elements is gone. What is left to take apart are the even numbers. But as a group they look *exactly like* $\mathbb Z$.

Now take all complex numbers $z$ for which one of the powers $z^2, z^4, z^8, z^{16}, \dots$ is $1$, with multiplication. Call this group $T$. Divide it by $\lbrace 1, -1 \rbrace$.

:::write guess line
What does the quotient $T/\lbrace 1, -1 \rbrace$ look like? And do you think that an infinite group can have a finite list of simple pieces at all?
:::

## A group that is a copy of its part

Squaring, $z \mapsto z^2$, is a homomorphism from $T$ to $T$. Its kernel is $\lbrace 1, -1 \rbrace$. And every element of $T$ is a square of an element of $T$, for if $z^{2^n} = 1$ and $w^2 = z$, then $w^{2^{n+1}} = 1$. So [$T/\lbrace 1, -1 \rbrace$ is isomorphic to $T$](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

::live grp-pieces/fold

Suppose that $T$ has a complete route, with $l$ pieces. [The pieces of a normal subgroup and of the quotient make up all pieces](/read/dev.grp.series.length-additive.pieces-of-the-cube). The subgroup $\lbrace 1, -1 \rbrace$ is one piece. The quotient is a copy of $T$, so it has $l$. That gives
$$l = 1 + l .$$

There is no such number. So $T$ has no complete route.

:::pause
Do the same for $\mathbb Z$.
+++
The even numbers are a normal subgroup isomorphic to $\mathbb Z$, and the quotient has two elements, so it is one piece. Again $l = l + 1$.
:::

:::atom grp.pieces.no-copy | No copy of a part of itself
Let $G$ have a composition series.

(a) If $N \ne \lbrace e \rbrace$ is a normal subgroup, then $G/N$ is not isomorphic to $G$.

(b) If $H \ne G$ is a subnormal subgroup, then $H$ is not isomorphic to $G$.
:::

*Subnormal* means that $H$ occurs on some route down from $G$, so that each group is normal in the one before. The proof is what we have just done. Whenever one divides by a normal subgroup other than $\lbrace e \rbrace$, or takes a step down to a smaller normal subgroup, the number of pieces falls. And isomorphic groups have the same number.

:::atom grp.series.false-every-group-has-a-composition-series | Can every group be taken apart?
"Every group has a composition series."

No. $\mathbb Z$ has none.
:::

::drills copies

## Two ways to fail

$\mathbb Z$ and $T$ fail in opposite ways. Let us look for the place.

In $\mathbb Z$ there is always a next step. From $\mathbb Z$ one goes to $2\mathbb Z$, then to $4\mathbb Z$, to $8\mathbb Z$. Each step takes a simple piece off. But one never arrives at $0$. [The ladder has no lowest rung above the ground][^ladders].

[^ladders]: ![ladders]
  Left $\mathbb Z$: one can go down for ever. Right $T$: from the top there is no first step.

And $T$? What are its subgroups? For each $n$ let $T_n$ be the group of the $z$ with $z^{2^n} = 1$. It is cyclic with $2^n$ elements, and
$$\lbrace 1 \rbrace = T_0 < T_1 < T_2 < T_3 < \cdots .$$

:::pause
Show that $T$ has no other subgroups except $T$ itself.
+++
Let $H$ be a subgroup. If $H = \lbrace 1 \rbrace$, it is $T_0$. Otherwise it has elements other than $1$. For $n \ge 1$ an element that lies in $T_n$ and not in $T_{n-1}$ has the order $2^n$, so it generates $T_n$. If $H$ contains such elements for arbitrarily large $n$, then $H$ contains all $T_n$, and $H = T$. Otherwise take the largest $n$ for which there is one. Then $T_n$ lies in $H$, and $H$ has no element outside $T_n$. So $H = T_n$.
:::

So from every $T_n$ one arrives at the ground after $n$ steps. But how should one *begin*? A first step would be a largest subgroup $M \ne T$. There is none, since $T_n$ lies in $T_{n+1}$. The ladder has no highest rung below the top.

:::atom grp.series.max-and-min-are-independent | One without the other
In $\mathbb Z$ no chain of subgroups $H_1 < H_2 < H_3 < \cdots$ rises for ever, but there are chains that fall for ever. In the group of the complex numbers $z$ with $z^{2^n} = 1$ for some $n$, no chain falls for ever, but there is one that rises for ever.
:::

::drills ladders

## No other obstacle

It is a pleasant surprise that nothing else can go wrong.

:::atom grp.series.chain-conditions | Chains that stop
A group satisfies the *maximal condition on subnormal subgroups* if there is no infinite rising chain $H_1 < H_2 < H_3 < \cdots$ of subnormal subgroups. It satisfies the *minimal condition* if there is no infinite falling chain $H_1 > H_2 > H_3 > \cdots$ of them.
:::

:::atom grp.series.composition-series-iff-chain-conditions | Exactly these two
A group has a composition series exactly if it satisfies the maximal and the minimal condition on subnormal subgroups. If it has one with $l$ factors, then no chain $H_0 < H_1 < \dots < H_m$ of subnormal subgroups has more than $l$ steps.
:::

*If there is a complete route,* then along a chain of subnormal subgroups the number of pieces grows at each step. Is this clear? One needs that $H_i$ is subnormal not only in $G$ but also in $H_{i+1}$. Cut a route from $G$ down to $H_i$ with $H_{i+1}$: the intersections are again normal in one another. So $H_i$ is subnormal in $H_{i+1}$, and it has fewer pieces. So the chain has at most $l$ steps.

*Now let both conditions hold.* We go down.

**A first step exists.** Let $G \ne \lbrace e \rbrace$. We look for a normal subgroup $M \ne G$ that lies in no larger one except $G$. Begin with $\lbrace e \rbrace$. If there is a normal subgroup strictly between it and $G$, take it. If there is one strictly between that one and $G$, take it, and so on. This rises, and so it must stop. Where it stops we have $M$. The quotient $G/M$ is simple.

**From each rung there is a next one.** The group $M$ satisfies the maximal condition as well, since a subnormal subgroup of $M$ is one of $G$. So one can go on in the same way, as long as one has not arrived.

**It ends.** The groups on the way form a falling chain of subnormal subgroups. It stops, and it can only stop at $\lbrace e \rbrace$.

:::pause
Which of the two conditions was used at which place?
+++
The maximal condition gives each *next* step. The minimal one says that there are only finitely many steps. In $T$ the first fails, in $\mathbb Z$ the second.
:::

## Infinite, and in one piece

Does a complete route force the group to be finite? For commutative groups yes, since then [every piece has a prime number of elements](/atom/grp.series.abelian-composition-series). In general it does not.

:::atom grp.series.eg-infinite-simple-group | One piece with infinitely many elements
The even permutations of the points $1, 2, 3, \dots$ that move only finitely many points form an infinite group. It is simple. So it has a composition series with a single step.
:::

[Why it is simple](/read/dev.grp.renaming.no-sign.endless-hotel) one sees by looking at two elements at a time: they live among finitely many points. Call this group $A$.

This group is a good test for the words in our statements. The permutations in $A$ that leave the point $1$ alone form a subgroup. It moves the points $2, 3, 4, \dots$, and if one calls these $1, 2, 3, \dots$, it is $A$ again. So $A$ *is* isomorphic to a smaller subgroup of itself, [although it has a complete route][^shift]. In (b) the word "subnormal" is needed.

[^shift]: ![shift]
  The even permutations that leave the first point alone, with new names for the points. It is the whole group again.

It even contains subgroups that have no complete route at all.

:::atom grp.series.false-subgroups-inherit-composition-series | And the subgroups?
"If a group has a composition series, then so does each of its subgroups."

No. The group $A$ contains the circles $(1\,2\,3)$, $(4\,5\,6)$, $(7\,8\,9)$, … They commute with one another and generate a group that is infinite and commutative. It has no composition series.
:::

:::recall guess
Yes, an infinite group can have a finite list, even a list with a single entry. But $T/\lbrace 1, -1 \rbrace$ is again $T$, and so $T$ has no list.
:::

::drills infinite-pieces

## The test is only a test

If a group is a copy of a proper quotient or of a smaller normal subgroup, it has no complete route. Can one turn this around?

Take the rational numbers $\mathbb Q$ with addition. The group is infinite and commutative, so it has no complete route.

- A quotient $\mathbb Q/N$ with $N \ne 0$ is never a copy of $\mathbb Q$. For let $m \ne 0$ be in $N$. Every rational number $x$ has a multiple $kx$ with $k \ge 1$ that is a multiple of $m$. So in $\mathbb Q/N$ every element has finite order.
- A subgroup $H \ne \mathbb Q$ is never a copy of $\mathbb Q$. In a copy of $\mathbb Q$ one can divide by every whole number $b \ge 1$: for every $h$ there is a $y$ with $by = h$. So with $h \ne 0$ also $\frac hb$ lies in $H$, and with it all $a \cdot \frac hb$. These are all rational numbers.

So $\mathbb Q$ passes our test and still cannot be taken apart. That a group passes the test does not yet prove that there *is* a complete route.

:::write whole-proof proof | The test, from memory
Let $G$ be a group with a composition series, and $f : G \to G$ a homomorphism that is onto. Show that $f$ is injective. Then give a group for which this is false.
+++ hint
Count the pieces of $G$, of the kernel and of the image.
+++
Let $N$ be the kernel of $f$. Then $G/N \cong G$. By the theorem on the pieces of two parts $N$ has a composition series, and $l(G) = l(N) + l(G/N) = l(N) + l(G)$, where $l$ is the number of pieces. So $l(N) = 0$, and $N = \lbrace e \rbrace$, because a complete route of $N$ without a step begins and ends with $N$, and it ends with $\lbrace e \rbrace$. So $f$ is injective.

For the group of the complex numbers $z$ with $z^{2^n} = 1$ for some $n$ squaring is onto, but $-1$ and $1$ have the same square.
:::

## What to take with you

- If a quantity is finite and adds up, then $l = l + 1$ is a proof that something does not exist.
- Going down can fail in two ways: there is no next step, or there is no end.
- "Take a larger one as long as there is one" ends if rising chains stop. That is how one finds an object that lies in no larger one. There may be several of them.
- That a test finds many cases does not mean that it finds all.

## Problems

:::write polynomials proof | Two operations on polynomials
Let $P$ be the vector space of all polynomials with real coefficients. Allow only subspaces $U$ that $D$ carries into themselves, where $D$ is the derivative.

(a) Find all allowed subspaces of $P$.

(b) Is there a finite chain of allowed subspaces from $P$ down to $0$ into which no further one can be inserted?

(c) Now allow instead the subspaces that $X$ carries into themselves, where $X$ multiplies each polynomial by $x$. Show that there is an infinite falling chain and no infinite rising one. For the second part you may use that each allowed subspace consists of all multiples of a single polynomial.
+++ hint
For (a): what do you get from a polynomial of degree $n$ by taking derivatives again and again?
+++ hint
Compare with $T$ and with $\mathbb Z$.
+++
(a) Let $U$ be allowed, and let $f \in U$ have the degree $n$. Then $f, Df, D^2f, \dots, D^nf$ lie in $U$ and have the degrees $n, n-1, \dots, 0$. They are $n + 1$ independent vectors in the space $P_n$ of all polynomials of degree at most $n$, together with $0$, and this space has the dimension $n + 1$. So $P_n \subseteq U$. If the degrees in $U$ are not bounded, $U = P$. Otherwise $U = P_n$ for the largest degree $n$, or $U = 0$. All these subspaces are allowed.

(b) No. The first step would have to go from $P$ to a largest allowed subspace other than $P$. But each $P_n$ lies in $P_{n+1}$. This is the ladder of $T$: from each $P_n$ one arrives at $0$, but from $P$ one cannot begin.

(c) The multiples of $1$, of $x$, of $x^2$, … form a falling chain that does not end, since $x^n$ is no multiple of $x^{n+1}$. Now let $U_1 \subset U_2 \subset \cdots$ rise. Let $U_i$ consist of the multiples of $f_i$. We may assume $U_1 \ne 0$. Then $f_{i+1}$ divides $f_i$, so the degree does not grow. If the degrees of $f_i$ and $f_{i+1}$ are equal, then $f_i = c f_{i+1}$ with a number $c \ne 0$, and $U_i = U_{i+1}$. The degrees can fall only finitely often. So the chain stops. This is the ladder of $\mathbb Z$.
:::

::problem x.grp.series.composition-series.14
