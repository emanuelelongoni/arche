---
id: dev.ring.splitting.finite.local-pieces
title: What does a finite commutative ring fall into?
status: draft
commission: finite-rings in docs/proposals/levels/designs/split-ring.yaml
raised: 2026-12-27
mathematics-changed: no
purpose: >-
  For a reader who knows how a central idempotent splits a ring: how to find the last pieces of a finite commutative
  ring, why every element of such a piece is a unit or nilpotent, why every way of splitting comes to the same end, and
  what can happen in an infinite ring.
assumes:
  - {atom: ring.split.product, capability: apply}
  - {atom: ring.split.outward, capability: apply}
  - {atom: ring.quotient.ring, capability: apply}
  - {atom: ring.residues.classes, capability: apply}
  - {atom: ring.maximal.definition, capability: state}
---

Square the numbers modulo $12$, and look for those that do not change.

$$\begin{array}{c|cccccccccccc} x & 0 & 1 & 2 & 3 & 4 & 5 & 6 & 7 & 8 & 9 & 10 & 11 \\ \hline x^2 & 0 & 1 & 4 & 9 & 4 & 1 & 0 & 1 & 4 & 9 & 4 & 1 \end{array}$$

There are four of them: $0$, $1$, $4$ and $9$. An element $e$ with $e^2 = e$ is called *idempotent*. Besides $0$ and $1$ there are two here, and they belong together, since $4 + 9 = 1$ and $4 \cdot 9 = 0$. So the ring $R = \mathbb{Z}/12$ is the direct sum of two ideals,

$$R \cdot 4 = \lbrace 0, 4, 8 \rbrace, \qquad R \cdot 9 = \lbrace 0, 9, 6, 3 \rbrace ,$$

and each is a ring, with [$4$ and with $9$ in the place of $1$][^twelve].

[^twelve]: ![twelve]
  Every number modulo $12$ is the sum of its part in the column on the left and its part in the row below.

:::pause
Does one of the two pieces fall apart again?
+++
No. If a ring is a direct sum of two ideals other than $\lbrace 0 \rbrace$, the parts of its $1$ are idempotents besides $0$ and $1$. And an idempotent of a piece is also one of $\mathbb{Z}/12$. In $\lbrace 0, 4, 8 \rbrace$ there are only $0$ and $4$, the zero and the identity of the piece. In $\lbrace 0, 9, 6, 3 \rbrace$ there are only $0$ and $9$.
:::

So the ring has two pieces that cannot be split. Is this always the way it ends? What do the last pieces look like? And if someone else splits the same ring, must they find the same ones?

Until the problems all rings are commutative and have a $1$.

:::write guess short | Before we begin
Modulo $30$ there are eight idempotents. How many pieces do you expect, and why?
:::

## Split as long as you can

If a finite ring has an idempotent $e$ besides $0$ and $1$, it is the direct sum of $Re$ and $R(1 - e)$. Both are rings with more than one element, and the numbers of their elements multiply to $|R|$. So both are smaller than $R$. If one of them has an idempotent besides its own zero and identity, split it again. The pieces become smaller each time, and so this must stop.

:::pause
When we split the piece $Re$, we find ideals of the ring $Re$. Why are they ideals of $R$?
+++
Let $L$ be an ideal of $Re$, let $x \in L$ and $r \in R$. Since $x$ lies in $Re$, we have $x = ex$. So $rx = (re)x$, and $re$ is in $Re$. So $rx$ is in $L$.
:::

At the end the ring is a direct sum of ideals, and each of them is a ring without idempotents besides $0$ and its identity. We have used only that $R$ is finite. Now we have to find out what such a last piece is.

## An idempotent among the powers

Let $R$ be finite, and let $0$ and $1$ be its only idempotents. How can this say anything about an element $a$ that is not idempotent?

Look at the powers $a, a^2, a^3, \dots$. There is no room for infinitely many different ones. Modulo $24$ the powers of $2$ are

$$2,\ 4,\ 8,\ 16,\ 8,\ 16,\ \dots$$

[They run into a circle][^loop], and in this circle there is an idempotent, for $16^2 = 256 = 16$.

[^loop]: ![loop]
  The powers of $2$ modulo $24$. The dark dot is the idempotent.

:::pause
Is there always one? Suppose that $a^m = a^{m+p}$ with $p \ge 1$. Then $a^n = a^{n+p}$ for every $n \ge m$. Find an $n \ge 1$ with $a^{2n} = a^n$.
+++
From $n$ on one may add $p$ to the exponent as often as one likes, if $n \ge m$. To get from $n$ to $2n$ we have to add $n$. So take a multiple $n$ of $p$ that is at least $m$. For such an $n$ we have $a^{2n} = a^n$.
:::

So in a finite ring every element has an idempotent among its powers $a^n$ with $n \ge 1$. If the only idempotents are $0$ and $1$, then some power of $a$ is $0$ or $1$. In the first case $a$ is called *nilpotent*. In the second case $a \cdot a^{n-1} = 1$, so $a$ is a *unit*, an element with an inverse. There is nothing between the two.

::drills powers-that-stop

::live ring-splitting/circle

## What the pieces are called

In $\mathbb{Z}/8$ the units are $1, 3, 5, 7$, and the even numbers are nilpotent. The even numbers form an ideal. It contains every other ideal except the whole ring, because an ideal with a unit in it contains $1$.

A commutative ring is called *local* if it has exactly one maximal ideal, that is, exactly one ideal that is not the whole ring and lies in no larger one except the whole ring. [Equivalently][^criteria], the ring is not zero, and the sum of two elements that are not units is never a unit.

[^criteria]: [For the reader who wants the reason](/atom/ring.local.criteria): it is known that [every element that is not a unit lies in some maximal ideal](/atom/ring.maximal.nonunits). If there is only one, it contains all of them, and their sums, but no unit. Conversely, a multiple of an element that is not a unit is not a unit either. So if sums stay among these elements too, then they form an ideal, and it contains every ideal except the whole ring.

:::atom ring.split.finite-local | When a finite ring does not split
Let $R$ be a finite commutative ring with $1 \ne 0$. The following say the same.

(a) $R$ is local.

(b) The only idempotents of $R$ are $0$ and $1$.

(c) Every element of $R$ is a unit or nilpotent.
:::

That (c) follows from (b) we have just seen.

From (c) to (a): let $x$ and $y$ be such that $x + y$ is a unit $u$, and suppose that $x$ is not a unit. Then $x$ is nilpotent, and so is $z = u^{-1}x$. And $u^{-1}y = 1 - z$. But [$1 - z$ is a unit][^geometric], and so $y$ is one. So two elements that are not units never add up to a unit.

[^geometric]: If $z^n = 0$, then $(1 - z)(1 + z + \dots + z^{n-1}) = 1 - z^n = 1$.

From (a) to (b): let $e^2 = e$. Then $e$ and $1 - e$ add up to $1$. In a local ring one of them has to be a unit. Since $e(1 - e) = 0$, the other one is $0$.

:::pause
Finiteness was used in only one of the three steps. In which?
+++
In the step from (b) to (c). We used that the powers of an element repeat. In the integers the powers $3, 9, 27, \dots$ never do.
:::

::drills local-or-not

## One end, whichever way

:::atom ring.split.finite-product | A finite commutative ring is a product of local rings
Let $R$ be a finite commutative ring. Then $R$ is a direct sum of finitely many ideals, each of which is a local ring. So it is isomorphic to a product of finitely many finite local rings. If $R$ is the zero ring, there are no pieces, and only then.
:::

The zero ring is the sum of no pieces. If $R$ is not the zero ring, we split until no piece has an idempotent besides its zero and its identity. No piece is the zero ring, so by the step from (b) to (a) each piece is then local.

How many pieces are there? In a product of local rings a list is idempotent exactly when each of its entries is, and in a local ring only $0$ and $1$ are. So the idempotents are the lists of zeros and ones.

:::atom ring.split.local-idempotents | Count the idempotents
A product of $n$ local rings has exactly $2^n$ idempotents.
:::

So four idempotents mean two pieces, and the eight idempotents modulo $30$ [tell three][^cube]. For $15$, $10$ and $6$ we have $15 + 10 + 6 = 1$, and the product of any two of them is $0$. The pieces have $2$, $3$ and $5$ elements. For $n \ge 1$ the ring $\mathbb{Z}/n$ has [one piece for each prime that divides $n$][^primes].

[^primes]: Write $n$ as a product of powers of different primes $p$. By the theorem on remainders $\mathbb{Z}/n$ is the product of the rings $\mathbb{Z}/p^k$. Each of these is local: a number that $p$ does not divide is a unit there, and a multiple of $p$ is nilpotent.

[^cube]: ![cube]
  The idempotents modulo $30$. Each step upwards adds $6$, $10$ or $15$. These three are the light dots. Every idempotent is the sum of some of them, and $0$ is the sum of none.

::drills count-idempotents

One may split $\mathbb{Z}/30$ first with $21$, or first with $15$. Does one come to the same pieces in the end?

::live ring-splitting/any-way

:::atom ring.split.finite-unique | The same pieces, whatever the way
Let $R$ be a commutative ring, and let $R = I_1 \oplus \dots \oplus I_m$ and $R = J_1 \oplus \dots \oplus J_n$ with ideals that are local rings. Then $m = n$, and the ideals $J_1, \dots, J_n$ are the ideals $I_1, \dots, I_m$, perhaps in another order.
:::

Take $1$ apart in both ways: $1 = e_1 + \dots + e_m$ and $1 = f_1 + \dots + f_n$. Products across different $I_i$ lie in both, so they are $0$. In particular $e_i e_k = 0$ for $i \ne k$, and $x = x \cdot 1 = x e_i$ for $x$ in $I_i$. So $e_i$ is the identity of $I_i$, and it is not $0$. The same holds for the $f_j$. Now multiply $e_i$ by the second equation:

$$e_i = e_i f_1 + \dots + e_i f_n .$$

:::pause
Each $e_i f_j$ is an idempotent of the ring $I_i$. What can it be, and how many of the terms are not $0$?
+++
$I_i$ is local, so each term is $0$ or $e_i$. They are not all $0$, because $e_i \ne 0$. And if $e_i f_j = e_i$ and $e_i f_k = e_i$ with $j \ne k$, then $e_i = e_i f_j f_k = 0$, which is false. So exactly one term is not $0$.
:::

So for each $i$ there is exactly one $j$ with $e_i f_j = e_i$. By the same argument with the two lists exchanged, for each $j$ there is exactly one $i$ with $e_i f_j \ne 0$, and then $e_i f_j = f_j$. So the $e_i$ and the $f_j$ are matched in pairs, and in each pair $e_i = f_j$. Then $I_i = Re_i = Rf_j = J_j$.

This says more than that the pieces are isomorphic. They are the same subsets of $R$. A group with four elements in which $x + x = 0$ for all $x$ is a direct sum of two subgroups with two elements each in three ways, if the order does not matter. The ring $\mathbb{Z}/2 \times \mathbb{Z}/2$ has the same addition, but it is a direct sum of two ideals with two elements each in only one way.

The proof nowhere used that $R$ is finite. If some ring is a finite direct sum of local pieces at all, then in only one way.

::drills the-same-pieces

## From the maximal ideals

There is another way to the pieces. Two different maximal ideals $M$ and $N$ of a commutative ring are coprime, because $M + N$ is larger than $M$. Then [their powers are coprime too][^expand]. So one can use the theorem on remainders. Modulo $360 = 8 \cdot 9 \cdot 5$ the maximal ideals consist of the multiples of $2$, of $3$ and of $5$, and

$$\mathbb{Z}/360 \cong \mathbb{Z}/8 \times \mathbb{Z}/9 \times \mathbb{Z}/5 .$$

:::atom ring.artinian.decomposition | One piece for each maximal ideal
Let $R$ be a finite commutative ring, and let $M_1, \dots, M_n$ be its maximal ideals. For every large enough $s$ the map

$$\begin{aligned} R &\to R/M_1^s \times \dots \times R/M_n^s , \\ r &\mapsto (r + M_1^s, \dots, r + M_n^s) \end{aligned}$$

is an isomorphism of rings, and each $R/M_i^s$ is local.
:::

:::aloud
$M_1^s$ | M one to the s
$R/M_1^s$ | R modulo M one to the s
$\cong$ | is isomorphic to
:::

We only quote this. It says that the number of pieces is the number of maximal ideals.

[^expand]: Let $1 = x + y$ with $x \in M$ and $y \in N$. Multiply out $(x + y)^{2s}$. Each term contains $x^s$ or $y^s$, so $1$ lies in $M^s + N^s$.

Compare the two ways. With idempotents one stays inside the ring, solves $x^2 = x$, and needs to know nothing about ideals. With maximal ideals one needs to know them all, but then one can write down the pieces at once. If one has the prime factors of $n$, the second way is quicker. If one has only a multiplication table, the first is.

## When there is no end

Now let $R$ be infinite. Two things can go wrong.

:::atom ring.split.false-no-idempotents-local.witness | One piece, and not local
The only idempotents of $\mathbb{Z}$ are $0$ and $1$. But $\mathbb{Z}$ is not local, for $3$ and $-2$ are not units, and their sum is $1$.
:::

So the integers do not split, and they are still not as simple as a last piece of a finite ring.

:::atom ring.split.eg-sequences-never-finish | A ring that one can split for ever
Let $S$ be the ring of all sequences $(s_0, s_1, s_2, \dots)$ with entries in $\mathbb{Z}/2$, added and multiplied entry by entry. For every $k$ one can split off [the first $k$ entries][^bars], each as a ring with two elements, and what is left is isomorphic to $S$ again. $S$ is not a product of finitely many local rings.
:::

[^bars]: ![bars]
  Filled dots are places that have been split off, one after the other. What is left, the band, has as many places as before.

:::pause
Why is $S$ not a product of finitely many local rings? Count something.
+++
A product of $n$ local rings has $2^n$ idempotents, a finite number. But in $S$ every element is idempotent, since $0^2 = 0$ and $1^2 = 1$, and $S$ is infinite.
:::

What is it that finite rings have, and these two have not? In a finite ring a sequence of ideals, each of which contains the next, cannot become smaller for ever. In $\mathbb{Z}$ the ideals $(3), (9), (27), \dots$ do. In $S$ the ideals of the sequences that are $0$ in the first $k$ places do, for $k = 1, 2, 3, \dots$

Where this cannot happen, one still finds an idempotent for each element $a$. The ideals $Ra, Ra^2, Ra^3, \dots$ stop becoming smaller, so $Ra^n = Ra^{2n}$ for some $n$. Then $a^n = ra^{2n}$ for some $r$, and $e = ra^n$ satisfies

$$e^2 = r \cdot ra^{2n} = r a^n = e .$$

And $ea^n = ra^{2n} = a^n$. So if $e = 0$, then $a$ is nilpotent, and if $e = 1$, then $a$ is a unit.

A commutative ring is called *Artinian* if no infinite sequence of ideals becomes strictly smaller at each step. The statement with one piece for each maximal ideal holds for all such rings.

:::recall guess
You guessed how many pieces belong to eight idempotents. Compare your reason with the lists of zeros and ones.
:::

::drills without-an-end

## What to take with you

- To split a commutative ring, solve $x^2 = x$. If the ring is a product of $n$ local rings, there are $2^n$ solutions.
- In a finite ring each element has an idempotent among its powers. So an element of a piece that does not split is nilpotent, or it has an inverse in that piece.
- The local pieces are determined as subsets, not only up to isomorphism. To prove it, multiply one way of writing $1$ by the other.
- Finiteness is what makes the splitting stop, and what makes powers repeat.

:::write whole-proof proof | Units and nilpotents, with nothing in front of you
Let $R$ be a finite commutative ring in which $0$ and $1$ are different and are the only idempotents. Prove that every element is a unit or nilpotent, and that the sum of two elements that are not units is not a unit.
+++ hint
Look at the powers of an element. When $a^m = a^{m+p}$, can you find an $n$ with $a^{2n} = a^n$?
+++
Let $a \in R$. Since $R$ is finite, $a^m = a^{m+p}$ for some $m, p \ge 1$. Multiplying by powers of $a$ gives $a^n = a^{n+p}$ for all $n \ge m$, and so $a^n = a^{n + tp}$ for all $t \ge 0$. Let $n$ be a multiple of $p$ with $n \ge m$. Then $a^{2n} = a^n$, so $a^n$ is idempotent, and it is $0$ or $1$. If $a^n = 0$, then $a$ is nilpotent. If $a^n = 1$, then $a^{n-1}$ is an inverse of $a$.

Let $x + y = u$ be a unit, and suppose that $x$ is not a unit. Then $x$ is nilpotent, and so is $z = u^{-1}x$, say $z^k = 0$. We have $u^{-1}y = 1 - z$, and $(1 - z)(1 + z + \dots + z^{k-1}) = 1$. So $u^{-1}y$ is a unit, and $y$ is a unit. So if $x + y$ is a unit, then $x$ or $y$ is one.
:::

## Problems

In the first problem the multiplication is not assumed to be commutative, but the rings are small enough to be found one by one. The second is about an infinite ring that is local all the same.

::problem x.ring.split.order-four

::problem x.ring.local.odd-denominators
