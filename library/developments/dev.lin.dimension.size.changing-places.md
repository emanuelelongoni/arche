---
id: dev.lin.dimension.size.changing-places
title: How is one basis exchanged for another?
status: draft
commission: the reading "how-one-basis-exchanged-for" of the inquiry "dimension" in docs/proposals/levels (issue 1297)
checks: dev.lin.dimension.size.changing-places/checks/
mathematics: dev.lin.dimension.size.changing-places/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take the polynomials of degree at most $2$, with rational coefficients. The three polynomials $1, x, x^2$ reach all of them. The three polynomials

$$1 + x, \quad x + x^2, \quad 1 + x^2$$

are independent: none of them can be reached from the others. For if $a(1 + x) + b(x + x^2) + c(1 + x^2) = 0$, then $a = -c$, $a = -b$ and $b = -c$, so $a = c = -a$, and all three are $0$.

Now find a fourth, so that still none of the four can be reached from the other three. Try it. Perhaps $1 + x + x^2$? No, for the first three add up to twice this one. Perhaps $7 - 3x + 2x^2$?

Suppose that you fail a hundred times. There are infinitely many polynomials that you have not tried.

:::write guess line
Is it you, or is it the space? If you think that it is impossible, what could be the reason? Guess in one line.
:::

## Two vectors change places

Put a new vector into a [basis](/read/dev.lin.bases.basis.one-name). One of the old ones has to leave, or the family is no longer independent. Which one can go?

Take $1, x, x^2$ and the new vector $v = 1 + x$. If $1$ leaves, nothing is lost, because $1 = v - x$ is still reached. In the same way $x$ may leave. But if $x^2$ leaves, then $1, x, v$ remain, and nobody reaches $x^2$ any more. The new vector can take [the place of $1$ or of $x$][^swap], and not the place of $x^2$. It is made without $x^2$, so it cannot replace it.

[^swap]: ![swap]
  The new vector $v$ lies in the plane of $1$ and $x$. With either of the two it still gives the whole plane.

:::atom lin.exchange.one | Exchanging one vector
Let $V$ be a vector space over a field.

- Let $S$ be a set of vectors in $V$. If $v$ can be reached from $S$ and $u$ together, but not from $S$ alone, then $u$ can be reached from $S$ and $v$. So $S$ and $u$ reach the same vectors as $S$ and $v$.
- Let $(b_i)$ be a basis and $v = \sum a_i b_i$. If one puts $v$ in the place of $b_k$, one gets a basis if and only if $a_k \neq 0$.
:::

The reason is short. Let $v = s + au$, where $s$ is reached from $S$. Here $a \neq 0$, since otherwise $S$ alone would do. So [we can divide][^divide] by $a$, and $u = a^{-1}(v - s)$. For a basis take all $b_i$ except $b_k$ for $S$. If $a_k \neq 0$, then the new family still reaches everything. If $a_k = 0$, then $v$ is reached from the other $b_i$, and the new family is not independent.

[^divide]: With whole numbers as the only scalars this breaks down. There $1$ is a basis of the whole numbers, and $2 = 2 \cdot 1$ has a number that is not $0$. But $2$ cannot take the place of $1$. What is left of the theory with such scalars [is asked elsewhere](/inquiry/ring-actions).

:::pause
A basis has to be independent too. Why is the new family independent, if $a_k \neq 0$?
+++
Suppose that $cv + \sum_{i \neq k} c_i b_i = 0$. Write $v$ in the old basis. Then the vector $b_k$ has the coefficient $c a_k$, and nothing else contributes to it. So $c a_k = 0$, and $c = 0$. What remains is a relation of the old vectors, and so all $c_i$ are $0$.
:::

::live lin-dimension/chairs

::drills swap

## There are only so many places

Now let a list $w_1, \dots, w_n$ be given from which one reaches every vector. We call this a *spanning* list. And let $u_1, \dots, u_m$ be independent. Think of the $w$ as people on $n$ chairs. The $u$ come in one after another, and each asks for a chair.

*A newcomer always finds one.* Say that $u_1, \dots, u_k$ already sit, and that those who sit reach every vector. Then $u_{k+1}$ is a combination of $u_1, \dots, u_k$ and of those $w$ that still sit.

Some $w$ must occur in it, with a number that is not $0$. Otherwise $u_{k+1}$ would be reached from the other $u$ alone, and they are independent. Divide by this number: the $w$ is reached from $u_{k+1}$ and the others who sit. So this $w$ stands up, $u_{k+1}$ sits down, and they still reach every vector.

So [nobody of the $u$ ever has to stand up][^places], and nobody stays without a chair. There are at most as many $u$ as chairs.

[^places]: ![places]
  Four chairs, and three newcomers, shaded. An arrow shows whose chair is taken.

:::atom lin.exchange.steinitz | Independent lists are not longer than spanning lists
Let $w_1, \dots, w_n$ span the space $V$, and let $u_1, \dots, u_m$ be independent in $V$. Then

- $m \le n$, and
- there are $n - m$ vectors among the $w_1, \dots, w_n$ that together with $u_1, \dots, u_m$ span $V$.

So any two finite bases of $V$ have the same number of vectors. And a space that is spanned by $n$ vectors has no independent family with more than $n$ members.
:::

:::aloud
$w_1, \dots, w_n$ | w one up to w n
$m \le n$ | m is at most n
:::

For any two finite bases this theorem can be used twice. The first is independent and the second spans, so the first is not longer. Then change the roles.

And the fourth polynomial? Three polynomials span the space, so four are never independent. It is not you. One could have searched for ever, and *one sentence* takes care of all the cases that nobody tried.

::live lin-dimension/chairs show=all

::drills places

## The same with equations

That was a proof with chairs. There is a second one, and it is good to know both.

We want to show that $u_1, \dots, u_m$ are *not* independent if $m > n$. So we look for scalars $t_1, \dots, t_m$, not all $0$, with $\sum t_j u_j = 0$. Write each $u_j$ with the help of $w_1, \dots, w_n$, as $u_j = \sum_i a_{ij} w_i$. In $\sum t_j u_j$ the vector $w_i$ then gets the coefficient $\sum_j a_{ij} t_j$. So it is enough that for each $i$

$$a_{i1}t_1 + a_{i2}t_2 + \dots + a_{im}t_m = 0 .$$

These are $n$ equations with $m$ unknowns, *more unknowns than equations*. Such a system, with $0$ on all right sides, has a solution in which not all unknowns are $0$. For take the last equation. If all its numbers are $0$, throw it away. If not, solve it for one of the unknowns, and put the result into the others. In both cases one equation is gone, and at most one unknown. So there are still more unknowns than equations. In the end no equation is left, but at least one unknown. Choose $1$ for each that is left, and calculate back.

:::pause
Use this for $1 + x$, $x + x^2$, $1 + x^2$ and $7 - 3x + 2x^2$. Which relation do you find, up to a factor?
+++
Compare the coefficients of $1$, of $x$ and of $x^2$:

$$\begin{aligned} t_1 + t_3 + 7t_4 &= 0, \\ t_1 + t_2 - 3t_4 &= 0, \\ t_2 + t_3 + 2t_4 &= 0. \end{aligned}$$

The first gives $t_1 = -t_3 - 7t_4$, and the last gives $t_2 = -t_3 - 2t_4$. Put both into the second: $-2t_3 - 12t_4 = 0$. Choose $t_4 = 1$. Then $t_3 = -6$, $t_1 = -1$ and $t_2 = 4$. So the fourth polynomial is $(1 + x) - 4(x + x^2) + 6(1 + x^2)$.
:::

::drills equations

## Two proofs, side by side

::proofs two-ways

In the first proof a vector $u$ comes in and a $w$ goes. In the second an equation goes, and at most one unknown goes with it. The unknowns belong to the $u$, and the equations to the $w$. *In both proofs each $w$ can take care of one $u$ at most*, and so the $w$ cannot take care of more $u$ than there are $w$.

What does each of them give that the other does not? The equations [find the relation](/atom/lin.exchange.steinitz.comparison), as you have just seen. The chairs can do without numbers. Let the $w$ who still sit join the $u$ one after another, and take the first one with whom $u_{k+1}$ is reached. By the exchange this $w$ can stand up. Here one uses only the simplest rules of reaching, and the exchange: if $v$ needs $u$ beside some others, then $u$ can be had from $v$ and these others. Where this holds, there is a count of the same kind, even if nothing can be added.

## A space has a size

Now a word is possible that was not possible before.

:::atom lin.systems.rank | Dimension
Let $V$ be a vector space over a field $K$, and let $V$ have a finite basis. Every basis of $V$ then has the same number of vectors. This number is the *dimension* of $V$, written $\dim V$. The space $\{0\}$ has the empty basis, so its dimension is $0$. The space $K^n$ of the lists of $n$ scalars has dimension $n$.
:::

:::aloud
$\dim V$ | the dimension of V
$K^n$ | K n, or: K to the n
:::

[A space without a finite basis][^infinite] is said to have infinite dimension. The dimension is found from *any* basis. The polynomials of degree at most $d$ have the basis $1, x, \dots, x^d$, so they have dimension $d + 1$. The sequences of rational numbers with $a_{n+2} = a_{n+1} + a_n$ are decided by $a_0$ and $a_1$, which can be anything. So they have dimension $2$, although each of them is infinitely long.

[^infinite]: There too any two bases have the same size: [they can be matched, vector by vector](/atom/lin.further.basis-size). The proof is another one, because there one would never come to an end with the chairs.

The scalars count too. The complex numbers have dimension $1$ if all complex numbers are scalars. With the real numbers as scalars they have the basis $1, i$, and dimension $2$.

::drills size

## Checking one half

A basis has to be independent, and it has to span. If the number of vectors is equal to the dimension, one of the two is enough.

:::atom lin.exchange.subspace | Counting to the dimension is enough
Let $V$ be a vector space of finite dimension $n$.

- Any $n$ independent vectors in $V$ form a basis. Any $n$ vectors that span $V$ form a basis.
- Every subspace $W$ of $V$ has a finite basis, and $\dim W \le n$. If $\dim W = n$, then $W = V$.
:::

Why? If $n$ independent vectors did not reach everything, one could [add another](/read/dev.lin.bases.existence.always-a-basis), and $n + 1$ would be independent. If $n$ spanning vectors were not independent, one could leave one out, and $n - 1$ would span. The theorem on independent and spanning lists forbids both. For a subspace take an independent list in $W$ that is as long as possible. It exists, since none is longer than $n$, and it is a basis of $W$. If it has $n$ vectors, it is a basis of $V$ too, by the first point, and $W = V$.

So $1 + x$, $x + x^2$, $1 + x^2$ are a basis of the polynomials of degree at most $2$. We knew only that they are independent. That they reach *every* polynomial of degree at most $2$ we got from counting.

:::pause
In the space of all polynomials take $x, x^2, x^3, \dots$. These are independent, and there are infinitely many, as in the basis $1, x, x^2, \dots$. Are they a basis? Where does the reason above break down?
+++
No, they do not reach $1$. The list of $n$ independent vectors could not be made longer, because $n + 1$ is more than $n$. If infinitely many get one more, one can still match the two families, vector by vector. So nothing is contradicted.
:::

::drills half

:::write whole-proof proof | Chairs
Let $w_1, \dots, w_n$ span $V$, and let $u_1, \dots, u_m$ be independent in $V$. Prove that $m \le n$. Say where you divide, and where you use that the $u$ are independent. Then conclude that a space with a basis of $n$ vectors has no basis with another number of vectors, not even an infinite one.
+++ hint
Show for every $k \le m$: from $u_1, \dots, u_k$ and some $n - k$ of the $w$ one reaches all vectors.
+++
We show for $k = 0, 1, \dots, m$ that $k \le n$, and that $u_1, \dots, u_k$ together with some $n - k$ of the $w$ span $V$. For $k = 0$ this is given.

Let it hold for some $k < m$. Then $u_{k+1} = \sum_{i \le k} c_i u_i + \sum_j d_j w_j$, where $j$ runs through the $n - k$ places that are left to the $w$. Not all $d_j$ are $0$, *because the $u$ are independent*. In particular there is still a $w$, so $k + 1 \le n$. Let $d_l \neq 0$. *Divide by $d_l$*: the vector $w_l$ is a combination of $u_1, \dots, u_{k+1}$ and the other $w_j$. So if $u_{k+1}$ takes the place of $w_l$, the new list reaches $w_l$, and with it everything that the old one reached. It consists of $u_1, \dots, u_{k+1}$ and $n - k - 1$ of the $w$.

For $k = m$ this gives $m \le n$.

Now let $V$ have a basis of $n$ vectors, and let $B$ be another basis. Any finitely many vectors of $B$ are independent, so they are at most $n$. So $B$ is finite, with at most $n$ vectors. Now the first basis is independent and $B$ spans, so $n$ is not greater than the number of vectors in $B$. So the two numbers are equal.
:::

:::recall guess
This was your guess about the fourth polynomial:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A vector can take the place of a basis vector exactly if its coordinate there is not $0$.
- Independent lists are not longer than spanning ones. So one spanning list limits all independent ones, also those that nobody has tried.
- The dimension is found from any one basis.
- If the number is right, check only one half: independent, or spanning. This needs finite dimension.
:::

## Problems

:::write clubs proof | Clubs
In a town of $n$ people there are clubs. Every club has an odd number of members. Any two different clubs have an even number of members in common; it may be $0$. No two clubs have the same members. How many clubs can there be? Find the greatest number, and prove that there cannot be more.
+++ hint
The scalars are $0$ and $1$, with $1 + 1 = 0$. Give to every club the list of $n$ scalars that has $1$ for each member.
+++ hint
For two lists $u$ and $v$ let $u \cdot v$ be the sum of the products of their entries. What does it say about two clubs?
+++
The greatest number is $n$. If every person forms a club alone, there are $n$ clubs, and the rules hold.

There cannot be more. Work over the field with the elements $0$ and $1$, where $1 + 1 = 0$, and let $v_C$ be the list with $1$ for each member of the club $C$ and $0$ for all others. It lies in a space of dimension $n$. The number $v_C \cdot v_D = \sum_p v_C(p)\,v_D(p)$, where $p$ runs through the people, counts the common members, where only even or odd matters. So $v_C \cdot v_C = 1$, and $v_C \cdot v_D = 0$ for two different clubs.

*The lists are independent.* Let $\sum_D x_D v_D = 0$. Multiply by $v_C$ in this way. All terms but one are $0$, and what remains is $x_C = 0$. This holds for every club $C$. So the clubs are at most as many as the dimension, which is $n$. This is a way to count that is used very often: make vectors of the things, and show that these are independent.

A small change of the rules changes everything. Let every club have an *even* number of members. Then divide $100$ people into $50$ couples, and let each couple join a club only together. All rules hold, and there can be $2^{50}$ clubs, more than a thousand million million, one of them without members.
:::

:::note
![roads]
Eight towns and seven roads. The dashed road is new.
:::

:::write roads proof | Which road can be closed?
There are $n \ge 1$ towns. A *road* joins two different towns, and between two towns there is at most one road. A *good network* is a set of roads on which one can travel from each town to each other one, but without a round trip: one cannot leave a town, travel along different roads, and come back to it.

Let the scalars be $0$ and $1$, with $1 + 1 = 0$. Give to the road between $a$ and $b$ the list of $n$ scalars with $1$ at $a$ and at $b$ and $0$ at the other towns.

(a) Show that the roads of a good network form a basis of the space $U$ of all lists with an even number of ones.

(b) Conclude that every good network has exactly $n - 1$ roads.

(c) Given is a good network, and a new road is built between two towns $a$ and $b$ that had none. Exactly one of the old roads is to be closed, so that the network is good again. Which can it be?
+++ hint
For (a): what is the sum of the roads on a trip from $a$ to $b$? And if a sum of some roads is $0$, how many of these roads end in each town?
+++ hint
For (c): write the new road in the basis of the old ones.
+++
(a) *They span.* Travel from $a$ to $b$ without coming to any town twice; detours can be left out. Then in the sum of the roads every town between them occurs twice, and $1$ at $a$ and $1$ at $b$ are left. So for any two towns $a \neq b$ the list with ones exactly at $a$ and $b$ is reached. A list with an even number of ones is a sum of such lists: put the ones into pairs. And each road lies in $U$, since it has two ones. ($U$ is a subspace, since the sum of two lists with an even number of ones has an even number again.)

*They are independent.* Suppose that the sum of some of the roads, at least one, is $0$. Then in each town an even number of these roads ends. Start in a town where one ends, and travel along these roads, never using one twice. When one comes into a new town, another of the roads leads out of it, because their number is even. There are finitely many towns, so at some time one comes to a town where one has been before. Between the two visits one has made a round trip. But there is none.

(b) The space $U$ has a basis of $n - 1$ vectors: choose a town $a$, and take the lists with ones at $a$ and one other town. They are independent, since each has a one where all the others have $0$. And they span: in the sum of those that belong to the ones of a list in $U$ outside $a$, the entry at $a$ is the right one too, because the number of ones is even. So $\dim U = n - 1$, and every basis has $n - 1$ vectors.

(c) The new road is the sum of the roads on the way from $a$ to $b$ in the old network that comes to no town twice. So these have the coordinate $1$, and all others $0$. So by the exchange one gets a basis of $U$ if one closes *any road on this way, and no other*. By (a) a good network is a basis, so no other road can be closed. Conversely roads that are a basis of $U$ form a good network. For it is independent, and a round trip would give a relation. And it spans. Let $M$ be the set of the towns that can be reached from a town $c$. For each road the entries at the towns of $M$ have the sum $0$, since both ends lie in $M$ or none does. So this holds for all of $U$. If $c$ is in $M$ and $d$ is not, the list with ones at $c$ and $d$ would not have this property. So every town is reached.
:::
