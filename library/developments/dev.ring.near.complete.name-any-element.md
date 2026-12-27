---
id: dev.ring.near.complete.name-any-element
title: How many generators does an ideal need if one is enough near every point?
status: draft
commission: the reading "how-many-more-generators" of the inquiry "local" in docs/proposals/levels/designs/local.yaml (issue 1632)
mathematics: dev.ring.near.complete.name-any-element/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Among the numbers $x + y\sqrt{-5}$ with whole $x$ and $y$ let $I$ be [the ideal that $2$ and $1 + \sqrt{-5}$ generate][^ideal]. It needs two generators. We play a game with it. You name any number of $I$ except $0$. Then I name one more, and I win if your number and mine together generate $I$.

[^ideal]: Its elements are the sums of a multiple of $2$ and a multiple of $1 + \sqrt{-5}$. Near every point one generator is enough, and altogether one is not. [If one generator is enough near every point, is one enough?](/read/dev.ring.near.twist.one-for-all)

You say $1000$. I say $1 + \sqrt{-5}$. Now $(1 + \sqrt{-5})(1 - \sqrt{-5}) = 6$ is a combination of the two, and so is $1000 - 166 \cdot 6 = 4$, and so is $6 - 4 = 2$. I have won.

You say $6$. Now $1 + \sqrt{-5}$ would be a mistake. It divides $6$, so the two together generate only its multiples.

::live ring-near/own-game

:::write guess line
Do I always have an answer, whatever you say? If you think so, on what could it depend? Guess.
:::

## Divide by the first number

You have named $a$. What is still missing? Everything that is a multiple of $a$ is there already. So let us make these multiples zero. We look at the module $I/aR$, where $R$ is our ring. *I win if one element generates $I/aR$.*

This has made the situation smaller. On $I/aR$ the multiples of $a$ act as $0$, so we may calculate modulo $a$. How large is the ring modulo $a$?

:::pause
Show that there are only finitely many classes modulo $a$, if $a \ne 0$. Use the [norm][^norm] $n = a\bar a$.
+++
The number $n$ is a positive integer, and it is a multiple of $a$. Modulo $n$ there are at most $n^2$ classes, since only the remainders of $x$ and $y$ modulo $n$ count. Numbers that are equal modulo $n$ are equal modulo $a$. So modulo $a$ there are not more.
:::

[^norm]: For $a = x + y\sqrt{-5}$ one puts $\bar a = x - y\sqrt{-5}$, and $n = x^2 + 5y^2$. [What do ordinary integers know about a larger number?](/read/dev.nt.whole.norm.what-ordinary-integers-know)

A finite ring has only finitely many ideals, so it has only finitely many maximal ideals. They belong to the maximal ideals of $R$ that contain $a$. For $6$ [there are three][^pins]:

$$\begin{gathered} (2,\, 1 + \sqrt{-5}) , \\ (3,\, 1 + \sqrt{-5}) , \quad (3,\, 1 - \sqrt{-5}) . \end{gathered}$$

[^pins]: ![pins]
  The three points at which $6$ is zero. On each stands the line $I/PI$, with $0$ marked. An element of $I$ has a value on each line. The values of $1 + \sqrt{-5}$ are drawn. At the second point the value is $0$.

So the question is about rings with finitely many maximal ideals.

## Finitely many points

Let us begin with something simpler. How many elements does one need to generate the group $\mathbb Z/2 \times \mathbb Z/3$? It looks as if there should be two, one for each factor. But $(1, 1)$ is enough. Its multiples are all six pairs, because [one can prescribe the remainders modulo $2$ and modulo $3$ independently][^crt].

[^crt]: $3 \cdot (1, 1) = (1, 0)$ and $4 \cdot (1, 1) = (0, 1)$. [Which pairs of remainders occur?](/read/dev.ring.crt.pair.which-remainders-occur)

The group $\mathbb Z/2 \times \mathbb Z/2$ needs two. Here both factors belong to the same prime number.

Now let $S$ be a commutative ring with finitely many maximal ideals $P_1, \dots, P_k$, and let $M$ be a finitely generated $S$-module. At $P_i$ we see the space $M/P_iM$. It is a vector space over the field $S/P_i$. If $n$ elements generate $M$, then their classes span each of these spaces. So $n$ is at least as large as each of the dimensions. Is the largest dimension enough?

For each $i$ choose elements $x_{i1}, \dots, x_{in}$ of $M$ whose classes span $M/P_iM$. (If one needs fewer, take some twice, or $0$.) The first of the new generators should look like $x_{11}$ at the first point, like $x_{21}$ at the second, and so on.

:::pause
Because the ideals $P_i$ are different and maximal, [there are elements][^family] $e_1, \dots, e_k$ of $S$ such that $e_i$ is $1$ modulo $P_i$ and $0$ modulo all others. Use them to find the new generator.
+++
Take $y_1 = e_1x_{11} + e_2x_{21} + \dots + e_kx_{k1}$. Modulo $P_iM$ all terms disappear except the one with $e_i$, and this is $x_{i1}$. In the same way one makes $y_2, \dots, y_n$.
:::

[^family]: Two different maximal ideals together generate the whole ring. So all values at the points $P_i$ can be prescribed at once. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

So $y_1, \dots, y_n$ span $M/P_iM$ at every one of the points. Do they generate $M$? Let $L$ be the quotient of $M$ by what they generate. Then $L = P_iL$ for each $i$, and therefore

$$L = P_1L = P_1P_2L = \dots = P_1P_2 \cdots P_kL .$$

The product $P_1 \cdots P_k$ lies in every maximal ideal of $S$, because there are no others. For such an ideal and a finitely generated module [this is possible only for $L = 0$][^nakayama].

[^nakayama]: This is Nakayama's lemma. [When do generators at one point generate?](/read/dev.ring.near.fewest.hundred-columns)

:::atom ring.near.finitely-many-points | Finitely many points need no additional generator
Let $S$ be a commutative ring with exactly the maximal ideals $P_1, \dots, P_k$, where $k \ge 1$. Let $M$ be a finitely generated $S$-module, and suppose that $M/P_iM$ has at most the dimension $n$ for each $i$. Then $n$ elements generate $M$.
:::

*What is enough at each of finitely many points is enough altogether.* With infinitely many points this fails, as the ideal $I$ itself shows.

::drills finite

## The answer to the game

Now we return to an ideal $I$ and an element $a$ of it, in any commutative ring. Let $I$ be finitely generated, let one generator be enough near every maximal ideal, and let $a$ lie in only finitely many maximal ideals. If there is none, then $a$ is a unit, and it generates $I$ alone. Otherwise the ring modulo $a$ has finitely many maximal ideals, and at least one. At each such ideal $P$ the space $I/PI$ has at most the dimension $1$, since [it can be calculated near $P$][^local], where $I$ has one generator. So the quotients of $I/aR$ are at most one-dimensional too. So by the theorem one element $b$ generates $I/aR$. That is, $a$ and $b$ generate $I$.

[^local]: What lies outside $P$ is invertible modulo $P$ already. So it does not matter whether one first allows it as a denominator. [What may be checked near each point?](/read/dev.ring.near.checking.bring-a-solution)

:::atom ring.near.one-and-a-half | One and a half generators
Let $R$ be a commutative ring and $I$ a finitely generated ideal, such that near every maximal ideal $I$ is generated by one element. Let $a$ be an element of $I$ that lies in only finitely many maximal ideals. Then there is a $b$ in $I$ such that $a$ and $b$ generate $I$.
:::

:::recall guess
So I always have an answer. In our ring every number except $0$ lies in only finitely many maximal ideals. You may choose the first generator as you like, and only the second one must be chosen with care. That is why one speaks of one and a half generators.
:::

In particular such an ideal needs at most two generators, provided that it has an element of this kind. It does not matter how many it was given with.

How does one find $b$? The proof says it: at each of the points $P$ that contain $a$ the classes of $a$ and $b$ together must span $I/PI$. If the class of $a$ is $0$ there, the class of $b$ has to do it alone, and where this space is a line, that means only that it is not $0$. Let us do it in our ring. For $a = 10$ there are two points, $P = (2, 1 + \sqrt{-5})$, which is $I$ itself, and $P' = (\sqrt{-5})$, which contains $5$. At both the class of $10$ is $0$. For $10 = 5 \cdot 2$ lies in $P'I$, and $10 = 2 \cdot 2 + (1 + \sqrt{-5})(1 - \sqrt{-5})$ lies in $I \cdot I$.

At $P'$ the ideal $I$ is everything, since it contains $2$ and $2 \notin P'$. So $b$ is good there if $b \notin P'$, that is, if in $b = x + y\sqrt{-5}$ the number $x$ is not divisible by $5$. At $P$ the element must not lie in $I \cdot I$.

:::pause
The products of the generators $2$ and $1 + \sqrt{-5}$ are $4$, $2 + 2\sqrt{-5}$ and $-4 + 2\sqrt{-5}$. Show that they generate the ideal of the multiples of $2$. Which numbers $x + y\sqrt{-5}$ of $I$ are therefore good at $P$?
+++
All three are multiples of $2$. The difference of the last two is $6$, and $6 - 4 = 2$. So $I \cdot I = (2)$. In $I$ the numbers $x$ and $y$ are both even or both odd. The good ones are those with $x$ and $y$ odd.
:::

So for $10$ I may say any $x + y\sqrt{-5}$ with odd $x$ and $y$ in which $5$ does not divide $x$. The number $1 + \sqrt{-5}$ is one of them. For $6$ there are three conditions, and it violates one.

::drills game

::live ring-near/own-game show=answer

:::write whole-proof proof | Finitely many points, from memory
Let $S$ be a commutative ring with exactly the maximal ideals $P_1, \dots, P_k$, and $k \ge 1$. Let $M$ be a finitely generated $S$-module such that each $M/P_iM$ is spanned by one element. Prove that $M$ is generated by one element.

You may use two things. There are $e_1, \dots, e_k$ in $S$ with $e_i - 1 \in P_i$ and $e_i \in P_j$ for $j \ne i$. And if $J$ is an ideal that lies in every maximal ideal and $L$ is a finitely generated module with $L = JL$, then $L = 0$.
+++ hint
Combine generators at the points to one element.
+++ hint
Consider the quotient of $M$ by the multiples of this element.
+++
For each $i$ let the class of $x_i \in M$ span $M/P_iM$. Put $y = e_1x_1 + \dots + e_kx_k$. Then $y - x_i = (e_i - 1)x_i + \sum_{j \ne i} e_jx_j$ lies in $P_iM$. So the class of $y$ spans $M/P_iM$ for every $i$.

Let $L = M/Sy$. As $M = Sy + P_iM$, we have $L = P_iL$ for every $i$. Applying this for $i = 1, \dots, k$ one after the other we get $L = P_1P_2 \cdots P_kL$. The ideal $J = P_1P_2 \cdots P_k$ lies in each $P_i$, so in every maximal ideal. And $L$ is finitely generated, because $M$ is. So $L = 0$, and $M = Sy$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- After one generator is chosen, make its multiples zero. What remains can be much smaller.
- At finitely many maximal ideals one can prescribe values independently. So a finitely generated module over a ring with finitely many maximal ideals needs only as many generators as it needs at the worst of them.
- A finitely generated ideal that has one generator near every maximal ideal needs at most two, if it has an element that lies in only finitely many maximal ideals. Each such element can be the first one.
- To find the second one, write down one condition for each maximal ideal $P$ that contains the first: together the two must span $I/PI$.
:::

## Problems

::problem x.ring.near.complete-the-pair
