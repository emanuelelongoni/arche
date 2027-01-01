---
id: dev.nt.squares.next.fifteen-steps
title: How far is it to the next sum of two squares?
status: draft
commission: the reading "how-far-to-next" of the inquiry "sums-squares" in docs/proposals/levels/designs/sums-squares.yaml
mathematics: dev.nt.squares.next.fifteen-steps/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

$1493 = 38^2 + 7^2$ is a sum of two squares. The next one is $1508 = 38^2 + 8^2$. The $14$ numbers in between are not. So here one has to take [a step of the length $15$][^count].

Up to two million the longest step has the length $48$. It leads from $1853866$ to $1853914$.

[^count]: A computer finds both like this. Mark $a^2 + b^2$ for all integers $0 \le b \le a \le 1414$ with $a^2 + b^2 \le 2000000$. This reaches every sum of two squares up to two million, since signs and order do not matter. These are $420962$ different numbers, with $0$. Then go through them in order and look at the differences.

:::write guess line
Do the steps become as long as one likes, if one goes far enough? And if somebody stands at a number near two million, can one promise, without looking, that the next step is not longer than a thousand? Than a hundred?
:::

These are two different questions. The first one asks for *bad luck*, somewhere. The second one asks for a promise that holds everywhere.

## To spoil many neighbours

On this page $n$ is a positive integer, and the squares are squares of integers, where $0$ is allowed. [A positive integer is a sum of two squares exactly if each prime that is $3$ modulo $4$ occurs in it an even number of times](/read/dev.nt.squares.which.three-comes-twice). So to spoil a number it is enough that *one* such prime divides it exactly once.

Let us spoil neighbours, each with a prime of its own. With $3$ and $7$ we look for an $n$ such that $n + 1$ is a multiple of $3$ and $n + 2$ a multiple of $7$.

:::pause
$n = 5$, $n = 26$ and $n = 89$ have this property. Are both neighbours spoiled each time? What must one ask for?
+++
For $n = 5$ the neighbours are $6$ and $7$, and both are spoiled. For $n = 26$ they are $27$ and $28$. In $27$ the prime $3$ occurs three times, and in $28$ the prime $7$ occurs once. So both are spoiled here too.

For $n = 89$ one gets $90$ and $91$. Here $90 = 9^2 + 3^2$ is not spoiled: $3$ occurs twice, and no other prime does harm. But $91 = 7 \cdot 13$ is spoiled by the $7$. For $3$ to spoil $n + 1$, it must occur in it an odd number of times. The simplest way to make sure of this is to ask that $3$ divides $n + 1$, but $9$ does not.
:::

So it is not enough to ask for a *multiple* of $q$. We ask for a remainder modulo $q^2$:

$$n + i \equiv q \pmod{q^2} .$$

Then $n + i$ is a multiple of $q$ and not of $q^2$. The prime $q$ occurs exactly once.

::live nt-squares/gaps

:::pause
Which numbers $n$ satisfy $n + 1 \equiv 3$ modulo $9$ and $n + 2 \equiv 7$ modulo $49$? Find the smallest positive one. How do the others follow?
+++
$n \equiv 2$ modulo $9$ and $n \equiv 5$ modulo $49$. The numbers $5, 54, 103, 152, 201, 250, 299$ leave the remainder $5$ modulo $49$. Modulo $9$ they are $5, 0, 4, 8, 3, 7, 2$. So $n = 299$, with $300 = 2^2 \cdot 3 \cdot 5^2$ and $301 = 7 \cdot 43$. The others follow in steps of $9 \cdot 49 = 441$.
:::

## As many as one likes

[Remainders for several moduli may be prescribed at will, if no two of the moduli have a common factor](/read/dev.ring.crt.family.many-ideals). The squares $q_1^2, q_2^2, \dots, q_k^2$ of different primes have none.

:::atom nt.counting-squares.gaps | Arbitrarily long steps
For each $k \ge 1$ there are infinitely many positive integers $n$ such that none of the numbers $n + 1, \dots, n + k$ is a sum of two squares.
:::

:::pause
Prove this. What does one need to know about the primes that are $3$ modulo $4$?
+++
One needs $k$ different ones, for each $k$. So there have to be infinitely many. Then take $q_1, \dots, q_k$ and ask for $n + i \equiv q_i$ modulo $q_i^2$ for $i = 1, \dots, k$. There is such an $n$, and one may add any multiple of $q_1^2 \cdots q_k^2$. So there are infinitely many positive ones. In $n + i$ the prime $q_i$ occurs exactly once.
:::

[There are infinitely many such primes][^inf]. So *the steps become as long as one likes.* For take the last sum of two squares up to $n$ and the first one from $n + k + 1$ on. (Both exist, since squares are such sums.) They are neighbours, and the step between them has at least the length $k + 1$.

[^inf]: Let $q_1, \dots, q_k$ be some of them. The number $4q_1 \cdots q_k - 1$ is $3$ modulo $4$. It is larger than $1$ and odd. If all its prime factors were $1$ modulo $4$, so would be their product. So one of them is $3$ modulo $4$, and it is none of the $q_i$, for these leave the remainder $-1$.

The numbers that one gets in this way can be huge. Take the first $14$ bad primes in their order, for $14$ neighbours. The product of their squares has $43$ digits, and the smallest positive $n$ is $912249164345787992965722439791782803458701$. But a gap with $14$ numbers begins already at $1494$. This construction shows that there are gaps, and not where the first one is.

::drills spoil

## A promise in three lines

Now the other question. Let $n$ be given. We do not search. We *build* a sum of two squares that is not much larger than $n$.

First take the largest square that fits: $x^2 \le n < (x + 1)^2$. What is left, $r = n - x^2$, is at most $2x$. Then take the first square $y^2$ that is at least $r$.

:::pause
Do this for $n = 1494$, the number after $1493$. Then show in general that $y^2 < r + 2\sqrt r + 1$. How much larger than $n$ can $x^2 + y^2$ be?
+++
$38^2 = 1444$ fits and $39^2 = 1521$ is too large. So $r = 50$, and the first square that is at least $50$ is $64$. One gets $1444 + 64 = 1508$. Here the promise finds exactly the next sum.

In general, if $r > 0$, then $y - 1 < \sqrt r$. For $r = 0$ one has $y = 0$ and nothing is to be shown. So $y^2 < (\sqrt r + 1)^2 = r + 2\sqrt r + 1$. So $x^2 + y^2 < n + 2\sqrt r + 1$. And $r \le 2x \le 2\sqrt n$. So the excess is less than $2\sqrt{2\sqrt n} + 1 = 2\sqrt2\,\sqrt[4]n + 1$.
:::

:::atom nt.counting-squares.next | The next one is near
For each integer $n \ge 1$ there are integers $x, y \ge 0$ with
$$n \le x^2 + y^2 < n + 2\sqrt2\,\sqrt[4]n + 1 .$$
:::

:::recall guess
This was your guess:
:::

For the number $1853867$ this promises a sum of two squares that is less than $106$ larger. Together with the first step the length is at most $106$. In fact it was $48$. *So a thousand can be promised. A hundred cannot, at least not by this theorem*, which gives about $107$ near two million. The fourth root grows very slowly: for a number with a hundred digits one never has to go further than about $3 \cdot 10^{25}$. This is a large number, but it has $26$ digits and not a hundred.

[^ring]: ![ring]
  Strictly between the circles with the radii $\sqrt{1493}$ and $\sqrt{1508}$ there is not one crossing of the squared paper. The picture shows a part of the ring. The dark crossing $(32, 22)$ lies on the outer circle.

A sum of two squares is the square of the distance of a crossing from the centre of squared paper. So a long step is [an empty ring][^ring]. The ring can be empty although it is long, because it is so thin.

::drills promise

## What nobody knows

The bound with the fourth root goes back to R. P. Bambah and Sarvadaman Chowla, $1947$. The proof is so simple that one expects a better one soon. But nobody has shown that a smaller power of $n$ than $\sqrt[4]n$ is enough. On the other side [Ian Richards showed in $1982$](https://doi.org/10.1016/0001-8708%2882%2990051-2) that there is a fixed number $c > 0$ such that infinitely many steps, from $n$ to the next sum, are longer than $c \log n$. Between the two there is a wide space. Up to two million the longest step is $48$. This is nearer to $\log 2000000 \approx 14.5$ than to the bound of the theorem, about $107$. But a few examples do not show how the longest steps grow.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To spoil a number, it is enough that a prime $q \equiv 3$ modulo $4$ divides it exactly once. Ask for the remainder $q$ modulo $q^2$.
- By the Chinese remainder theorem one can spoil as many neighbours as one likes, each with a prime of its own.
- From $n$ one never has to go further than about $2\sqrt2\,\sqrt[4]n$: take the largest square that fits and then the first one that is large enough for the rest.
- An example somewhere and a promise everywhere are two different things.
:::

*What comes next?* [How many ways does a number have, if it has one?](/read/dev.nt.squares.ways.twenty-four-points)

## Problems

:::write both-sides proof | Lonely numbers
Show that for each $k \ge 1$ there is a sum of two squares $s$ such that none of the $k$ numbers after $s$ and none of the $k$ numbers before $s$ is a sum of two squares.
+++ hint
Use $2k$ different primes that are $3$ modulo $4$, one for each neighbour. Why can $s$ not be a square? Which other numbers are surely sums of two squares?
+++ another hint
Let $s$ be a prime that is $1$ modulo $4$. By a theorem of Dirichlet there are infinitely many primes that leave a given remainder modulo a number $M$, if this remainder and $M$ have no common factor. Which $M$ do you need?
+++
Choose $2k$ different primes $q_i$, one for each $i$ with $1 \le |i| \le k$, all of them $3$ modulo $4$ and larger than $k$. By the Chinese remainder theorem there is a number $s_0$ with $s_0 + i \equiv q_i$ modulo $q_i^2$ for all these $i$, and $s_0 \equiv 1$ modulo $4$. Let $M$ be $4$ times the product of the $q_i^2$.

The number $s_0$ has no common factor with $M$: it is odd, and modulo $q_i$ it is $-i$, which is not $0$, since $1 \le |i| \le k < q_i$. So by [Dirichlet's theorem](/atom/nt.analytic.dirichlet) there is a prime $s$ with $s \equiv s_0$ modulo $M$ and $s > k$. It is $1$ modulo $4$, so it is a sum of two squares. And each $s + i$ with $1 \le |i| \le k$ is positive and contains $q_i$ exactly once. So it is not one. (The hint asked why $s$ cannot be a square. If $s = t^2$, then $s + 1 = t^2 + 1^2$ is a sum of two squares.)
:::

::problem x.nt.counting-squares.three-neighbours
