---
id: dev.comb.genfun.labelled.names-change
title: What changes when the objects have names?
status: draft
commission: the reading "what-names-change" of the inquiry "series-memory" in docs/proposals/levels
checks: dev.comb.genfun.labelled.names-change/checks/
mathematics: dev.comb.genfun.labelled.names-change/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Write down $1$. Begin each new row with the last number of the row before. Then let each further number be the sum of its left neighbour and of the number above this neighbour, until there is no number above it. [In a minute one has five rows][^triangle]. The numbers in front, continued, are

$$1, 1, 2, 5, 15, 52, \dots$$

[^triangle]: ![triangle]
  The shaded numbers: $7 = 5 + 2$. In the same way $10 = 7 + 3$ and $15 = 10 + 5$. The next row begins with $15$, and the one after it with $52$.

Now to a restaurant. Four guests, Anna, Boris, Clara and David, sit down at tables. It does not matter which table is which or who has which chair, only *who sits with whom*. In how many ways can they do this? In $15$. For three guests there are $5$ ways, for two there are $2$. The triangle of additions knows the restaurant. How?

:::write guess line
Write down the $5$ ways for three guests, in any short form. Do you see how the $15$ ways for four come from the earlier numbers? Guess in one line.
:::

## Three people and two rooms

Begin with an easier question. Three people go into two rooms, a green one and a white one, and a room may stay empty. In how many ways?

If only the numbers of people matter, there are four: $0 + 3$, $1 + 2$, $2 + 1$, $3 + 0$. This is the coefficient of $X^3$ in $(1 + X + X^2 + \cdots)^2$, where the [sizes are paired](/read/dev.comb.genfun.operations.series-multiply). But the people have names. For $1 + 2$ one also has to say *who* is alone in the green room, and there are three possibilities. So the number of ways is $1 + 3 + 3 + 1 = 8$. Of course: [each person chooses a room, and $2^3 = 8$][^rooms].

[^rooms]: ![rooms]
  The eight ways, sorted by the number of people in the green room.

So for named objects a pair of sizes is not enough. If $k$ of $n$ people go into the first room, there are $\binom nk$ ways to say who. Suppose that $k$ people in the first room can arrange something there in $f_k$ ways, and $n - k$ people in the second room in $g_{n-k}$ ways. Then altogether there are

$$h_n = \sum_{k=0}^n \binom nk f_k\,g_{n-k}$$

ways. Is there a multiplication that does this? The binomial coefficient is a quotient, $\binom nk = \frac{n!}{k!\,(n-k)!}$. Divide by $n!$:

$$\frac{h_n}{n!} = \sum_{k=0}^n \frac{f_k}{k!} \cdot \frac{g_{n-k}}{(n-k)!} .$$

This is the ordinary product of two series, if one takes not $f_n$ but $\frac{f_n}{n!}$ as the coefficient of $X^n$.

:::atom comb.genfun.exponential | The exponential series
For each $n \ge 0$ let $f_n$ be the finite number of *structures* of some kind that a set with $n$ named elements can carry. This number must not depend on what the names are. The *exponential series* of these structures is

$$F = \sum_{n \ge 0} f_n\frac{X^n}{n!} = f_0 + f_1X + f_2\frac{X^2}2 + f_3\frac{X^3}6 + \cdots$$
:::

Suppose that every set carries exactly one structure. (For example: "everybody is in this room".) Then all $f_n$ are $1$, and the series is

$$\exp(X) = 1 + X + \frac{X^2}2 + \frac{X^3}6 + \cdots$$

If a structure is an order, that is, if the people stand in a row, then $f_n = n!$. So the series is $1 + X + X^2 + \cdots = \frac1{1 - X}$.

:::atom comb.genfun.labelled | Sharing out names
Let $F$ and $G$ be the exponential series of two kinds of structures.

**(Product.)** $FG$ is the exponential series of this kind: divide the set into a first and a second part, either of which may be empty, and put a structure of the first kind on the first part and one of the second kind on the second.

**(Derivative.)** The derivative $F'$, taken term by term, is $\sum f_{n+1}\frac{X^n}{n!}$. For each $n$ it counts the structures of the first kind on a set with $n$ elements *to which one new element has been added*.
:::

The first part we have just calculated. For the second, the derivative of $f_n\frac{X^n}{n!}$ is $f_n\frac{X^{n-1}}{(n-1)!}$ for $n \ge 1$. The factorial swallows the exponent, and the numbers $f_n$ move one place down.

:::aloud
$F'$ | F prime
$\exp(X)$ | the exponential of X
:::

The two rooms now read $\exp(X) \cdot \exp(X) = \exp(2X)$, where $\exp(cX)$ is the series $\sum c^n\frac{X^n}{n!}$ for every number $c$. With $a$ green and $b$ white rooms one gets $\exp(aX) \cdot \exp(bX) = \exp((a + b)X)$. For whole numbers the law of the exponential function says no more than this: each person chooses a room.

::drills share

## The hats in one line

[People leave their hats at the door](/read/dev.comb.tally.exactly.what-overlaps), and everybody takes one in the dark. Each way to do this divides the people into two parts: those who have their own hat, and those who do not. On the first part nothing is to be chosen. The others have exchanged their hats among themselves, and *everybody* has a wrong one. Let $D$ be the exponential series of the numbers $D_n$ of ways in which everybody has a wrong hat. In all there are $n!$ ways. So

$$\frac1{1 - X} = \exp(X) \cdot D .$$

Now $\exp(-X)$ has negative coefficients and counts nothing, but one may calculate with it. And $\exp(-X) \cdot \exp(X) = 1$: a non-empty finite set has [as many subsets of even size as of odd size][^even]. Hence

$$D = \exp(-X) \cdot \frac1{1 - X} .$$

[^even]: The coefficient of $\frac{X^n}{n!}$ in this product is $\sum_k (-1)^k\binom nk$, and this is $0$ for $n \ge 1$.

To multiply by $1 + X + X^2 + \cdots$ is to replace each coefficient by the sum of all coefficients up to this place. So $\frac{D_n}{n!} = 1 - 1 + \frac12 - \dots + \frac{(-1)^n}{n!}$. All the adding and subtracting of overlaps has become one multiplication by $\exp(-X)$.

## A new guest

Back to the restaurant. Let $B_n$ be the number of ways for $n$ guests. If nobody comes there is one way, with no table, so $B_0 = 1$. In other words, $B_n$ counts the *partitions* of a set with $n$ elements: the ways to cut it into non-empty *blocks* without an order. These are the *Bell numbers*.

Anna, Boris and Clara are there, and David comes. Do not ask at which table he sits. Ask [*who does not sit with him*][^fifteen]. If these are $k$ of the three others, there are $\binom3k$ ways to say who they are, and they sit among themselves in one of $B_k$ ways. All the rest sit with David. So

$$\begin{aligned} B_4 &= 1 \cdot B_0 + 3 \cdot B_1 + 3 \cdot B_2 + 1 \cdot B_3 \\ &= 1 + 3 + 6 + 5 = 15 . \end{aligned}$$

[^fifteen]: ![fifteen]
  The fifteen ways for four guests. David is the dark one, and lines join those who sit together. In the first row everybody sits with him, and in the next rows one, two and three do not.

:::atom comb.genfun.bell-recursion | How the Bell numbers grow
For $n \ge 0$

$$B_{n+1} = \sum_{k=0}^n \binom nk B_k .$$

The exponential series $B$ of the Bell numbers is $\exp\bigl(\exp(X) - 1\bigr)$.
:::

The first formula we have just seen for $n = 3$, and nothing in the argument depends on the $3$. Read it as a statement about the series $B = \sum B_n\frac{X^n}{n!}$. On the left stand the Bell numbers for one more guest, so this is the derivative $B'$. On the right the guests are divided into those who sit with the new one, where nothing is left to choose, and the others. So

::live comb-genfun/tables

$$B' = \exp(X) \cdot B .$$

In $\exp(\exp(X) - 1)$ the series $\exp(X) - 1$ [is put into another one][^compose]. The result satisfies the same equation, by the chain rule. And such an equation computes each coefficient from the ones before it. So two solutions that both begin with $1$ are equal.

[^compose]: If $A$ has no constant term, then $A^k$ begins with $X^k$ or later. So in $1 + A + \frac{A^2}2 + \cdots$ only finitely many terms contribute to each coefficient. The derivative of $\frac{A^k}{k!}$ is $\frac{A^{k-1}}{(k-1)!} \cdot A'$ for $k \ge 1$, by the product rule. Added up, this is the chain rule: $\exp(A)' = \exp(A) \cdot A'$.

## A set of tables

That was a proof, but $\exp(\exp(X) - 1)$ came from nowhere. There must be a way to see it. What does it *count* if one series is put into another?

Let $A$ be the exponential series of a kind of structure that the *empty* set does not carry. So $A$ has the constant term $0$, and it may be put into

$$\exp(A) = 1 + A + \frac{A^2}2 + \frac{A^3}6 + \cdots$$

Look at one term. $A^k$ belongs to this: divide the people into a first, a second, …, a $k$-th part, and put a structure on each. No part is empty, for an empty part would carry none.

Now forget which part was the first. How many of these divisions become the same? The $k$ parts are not empty, and nobody is in two of them. So they are all different, and they can be ordered in exactly $k!$ ways. *All fibres have the size $k!$, and one may divide.* So $\frac{A^k}{k!}$ belongs to $k$ parts without an order, and $\exp(A)$ to any number of them.

For selections in which a letter may be repeated [this division failed](/read/dev.comb.tally.multinomial.how-many-choices), because an exchange of two equal letters changes nothing. Here two parts are never equal, since nobody is in both and neither is empty. That is why objects with names are often easier to count than objects without.

Now take the structure "these people sit at one table", which every non-empty set carries exactly once. Its series is $A = \exp(X) - 1$. So a set of tables has the series $\exp(\exp(X) - 1)$.

There is a second example that everybody has met. In a permutation of a finite set let each element point to the one that takes its place. If one follows the arrows, one comes back to the start. So the set falls into circles, the *cycles* of the permutation, and an element that stays is a circle of its own. Conversely, a set of circles gives a permutation.

:::pause
Let $A$ be the series of the structure "these people stand in a circle", where it only counts who stands directly behind whom. For $n \ge 1$ people there are $(n-1)!$ circles. What is $\exp(A)$?
+++
A set of circles is a permutation, and there are $n!$ permutations. So $\exp(A) = \frac1{1 - X}$, where

$$A = \sum_{n \ge 1} (n-1)!\,\frac{X^n}{n!} = X + \frac{X^2}2 + \frac{X^3}3 + \cdots$$

You may know this series from analysis, as the logarithm of $\frac1{1 - X}$. Here it says that a permutation is a set of cycles.
:::

::drills sets-of-things

## Counting the blocks as well

In how many ways can $n$ people sit at exactly $k$ tables, and how many permutations of them have exactly $k$ cycles? Call the first number $S(n, k)$ and the second $c(n, k)$. These are the [*Stirling numbers*][^names]. Again let one more person come. At the tables: this person either sits alone, or at one of the tables that are already there. In the circles: either alone, or directly behind one of the $n$ others. For $n, k \ge 0$ this gives

$$\begin{aligned} S(n+1, k+1) &= S(n, k) + (k+1)\,S(n, k+1) , \\ c(n+1, k+1) &= c(n, k) + n\,c(n, k+1) . \end{aligned}$$

[^names]: $S(n, k)$ is a number of the *second kind*, $c(n, k)$ one of the *first kind*. For three people and $k = 1, 2, 3$ they are $1, 3, 1$ and $2, 3, 1$.

At the beginning $S(0, 0) = c(0, 0) = 1$, and for $n \ge 1$ both numbers are $0$ at $k = 0$. The two rules differ in one place only: one joins a table in the first case, and a person in the second. What are these numbers good for?

:::atom comb.count.stirling | Blocks turn powers into falling products
For every whole number $n \ge 0$, as polynomials in $x$,

$$x^n = \sum_{k=0}^n S(n, k)\;x(x-1)\cdots(x-k+1) .$$

(For $k = 0$ the product is empty, that is, $1$.)
:::

Let $x = m$ be a whole number. There are $m^n$ maps from $n$ people to $m$ rooms. A map divides the people into blocks: those who go into the same room. If there are $k$ blocks, write them in some order. The first can get any of the $m$ rooms, the next any of the remaining $m - 1$, and so on. (If $k > m$, one of the factors is $0$, as it should be.) So the two sides agree for every whole number $m \ge 0$. And two polynomials that agree at infinitely many places are equal.

:::atom comb.genfun.cycles | Cycles turn rising products into powers
For every whole number $n \ge 0$, as polynomials in $x$,

$$x(x+1)(x+2)\cdots(x+n-1) = \sum_{k=0}^n c(n, k)\;x^k .$$
:::

For $n = 0$ both sides are $1$. When one more person comes, the left side is multiplied by $x + n$. On the right, $x$ stands for "alone, one cycle more", and $n$ for "behind one of the $n$ others, and no new cycle". This is the rule for the $c(n, k)$, and at $k = 0$ both sides have $0$ as soon as anybody is there.

:::note
*If you know linear algebra.* Put $-x$ for $x$ in the second formula and multiply by $(-1)^n$. Now it expresses the falling products by the powers, as the first formula expresses the powers by the falling products. Both are bases of the space of polynomials. So the matrices of the numbers $S(n, k)$ and $(-1)^{n-k}c(n, k)$ are [inverse to each other](/atom/comb.genfun.cycles).
:::

:::note
*How many cycles on average?* Let $n \ge 1$. Differentiate both sides, put $x = 1$, and divide by $n!$. On the right stands the average number of cycles of a permutation of $n$ points, and on the left $1 + \frac12 + \cdots + \frac1n$. [Counting in two ways](/read/dev.grp.permutations.average-number-of-cycles.hundred-boxes) gives the same, and says how often each length occurs.
:::

::drills blocks

:::write whole-proof proof | The new guest, from memory
Let $B_n$ be the number of partitions of a set with $n$ elements, and let $B = \sum B_n\frac{X^n}{n!}$. Prove that $B_{n+1} = \sum_{k=0}^n \binom nk B_k$ for $n \ge 0$, and that $B' = \exp(X) \cdot B$.
+++ hint
Look at the block of the new element. What is left if it is taken away?
+++ hint
What is the coefficient of $\frac{X^n}{n!}$ in $B'$, and what is it in $\exp(X) \cdot B$?
+++
Let $N$ be a set with $n$ elements and $e$ a new element. A partition of $N \cup \lbrace e \rbrace$ has exactly one block that contains $e$. Let $K$ be the set of the elements that are not in it. Then $K \subseteq N$, and the other blocks are a partition of $K$. Conversely let a set $K \subseteq N$ and a partition of $K$ be given. Add the block that consists of $e$ and of all elements of $N$ outside $K$. This is a partition of $N \cup \lbrace e \rbrace$, and the two steps undo each other. There are $\binom nk$ sets $K$ with $k$ elements, and each has $B_k$ partitions. This is the first formula.

For the second, the derivative of $B_{n+1}\frac{X^{n+1}}{(n+1)!}$ is $B_{n+1}\frac{X^n}{n!}$. So $B'$ has at $\frac{X^n}{n!}$ the coefficient $B_{n+1}$. In $\exp(X) \cdot B$ the coefficient of $X^n$ is $\sum_k \frac{B_k}{k!} \cdot \frac1{(n-k)!}$, and $n!$ times this is $\sum_k \binom nk B_k$. By the first formula the two are equal for every $n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask first whether the things have names. If they do, sharing them out costs a binomial coefficient.
- With $n!$ below every coefficient, the ordinary product does the sharing out.
- To find a recursion, add one element and look at the piece in which it lies.
- One may forget an order of $k$ parts by dividing by $k!$ if the parts are always different. Non-empty parts with names are.
- Two polynomials that agree at all whole numbers are equal. So counting can prove an equation between polynomials.
:::

## Problems

:::write triangle proof | The triangle and the restaurant
Prove that the numbers in front of the rows are the Bell numbers. Number the rows, and the places in each row, by $0, 1, 2, \dots$, and let $t(n, k)$ be the number at the place $k$ of the row $n$. Show that $t(n, 0) = B_n$ for all $n$. It helps to find out first what $t(n, k)$ counts.
+++ hint
In the row $3$ stand $5, 7, 10, 15$. Here $5 = B_3$ and $15 = B_4$. What lies between three guests and four?
+++ hint
Let a shy guest come to $n$ others. This guest sits alone or with some of $k$ particular *friends*, but never at a table with one of the other $n - k$.
+++
Let $0 \le k \le n$. A new guest comes to $n$ people. Of these, $k$ are friends of the new guest, and $n - k$ are strangers. Let $s(n, k)$ be the number of ways in which all $n + 1$ can sit down so that no stranger sits with the new guest. We show $t(n, k) = s(n, k)$.

*Beginning of a row.* For $k = 0$ the new guest sits alone, and the $n$ others sit as they like: $s(n, 0) = B_n$. For $k = n$ there is no restriction: $s(n, n) = B_{n+1}$. So $s(n + 1, 0) = B_{n+1} = s(n, n)$: each row begins with the last number of the row before.

*Along a row.* Let $k < n$, and let one of the strangers, $P$, become a friend. The $s(n, k + 1)$ ways that are now allowed are of two sorts. In some $P$ does not sit with the new guest. These are the $s(n, k)$ ways that were allowed before. In the others $P$ sits with the new guest. Let $P$ go home. What remains is an allowed way for the new guest, $k$ friends and $n - 1 - k$ strangers, and every such way arises once, for $P$ can come back to the table of the new guest. There are $s(n - 1, k)$ of these. So $s(n, k + 1) = s(n, k) + s(n - 1, k)$: the left neighbour and the number above it.

Finally $s(0, 0) = 1$. So $s$ begins like $t$ and obeys the two rules that determine the whole triangle. Hence $t(n, k) = s(n, k)$, and $t(n, 0) = B_n$.
:::

:::write moments proof | The hats and the restaurant
Let $n \ge 1$ people take their $n$ hats at random, and let $Z$ be the number of people who get their own. The average of $Z$ over all $n!$ ways is $1$. Show that the average of $Z^2$ is $2$ if $n \ge 2$, that the average of $Z^3$ is $5$ if $n \ge 3$, and in general that the average of $Z^m$ is the Bell number $B_m$ if $n \ge m$.
+++ hint
First find the average of $Z(Z - 1)$. What does this product count?
+++ hint
Write $Z^m$ with the help of falling products.
+++
The number $Z(Z-1) \cdots (Z-k+1)$ says in how many ways one can choose a first, a second, …, a $k$-th person, all different, among those who have their own hat. Add this up over all $n!$ ways, and count the other way round. For $k \le n$ choose the $k$ people first, in $n(n-1)\cdots(n-k+1)$ ways. The others can take their hats in $(n-k)!$ ways. The product is $n!$. So *the average of $Z(Z-1)\cdots(Z-k+1)$ is $1$*, for every $k \le n$.

Now $Z^m = \sum_{k=0}^m S(m, k)\,Z(Z-1)\cdots(Z-k+1)$. If $m \le n$, the average of each of these falling products is $1$, and so the average of $Z^m$ is $\sum_k S(m, k)$, the number of all partitions of a set with $m$ elements. This is $B_m$, for example $B_2 = 2$ and $B_3 = 5$.

*If you know groups:* a permutation of the $n$ people moves also the lists of $m$ people, in which a person may occur several times, and it fixes $Z^m$ of them. The average number of fixed points is the number of [orbits](/read/dev.grp.actions.burnside.counting-orbits). And two lists lie in one orbit exactly if the same places are equal in both. So each orbit gives a partition of the $m$ places. And if $m \le n$, every partition arises, since there are enough people for its blocks.
:::

:::write cycles proof | How many cycles on average?
Show that a permutation of $n \ge 1$ things has on average $1 + \frac12 + \frac13 + \dots + \frac1n$ cycles.
+++ hint
The numbers $c(n, k)$ are the coefficients of a polynomial $p$. What do $p(1)$ and $p'(1)$ say?
+++ hint
For the derivative of a product, divide by the product.
+++
Let $p(x) = x(x+1)\cdots(x+n-1) = \sum_k c(n, k)\,x^k$. Then $p(1) = \sum_k c(n, k) = n!$, and $p'(1) = \sum_k k\,c(n, k)$ is the number of all cycles of all permutations together. So the average is $\frac{p'(1)}{p(1)}$.

By the product rule $\frac{p'(x)}{p(x)} = \frac1x + \frac1{x+1} + \dots + \frac1{x+n-1}$ for $x > 0$. At $x = 1$ this is $1 + \frac12 + \dots + \frac1n$.

You may have met this number before. The average number of divisors of the numbers from $1$ to $n$ [lies between it and the number one less](/read/dev.comb.tally.double-count.two-ways).
:::
