---
id: dev.nt.remainders.selections.a-whole-average
title: How many integers must there be so that a hundred of them have a whole average?
status: draft
commission: the reading "what-sum-n-them-know" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.selections.a-whole-average/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take any five integers. Three of them have an average that is an integer. Try to prevent it.

::live nt-remainders/five

With four integers you can prevent it, for example with $0, 0, 1, 1$. Any three of them have the sum $1$ or $2$, and the average is $\frac13$ or $\frac23$.

And if we want a hundred integers with a whole average? How many must be given, so that a hundred of them can always be found?

:::write guess line
For three integers, five are enough and four are not. For two integers? Guess the number for a hundred.
:::

That three integers have a whole average means that $3$ divides their sum. So only the remainders count, and the question is: *how many integers force $n$ of them to have a sum divisible by $n$?*

We cannot do with fewer than $2n - 1$. Take $n - 1$ times the number $0$ and $n - 1$ times the number $1$. Whoever chooses $n$ of these $2n - 2$ numbers has to take at least one $1$ and cannot take more than $n - 1$. The sum lies between $1$ and $n - 1$. We shall see that one more integer is always enough.

## Two conditions

A first attempt uses drawers. Write the $n$ integers $a_1, \dots, a_n$ in a row, and add them one after the other:

$$0, \quad a_1, \quad a_1 + a_2, \quad \dots, \quad a_1 + \cdots + a_n .$$

These are $n + 1$ numbers, and there are only $n$ remainders. So two of them [leave the same remainder][^walk], and the difference is the sum of a block of neighbours.

:::atom comb.ramsey.subset-sum | A block whose sum is divisible by $n$
Among $n \ge 1$ integers $a_1, \dots, a_n$ there are neighbours $a_{i+1}, \dots, a_j$ with $i < j$ whose sum is divisible by $n$.
:::

[^walk]: ![walk]
  The sums of $4, 4, 3, 1, 2$ on a clock with $5$ hours. The walk comes back to the class $4$, and what lies between the two visits, $4 + 3 + 1 + 2 = 10$, has a sum divisible by $5$.

This is nice, and only $n$ integers were needed. But the block can have any length. We want *exactly* $n$ terms, and partial sums control only the sum, not the number of terms. *We need a method that takes two conditions at once.*

## A switch

Let $n = p$ be a prime, and let $a_1, \dots, a_{2p-1}$ be given. We want to choose some of them. A choice says for each position "yes" or "no". Can an unknown modulo $p$ say this?

:::pause
Find a power of $x$ that is $1$ for every class $x \ne 0$ modulo $p$ and $0$ for $x = 0$. Write with it the two conditions: the number of chosen terms is divisible by $p$, and their sum is divisible by $p$.
+++
By Fermat's theorem $x^{p-1}$ is [a switch][^dials]. Give each position its own unknown $x_i$, and choose the position if $x_i \ne 0$. The two conditions are

$$\begin{aligned}x_1^{p-1} + \cdots + x_{2p-1}^{p-1} &= 0, \\ a_1x_1^{p-1} + \cdots + a_{2p-1}x_{2p-1}^{p-1} &= 0 .\end{aligned}$$
:::

[^dials]: ![dials]
  Five terms and two dials with three hours. One dial counts the chosen terms, the other adds them. Both must point to $0$.

Now count degrees. The two equations have a degree of at most $p - 1$ each, together at most $2p - 2$, and there are $2p - 1$ unknowns. This is just enough for [the theorem on equations of small degree](/read/dev.nt.remainders.warning.never-fifty). If the degrees add up to less than the number of unknowns, and $(0, \dots, 0)$ is a solution, there is another one.

So there is a choice that is not empty, and the number of chosen terms is divisible by $p$. It lies between $1$ and $2p - 1$. Only $p$ itself is left.

:::atom nt.modular.egz-prime | Among $2p - 1$ integers, $p$ with a sum divisible by $p$
Let $p$ be a prime. Among any $2p - 1$ integers there are $p$, at different positions, whose sum is divisible by $p$.
:::

The strange number $2p - 1$ has explained itself. It is one more than two times $p - 1$.

::drills switch

## From primes to products

For $n = 4$ the argument fails, since there is no switch modulo $4$. A polynomial with integer coefficients has values of the same parity at $0$ and at $2$, so it cannot be $0$ at the one and $1$ at the other. But we can build. Let eleven integers be given, and let us look for six with a sum divisible by $6 = 2 \cdot 3$.

Among any three integers there are two with an even sum. Take such a pair away, and again one, as long as there are three left. From eleven integers we get [five pairs][^groups]. Now each pair has an even sum, so half of it is an integer. We have five integers, the five halves, and among them there are three whose sum is divisible by $3$. The six integers in these three pairs have a sum divisible by $6$.

[^groups]: ![groups]
  Eleven integers, five pairs with an even sum, and three of these pairs. One integer is left over.

:::pause
Do the same for $n = km$, if $k$ and $m$ are numbers for which it is already known. How many groups of $m$ do you get out of $2km - 1$ integers?
+++
$2k - 1$ groups, just as many as one needs for $k$. For if $2k - 2$ groups are already taken, there remain $2km - 1 - (2k - 2)m = 2m - 1$ integers, enough for another one. Each group has a sum $m s_j$ with an integer $s_j$. Among the $2k - 1$ numbers $s_j$ there are $k$ with a sum divisible by $k$. Together their groups have $km$ members and a sum divisible by $km$.
:::

For $n = 1$ one integer is enough, since $1$ divides everything. Every $n > 1$ is a product of primes, so we reach all $n$.

:::atom nt.modular.egz | Among $2n - 1$ integers, $n$ with a sum divisible by $n$
Let $n \ge 1$. Among any $2n - 1$ integers there are $n$, at different positions, whose sum is divisible by $n$.
:::

Paul Erdős, Abraham Ginzburg and Abraham Ziv proved this in 1961. For a hundred integers one needs $199$.

:::recall guess
For two it is three: two of three integers have the same parity, and $0, 1$ are not enough. For a hundred it is $199$, and $198$ are not enough.
:::

::drills products

## How to find them

The equations say that there is a choice. They do not say which one. Is there a way to *find* it?

Here are nine integers, already replaced by their remainders modulo $5$ and sorted:

$$0, \; 0, \; 1, \; 1, \; 2, \; 2, \; 3, \; 3, \; 4 .$$

We look for five. Put the last one, $4$, aside; we shall take it in any case. Join the others in four pairs, each number with the one four places further: $(0, 2), (0, 2), (1, 3), (1, 3)$. From each pair we take exactly one. Then we have five terms, whatever we do. The *number* is right from now on, and only the sum has to be made right.

Begin with the smaller ones, $0 + 0 + 1 + 1 = 2$. We want $-4 \equiv 1$. In each pair we may exchange the smaller number for the larger one, and here this adds $2$ each time. If we may exchange in the first pair only, we can have $2$ or $4$. If we may exchange in the first two, we can have $2$, $4$ or $1$. So exchange in both, and $2 + 2 + 1 + 1 + 4 = 10$.

:::pause
Why does this always work? Begin with the sum of the smaller numbers of all pairs. Let $B$ be the set of the classes that one can reach if one may exchange only in the first few pairs, and let the next pair have the difference $d \ne 0$. What is the new set, and why is it larger, if $B$ was not already everything?
+++
The new set is $B$ together with $B + d$. If it were not larger, then with each $b$ also $b + d$ would be in $B$, and so $b + 2d, b + 3d, \dots$. Modulo a prime [these are all classes][^grow]. So $B$ would have been everything. We begin with one class, and there are $p - 1$ pairs. In the end all $p$ classes are reached.
:::

[^grow]: ![grow]
  Above, modulo $5$: the steps of size $2$ visit every class. Below, modulo $4$: they come back after two steps, and the set $\{0, 2\}$ does not grow.

Only one case is left, that some pair consists of two equal numbers. Then all the numbers between them in the sorted list are equal too. These are $p$ equal numbers, and [their sum is divisible by $p$](/atom/nt.modular.egz-prime.proof-sort-and-exchange). So one has only to sort and to add.

::proofs two-ways

Both proofs need a prime, but for different reasons. The first uses Fermat's theorem. The second needs that the multiples of every $d \ne 0$ visit all classes. [There is a third one][^third], and it says more.

[^third]: *Counting the choices.* [Add a power of the sum over all choices of $p$ terms.](/atom/nt.modular.egz-prime.proof-sum-over-all-selections) It turns out that the number of good choices leaves the remainder $1$ on division by $p$. For $0, 0, 1, 1, 2$ and $p = 3$ there are four. A number with the remainder $1$ is never $0$.

::drills sorting

## Points instead of numbers

Take points with two integer coordinates. How many must there be, so that $n$ of them have a centre with integer coordinates? With $n - 1$ copies of each of the four points $(0, 0), (1, 0), (0, 1), (1, 1)$ one cannot do it. For each coordinate of the sum of $n$ of them lies between $0$ and $n$, and if it is divisible by $n$, it is $0$ or $n$. Then all $n$ points agree in this coordinate. If this holds for both, they are $n$ copies of one point, and there are only $n - 1$. So $4n - 4$ are not enough. Arnfried Kemnitz asked in 1983 whether $4n - 3$ are. The equations of this page give a little less. If $n = p$ is a prime, there are now three of them, with degrees that add up to at most $3p - 3$. So among $3p - 2$ points there is a choice, not empty, with the right sums, but it can have $p$ or $2p$ points. In 2003 Christian Reiher, then a student, and independently Carlos di Fiore found the missing idea. They used such equations several times and compared the numbers of solutions. The answer is $4n - 3$.

:::write whole-proof proof | A switch and two equations, with nothing in front of you
Let $p$ be a prime. Prove that among any $2p - 1$ integers there are $p$, at different positions, whose sum is divisible by $p$. You may use: polynomials without constant terms modulo $p$, whose degrees add up to less than the number of unknowns, have a common zero other than $(0, \dots, 0)$.
+++ hint
Which power of an unknown says "chosen" or "not chosen"?
+++ hint
One equation for the number of the chosen terms, and one for their sum.
+++
Let $a_1, \dots, a_{2p-1}$ be the integers. Take the unknowns $x_1, \dots, x_{2p-1}$ modulo $p$ and the two polynomials $\sum x_i^{p-1}$ and $\sum a_ix_i^{p-1}$. They have no constant term, and their degrees add up to at most $2p - 2 < 2p - 1$. So they have a common zero $x \ne (0, \dots, 0)$. Let $I$ be the set of all $i$ with $x_i \ne 0$. By Fermat's theorem $x_i^{p-1}$ is $1$ for $i$ in $I$ and $0$ otherwise.

So the first equation says that the number of elements of $I$ is divisible by $p$. This number is at least $1$ and at most $2p - 1$, so it is $p$. The second equation says that the sum of the $a_i$ with $i$ in $I$ is divisible by $p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look first for the example that is just not enough. It tells what the answer can be.
- Modulo a prime $x^{p-1}$ is a switch. With it a question about choices becomes a question about equations.
- Each condition costs one equation, and each equation costs its degree in unknowns. The number of unknowns must be larger than the sum of the degrees, and $0$ must be a solution.
- From primes one comes to products by making groups, and by treating each group as one number.
- An existence proof and a procedure are different things, and it is worth having both.
- A set of classes modulo a prime grows if one adds a copy shifted by some $d \ne 0$, unless it is empty or already everything.
:::

## Problems

:::write lattice-midpoints proof | A midpoint among five
(a) Show that among any five points of the plane with integer coordinates there are two whose midpoint has integer coordinates, and that four points are not always enough.

(b) How many points does one need in space, and how many with $k$ coordinates?
+++ hint
Only the remainders modulo $2$ matter.
+++
The midpoint of two points has integer coordinates exactly if each coordinate of one has the same remainder modulo $2$ as that of the other. With $k$ coordinates there are $2^k$ patterns of remainders. So among $2^k + 1$ points two have the same pattern, and $2^k$ points with different patterns contain no such pair. For the plane one needs $5$ points, in space $9$.
:::

:::write only-equal-ones proof | No block at all
Let $n \ge 2$, and let $a_1, \dots, a_{n-1}$ be integers such that no non-empty choice of them has a sum divisible by $n$. Show that all of them leave the same remainder on division by $n$.
+++ hint
How many different remainders have $a_1$, $a_1 + a_2$, $a_1 + a_2 + a_3$, and so on?
+++ hint
For $n = 2$ there is only one integer. For $n \ge 3$ the remainder of $a_2$ is not $0$. Which of the sums has the same one?
+++
For $n = 2$ there is nothing to show. Let $n \ge 3$. The sums $s_j = a_1 + \cdots + a_j$ for $1 \le j \le n - 1$ are not divisible by $n$, and no two of them leave the same remainder, for their difference is the sum of a choice. So their remainders are $1, \dots, n - 1$, each once.

The remainder of $a_2$ is not $0$, so $a_2 \equiv s_j$ for some $j$. If $j \ge 2$, then $s_j - a_2$ is the sum of $a_1, a_3, \dots, a_j$, a non-empty choice, and it would be divisible by $n$. So $j = 1$, and $a_2 \equiv a_1$. The order of the integers was arbitrary. So any two of them leave the same remainder.
:::

::problem x.nt.remainders.selections
