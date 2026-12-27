---
id: dev.comb.tally.double-count.two-ways
title: What does one learn by counting the same thing twice?
status: draft
commission: the reading "what-counting-twice-gives" of the inquiry "counting-means" in docs/proposals/levels
checks: dev.comb.tally.double-count.two-ways/checks/
mathematics: dev.comb.tally.double-count.two-ways/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

At a ball there are $100$ people who lead and $100$ who follow. Every dance is danced by one leader and one follower. Afterwards everybody is asked with how many different partners they danced. The leaders say: with $7$, on average. The followers say: with $4$.

We were not there, and we know none of these people. But at least one of them has given a wrong number.

Now suppose that there were $175$ followers, and that the two averages were again $7$ and $4$.

:::write guess line
$100$ leaders with $7$ partners on average, and $175$ followers with $4$. Can this be true? Decide in one line, and say what your answer rests on.
:::

## One table, two sums

Imagine a table with a row for each leader and a column for each follower. Wherever two people danced with each other at least once, put a mark. The number of partners of a leader is the number of marks in a row. If all leaders add up their partners, they get the number of all marks. And if all followers do so, they [get the same number][^corner].

[^corner]: ![corner]
  Three leaders in rows, three followers in columns. A dot: these two danced together. The row sums and the column sums meet in the corner.

So with $100$ on both sides, the averages are both $\frac1{100}$ of the number of marks, and they are equal. It does not matter who danced with whom, nor who was popular. With $m$ leaders, $n$ followers and $M$ marks the averages are $\frac Mm$ and $\frac Mn$. If anybody dances at all, then the average of the leaders divided by that of the followers is $\frac nm$. *This number is fixed before the music starts.*

For $100$ and $175$ it is $\frac{175}{100} = \frac74$, and this time the answers fit. Such an evening is possible: let four leaders and seven followers form a group, in which every leader dances with every follower. There are $25$ groups.

::live comb-tally/marks

:::recall guess
This was your guess. Which facts about the evening turned out not to matter?
:::

:::atom comb.tally.double-count | Counting by rows and by columns
Take a table with finitely many rows and columns, and marks in some of its places.

The sum of the numbers of marks in the rows is the number of all marks, and so is the sum of the numbers of marks in the columns.
:::

This is the [rule of fibres](/read/dev.comb.tally.rules.same-number), used twice. The marks form one set. One map sends each mark to its row, and another sends it to its column. A fibre of the first map consists of the marks in one row, and a fibre of the second of the marks in one column.

The difficult part is not the theorem. It is to see a table where nobody has drawn one, and to say what a mark means.

::drills find-the-table

:::note
*If you know groups.* Let a finite group act on a finite set. The rows are the elements of the group, the columns the points of the set, and a mark says that the element leaves the point where it is. To read this table in both directions is the first step in [counting orbits](/read/dev.grp.actions.burnside.counting-orbits).

Take all permutations of $n \ge 1$ points. Each column has $(n-1)!$ marks, so there are $n!$ marks for $n!$ permutations. *On average a permutation leaves exactly one point where it is.* In the same way one finds [how many cycles it has on average](/read/dev.grp.permutations.average-number-of-cycles.hundred-boxes).
:::

## When one knows only bounds

Often one does not know the sums exactly. But something can still be said about a finite table. If each of the rows has at least $a$ marks, there are at least $a$ times as many marks as rows. If each of the columns has at most $b$, there are at most $b$ times as many marks as columns. The marks in the middle disappear:

$$a \cdot (\text{number of rows}) \le b \cdot (\text{number of columns}) .$$

If moreover every row has *exactly* $a$ marks and every column *exactly* $b$, then both sides are equal.

Here is a use for that. From $n$ people a team of $k$ is to be chosen, and one of the team is to be its captain. Let the rows be the teams and the columns the people, and mark who belongs to which team. Every row has $k$ marks. The column of a person has as many marks as there are ways to choose the other $k - 1$ members from the other $n - 1$ people. So for $k \ge 1$ and $n \ge 1$

$$k \binom nk = n \binom{n-1}{k-1} .$$

A mark is a team with a captain. On the left one chooses the team first, on the right the captain.

::drills bounds

## Somebody is at least average

Eight friends sit down at a round table. At each of the eight places lies a card, one for each friend, and nobody has noticed: [everyone sits in front of a wrong card][^round]. The table top can be turned. Show that it can be turned so that at least two of them have the right card in front of them.

[^round]: ![round]
  The same with six friends, outside, and their cards on the table. Turn the table clockwise by $0, 1, \dots, 5$ steps. A dot below is a friend who then has the right card. There are six dots, and none above $0$.

One might try to say how far to turn it. There is no hope, since we do not know who sits where. So let us make a table of another kind. The rows are the friends, and the columns are the eight positions of the table top. Put a mark where the friend has the right card in this position. Each friend has exactly one mark, for the card with their name comes to their place in exactly one position. So there are $8$ marks. But the column of the present position is empty. The $8$ marks lie in $7$ columns, and so [one of these columns has at least two][^average].

[^average]: In a finite list of numbers, not empty, one of them is at least as large as the average, and one is at most as large. Otherwise the sum would be too small, or too large.

Somebody has to be at least average. We have proved that a good position is there, and we have not said which.

::live comb-tally/round

:::atom comb.ramsey.pigeonhole | More things than places
**(Finite.)** Put more than $m \cdot n$ objects into $n \ge 1$ boxes, where $m \ge 0$ is a whole number. Then some box contains more than $m$ of them.

**(Infinite.)** Put infinitely many objects into finitely many boxes. Then some box contains infinitely many.
:::

For the first part we may suppose that there are only finitely many objects: otherwise keep $mn + 1$ of them. Let the rows be the objects and the columns the boxes. Every row has one mark, and so there are more than $mn$ marks. If every column had at most $m$ marks, there would be at most $mn$. For the second part an average makes no sense. But finitely many finite boxes hold only finitely many objects.

This is called the *pigeonhole principle*. Rome has more than two million inhabitants, and nobody has as many as a million hairs on their head. So the boxes are the possible numbers of hairs from $0$ to $999\,999$. There are more than $2 \cdot 1\,000\,000$ people for them, and hence there are three people in Rome with the same number of hairs. No hair has to be counted.

:::pause
Where is the case $m = 1$ hidden in the fact that there is no injective map from a larger finite set to a smaller one?
+++
It *is* that fact, if there are finitely many objects. Send each object to its box. If there are more objects than boxes, some box contains more than one object. So two objects go to the same place, and the map is not injective. Conversely, if no box has two objects, the map is injective. (If there is no box at all, then there is no map either.)
:::

::drills at-least-average

## An identity without calculation

Counting twice also proves that two formulas give the same number. Then neither side has to be transformed into the other. One looks for a set that both of them count.

Add up the squares of the numbers $1, 4, 6, 4, 1$, that is, of the numbers $\binom4i$ for $i = 0, \dots, 4$. The result is $1 + 16 + 36 + 16 + 1 = 70$. This is $\binom84$. An accident?

Let there be eight people, four with a hat and four without. A group of four can be chosen in $\binom84$ ways. [Sort these groups][^hats] by the number $i$ of hats in them. The $i$ people with a hat are chosen in $\binom4i$ ways, and the $4 - i$ without in $\binom4{4-i}$ ways. This is the same number as $\binom4i$: to choose who comes is to choose who stays. So there are $\binom4i \cdot \binom4i$ groups with $i$ hats, and all together there are $\binom84$.

[^hats]: ![hats]
  The same with four people and groups of two. $P$ and $Q$, the dark ones, have a hat. There are $1 + 4 + 1 = 6$ groups, with no hat, one hat and two hats.

:::atom comb.count.vandermonde | Choosing from two kinds
For whole numbers $m, n, k \ge 0$

$$\sum_{i=0}^k \binom mi \binom n{k-i} = \binom{m+n}k .$$

For $m = k = n$ this says $\displaystyle\sum_{i=0}^n \binom ni^2 = \binom{2n}n$.
:::

The proof is the story with $m$ hats, $n$ people without, and groups of $k$. If $i > m$ or $k - i > n$, then one of the two factors is $0$, and indeed there is no such group. One can also prove the formula by induction. The story does more: it tells what each term of the sum counts.

::drills same-set

## When the table does not end

Rows first or columns first, the total is the same. Is this so clear that it needs no hypothesis? Take infinitely many rows and columns, and instead of marks take [numbers][^diagonal]: $1$ on the diagonal, $-1$ just to the right of it, and $0$ everywhere else.

Every row has the sum $1 - 1 = 0$. So all rows together give $0$. The first column has the sum $1$, and every other column has the sum $-1 + 1 = 0$. So all columns together give $1$.

[^diagonal]: ![diagonal]
  The sums of the rows stand on the right, those of the columns below. What belongs in the corner?

:::pause
Cut the table off after $n$ rows and $n$ columns. Now both ways must give the same number. Which one, and where does it come from in each of the two ways?
+++
It is $1$. By columns nothing has changed: $1 + 0 + \dots + 0$. By rows, all but the last give $0$. The last row has its $1$ but no longer its $-1$, which lies just outside. So the rows give $0 + \dots + 0 + 1$. The larger the table, the further down the $1$ moves. In the infinite table there is no last row, and it is gone.
:::

Something like this has happened before. The numbers $0, 1, 2, \dots$ could be [matched with a part of themselves](/read/dev.comb.tally.rules.same-number), because there is no last one. In analysis one learns when the order does not matter. It is enough that the sums of finitely many *absolute values* [stay below some bound](/atom/ana.exchange.double-sum).

::drills no-last-row

Now go back to the ball. Let there again be as many leaders as followers, and let each leader have $7$ partners and each follower $4$. With $100$ on both sides this is impossible. But suppose that the ball has no end of guests. Let four leaders and seven followers form a group as before, then the next four and the next seven, and so on for ever. Then every leader has $7$ partners and every follower $4$. And there are as many leaders as followers, since both can be numbered $0, 1, 2, \dots$. So if one hears only that there were as many leaders as followers, one may conclude: a number was wrong, *or* the ball was infinite.

## The two proofs, from memory

:::write whole-proof proof | Bounds from both sides
Let a table have finitely many rows and columns. Every row has at least $a$ marks, and every column has at most $b$, where $a, b \ge 0$. Prove that $a$ times the number of rows is at most $b$ times the number of columns. Then use this to prove for whole numbers $m \ge 0$ and $n \ge 1$: if more than $mn$ objects are put into $n$ boxes, some box contains more than $m$ objects.
+++ hint
What do both products have to do with the number of marks?
+++ hint
For the second part suppose that every box contains at most $m$ objects. What are the rows and the columns?
+++
Let $x$ be the number of rows, $y$ the number of columns and $M$ the number of marks. Every mark lies in exactly one row, so $M$ is the sum of the numbers of marks in the rows. This is a sum of $x$ numbers, each at least $a$, and so $M \ge a \cdot x$. Every mark lies in exactly one column, and in the same way $M \le b \cdot y$. Hence $a \cdot x \le b \cdot y$.

For the second part keep only $mn + 1$ of the objects, if there are more. Suppose that every one of the $n$ boxes contains at most $m$ of them. Let the rows be the objects and the columns the boxes, and mark the box in which an object lies. Then every row has one mark, and every column at most $m$. So there are at most $m \cdot n$ objects. But there are $mn + 1$. Hence some box contains more than $m$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When two kinds of things are related, draw the table. Say in one sentence what a mark means.
- Count the marks by rows and by columns. If one of the two totals is easy, you know the other.
- A lower bound for every row and an upper bound for every column compare the number of rows with the number of columns.
- To show that something exists, take an average over finitely many possibilities. One of them is at least as good.
- To prove that two numbers are equal, look for one set that both of them count.
- Before you exchange two infinite sums, ask what allows it.
:::

## Problems

:::write divisors proof | How many divisors on average?
For a whole number $k \ge 1$ let $d(k)$ be the number of its positive divisors. For $k = 1, \dots, 10$ these are $1, 2, 2, 3, 2, 4, 2, 4, 3, 4$, and no simple rule is to be seen. Find a way to compute $d(1) + d(2) + \dots + d(100)$ without looking for the divisors of a single number. Then show, for every $n \ge 1$, that the average of $d(1), \dots, d(n)$ is larger than $H_n - 1$ and at most $H_n$, where $H_n = 1 + \frac12 + \frac13 + \dots + \frac1n$.
+++ hint
In which table are the $d(k)$ the numbers of marks in the columns?
+++ hint
How many numbers up to $100$ are multiples of $7$?
+++
Let the rows and the columns be the numbers from $1$ to $n$, and mark the place in the row $j$ and the column $k$ if $j$ divides $k$. The column $k$ has $d(k)$ marks. The row $j$ has a mark for each multiple $j, 2j, 3j, \dots$ up to $n$. Their number is $\frac nj$, rounded down to a whole number. So

$$d(1) + \dots + d(n) = \Bigl\lfloor \frac n1 \Bigr\rfloor + \Bigl\lfloor \frac n2 \Bigr\rfloor + \dots + \Bigl\lfloor \frac nn \Bigr\rfloor ,$$

where the brackets stand for rounding down. For $n = 100$ this is $100 + 50 + 33 + 25 + \dots + 1 = 482$.

Rounding down takes away less than $1$. So each term is larger than $\frac nj - 1$ and at most $\frac nj$. Add up over all $j$: the sum is larger than $n H_n - n$ and at most $n H_n$. Divide by $n$.
:::

:::write friends proof | The same number of friends
In a group of $n \ge 2$ people some pairs may be friends. Friendship is always mutual, and nobody counts as a friend of their own. Show that two people have the same number of friends in the group.
+++ hint
Which numbers of friends are possible? There seem to be as many boxes as people.
+++ hint
Can somebody who is everybody's friend be in the same group as somebody who has no friend?
+++
Each person has between $0$ and $n - 1$ friends. These are $n$ possible numbers for $n$ people, which is one box too many. But if somebody has $0$ friends, then nobody is a friend of all the others, and so nobody has $n - 1$. So the numbers $0$ and $n - 1$ do not both occur, and at most $n - 1$ numbers are left. For $n$ people this is not enough, and two of them have the same number.
:::

:::write irrational proof | Close to a whole number
Let $x$ be a real number and $N \ge 1$ a whole number. Show that among the multiples $x, 2x, \dots, Nx$ there is one whose distance from the nearest whole number is at most $\frac1{N}$. Try it first with $x = \sqrt2$ and $N = 5$.
+++ hint
For each of the numbers $0, x, 2x, \dots, Nx$ look at how far it lies above the largest whole number that does not exceed it. Divide the numbers $t$ with $0 \le t < 1$ into $N$ pieces of equal length.
+++ hint
If this is in the same piece for two of the multiples, what can you say about the difference of the two multiples?
+++
For each $k$ from $0$ to $N$ let $r_k$ be the number with $0 \le r_k < 1$ for which $kx - r_k$ is a whole number. Divide the numbers $t$ with $0 \le t < 1$ into the $N$ pieces with $\frac jN \le t < \frac{j+1}N$, for $j = 0, \dots, N - 1$. Put each $k$ into the piece in which $r_k$ lies. There are $N + 1$ numbers $k$ and only $N$ pieces. So there are $k < l$ such that $r_k$ and $r_l$ lie in the same piece, and they differ by less than $\frac1N$. Now $(l - k)x$ differs from $r_l - r_k$ by a whole number. So its distance from some whole number, and all the more from the nearest, is less than $\frac1N$, and $l - k$ is one of the numbers from $1$ to $N$.

For $x = \sqrt2$ and $N = 5$: $5 \cdot \sqrt2 = 7.0710\dots$ is closer than $\frac15$ to $7$.
:::
