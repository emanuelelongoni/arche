---
id: dev.geo.projective.order.one-picture-in-common
title: When does a plane made only of points and lines have coordinates?
status: draft
commission: the reading "when-plane-made-only-points" of the inquiry "projective" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.projective.order.one-picture-in-common/checks/
mathematics: dev.geo.projective.order.one-picture-in-common/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

There is a card game in which every card shows eight pictures. Turn over any two cards of the deck, and there is always [exactly one picture][^deck] that is on both. Who sees it first wins the cards.

A company wants to make such decks in several sizes, all after the same plan. With $3$ pictures on each card it gets a deck of $7$ cards. With $4$ pictures there are $13$ cards, with $5$ there are $21$, with $6$ there are $31$, with $8$ there are $57$. Only the deck with $7$ pictures on each card is missing. It should have $43$ cards.

[^deck]: ![deck]
  The deck with $3$ pictures on each card. Take any two cards.

:::write guess line
The designer says: "Give me one more week." Would you? Write one line.
:::

## How many cards?

Call the pictures *points* and the cards *lines*. We ask for three rules.

- Two different cards have exactly one picture in common.
- Two different pictures are together on exactly one card.
- There are four pictures, no three of them on one card.

The first rule is the game. The second is the plan of the company: no two pictures avoid each other. The third excludes silly decks, such as one in which the same picture is on all cards but one. So a deck is a [projective plane](/read/dev.geo.infinity.height.two-rails) with finitely many points, and nobody has spoken of numbers yet.

:::write count proof | Look at a card from a picture
Let $p$ be a picture that is not on the card $c$. Show that the number of cards with the picture $p$ is the number of pictures on $c$.

Suppose now that all cards have the same number $n + 1$ of pictures. How many cards contain a given picture? How many pictures are there, and how many cards?
+++ hint
Each card with the picture $p$ has exactly one picture in common with $c$.
+++ hint
For the number of all pictures, fix a picture $p$, and collect the others by the card that they share with $p$.
+++
Send each card through $p$ to the picture that it shares with $c$. In the other direction, send a picture $q$ on $c$ to the one card that contains $p$ and $q$. These two maps undo each other. So the numbers are equal.

Let every card have $n + 1$ pictures. For each picture $p$ there is a card without it, since of four pictures, no three on one card, three are different from $p$, and at least one of the three cards through two of them does not contain $p$. So $p$ is on $n + 1$ cards.

Every other picture is on exactly one of the $n + 1$ cards through $p$, and each of these has $n$ pictures besides $p$. So there are $1 + (n + 1)n$ pictures. Now count the pairs of a picture and a card that contains it: every picture is in $n + 1$ pairs, and every card is, too. So there are as many cards as pictures.
:::

And why do all cards have the same number of pictures? For two cards $c$ and $d$ there is [a picture $p$ on neither][^neither]. By the exercise both have as many pictures as there are cards through $p$.

[^neither]: Take the four pictures of the third rule. If each of them is on $c$ or $d$, then two of them, $a$ and $b$, are only on $c$, and two, $a'$ and $b'$, only on $d$. The common picture of the cards $aa'$ and $bb'$ is on neither $c$ nor $d$.

:::atom geo.projective.order | The order of a plane
For a projective plane with finitely many points there is a number $n \ge 2$, its *order*. Every line has $n + 1$ points, and every point is on $n + 1$ lines. There are $n^2 + n + 1$ points and as many lines. The plane over a field with $q$ elements has the order $q$.
:::

So the decks with $3$, $4$, $5$, $6$ and $8$ pictures come from the fields with $2$, $3$, $4$, $5$ and $7$ elements. For $7$ pictures the same way would need a field with $6$ elements. There is none, because the number of elements of a finite field is a power of a prime. But is that a proof? *The deck need not know any numbers.*

::drills count

## Decks from tables

Let us make a deck without speaking of fields. Take away one card, together with the $n + 1$ pictures on it. The other cards lose one picture each. What is left is an *affine plane*: there are $n^2$ pictures, every card has $n$ of them, and the cards fall into $n + 1$ classes of cards that have nothing in common any more.

Lay the $n^2$ pictures in a square, so that one class of cards gives the rows and another one the columns. Take a third class, number its cards, and [write at each place the number of the card][^squares] that contains it. Such a card meets each row and each column in one place. So we get a table in which every number occurs once in each row and once in each column. This is called a *Latin square*. If $n \ge 3$, there is a fourth class, and it has its table, too. A card of the third class and one of the fourth have exactly one place in common. So if one lays the two tables on each other, every pair of numbers occurs exactly once. Two such squares are called *orthogonal*.

[^squares]: ![squares]
  Two orthogonal squares with $n = 3$. In each of them the three places with a $0$ form a card. The rows, the columns and the two squares give $4$ classes of $3$ cards.

:::atom comb.designs.latin | Decks and Latin squares
Let $n \ge 2$. If any two squares in a set of Latin squares of order $n$ are orthogonal, then the set has at most $n - 1$ members. There is such a set with $n - 1$ members if and only if there is an affine plane with $n$ points on each line. If $n$ is a power of a prime, there is one.
:::

One can go back from the squares to the deck. Each class of cards gets one new picture, which is printed on all its cards, and one new card shows the $n + 1$ new pictures.

:::write recipe proof | A recipe for 57 cards
Let $p$ be a prime number. For $m = 1, \dots, p - 1$ write into the row $x$ and the column $y$ of a table the remainder of $mx + y$ after division by $p$. Rows and columns have the numbers $0, \dots, p - 1$.

Show that these are Latin squares and that any two of them are orthogonal. Which cards does the $m$-th table give for $p = 7$?
+++ hint
Two places in the same column have the same entry exactly if $p$ divides $m(x - x')$.
+++ hint
For two tables, you know the remainders of $mx + y$ and of $m'x + y$. What is the difference?
+++
We calculate with remainders modulo $p$. In a row $x$ is fixed, and $mx + y$ takes every value once when $y$ runs through all remainders. In a column $y$ is fixed. If $mx + y = mx' + y$, then $p$ divides $m(x - x')$. It does not divide $m$, so it divides $x - x'$, and $x = x'$. So the $p$ entries are different, and every value occurs once.

Let $m \ne m'$, and let two values $c$ and $c'$ be given. From $mx + y = c$ and $m'x + y = c'$ we get $(m - m')x = c - c'$. As $m - m'$ is not $0$ modulo $p$, there is exactly one such $x$, and then exactly one $y = c - mx$. So every pair occurs exactly once.

For $p = 7$ the table with the number $m$ gives seven cards, one for each $c$. The card shows the seven pictures at the places $(x, y)$ with $mx + y = c$, and the new picture of this class. With six tables, the rows and the columns this makes $8 \cdot 7 = 56$ cards. The last card shows the eight new pictures.
:::

:::pause
Try the same recipe with remainders modulo $6$. Where does it go wrong first?
+++
Already the second table is not a Latin square. For $m = 2$ the column $y = 0$ has the entries $0, 2, 4, 0, 2, 4$. The reason is $2 \cdot 3 = 6$.
:::

But perhaps there are five other squares of order $6$, which come from no calculation? In [a paper printed in 1782](https://scholarlycommons.pacific.edu/euler-works/530/) Leonhard Euler asked for just two. Each of six regiments sends six officers, one of each of six ranks. The thirty-six officers are to stand in a square so that each rank and each regiment occurs once in every row and in every column. He believed that it cannot be done. Gaston Tarry confirmed this in 1900 by going through all cases. Without two such squares there are no five, and so there is no deck with $43$ cards. But a list of cases does not say why. There is a proof that needs no list.

::drills tables

::live geo-projective/two-tables

## Forty-three sums

Suppose that there is a deck with $43$ cards and $43$ pictures, $7$ on each card. We give a rational number to every picture, $x_1, \dots, x_{43}$. Each card gets the sum of the numbers on it, $L_1, \dots, L_{43}$. Let $w$ be the sum of all $43$ numbers.

:::write squares proof | Add the squares
Show that, whichever numbers one chooses,

$$L_1^2 + \dots + L_{43}^2 = 6\,(x_1^2 + \dots + x_{43}^2) + w^2 .$$
+++ hint
Multiply out on both sides. How often does $x_1^2$ occur on the left, and how often $x_1x_2$?
+++
On the left $x_j^2$ occurs once for each card with the picture $j$, so $7$ times. On the right it occurs $6$ times, and once more in $w^2$. For two different pictures $j$ and $k$ there is exactly one card with both, and its square contains $2x_jx_k$. So this occurs once on the left, and on the right it occurs once in $w^2$.
:::

::live geo-projective/add-squares

This is all that we shall use of the deck. On one side there are $43$ squares, on the other $43$ squares with a factor $6$, and one more. Next we get rid of the factor. We have $6 = 2^2 + 1^2 + 1^2 + 0^2$, and with these numbers one finds

$$6\,(x_1^2 + x_2^2 + x_3^2 + x_4^2) = y_1^2 + y_2^2 + y_3^2 + y_4^2 ,$$

where
$$\begin{aligned} y_1 &= 2x_1 + x_2 + x_3, & y_2 &= -x_1 + 2x_2 + x_4, \\ y_3 &= -x_1 + 2x_3 - x_4, & y_4 &= -x_2 + x_3 + 2x_4 . \end{aligned}$$

Multiply out, and all products of two different $x_j$ cancel.

Four unknowns at a time: for this $43$ is one too few. So add a number $x_{44}$ that belongs to no picture, and $6x_{44}^2$ on both sides. With the same formulas for each of the eleven blocks of four we get

$$L_1^2 + \dots + L_{43}^2 + 6x_{44}^2 = y_1^2 + \dots + y_{44}^2 + w^2 .$$

The $x_j$ can be [computed from the $y_j$][^back], so we may choose the $y_j$ freely. Now comes the trick. We choose them so that $L_1^2 = y_1^2$, then $L_2^2 = y_2^2$, and so on up to $L_{43}^2 = y_{43}^2$. Then only three squares remain.

[^back]: For the first block $6x_1 = 2y_1 - y_2 - y_3$, $6x_2 = y_1 + 2y_2 - y_4$, $6x_3 = y_1 + 2y_3 + y_4$ and $6x_4 = y_2 - y_3 + 2y_4$.

Is this possible? $L_1$ is a linear expression in $y_1, \dots, y_{44}$. If $y_1$ has a coefficient other than $1$ in it, then the equation $L_1 = y_1$ can be solved for $y_1$. If the coefficient is $1$, then $L_1 = -y_1$ can be solved for $y_1$. Either way $y_1$ becomes an expression in the others, and $L_1^2 = y_1^2$. Put it in everywhere, and do the same with $L_2$ and $y_2$. After $43$ steps everything is a multiple of $y_{44}$. Put $y_{44} = 1$. What is left is

$$6x_{44}^2 = 1 + w^2$$

with two rational numbers $x_{44}$ and $w$.

:::write whole-proof proof | The end of the deck
Show that there are no such rational numbers. So there is no deck with $43$ cards.
+++ hint
Multiply by the square of a common denominator. You get $6r^2 = s^2 + t^2$ with whole numbers, not all $0$. Look at the remainders after division by $3$.
+++ hint
Which remainders can a square have after division by $3$? When is a sum of two squares divisible by $3$?
+++
Let $t \ne 0$ be a common denominator of $x_{44}$ and $w$, and multiply by $t^2$. This gives $6r^2 = s^2 + t^2$ with the whole numbers $r = tx_{44}$ and $s = tw$. If there are such numbers, choose them with $|t|$ as small as possible.

A square leaves the remainder $0$ or $1$ after division by $3$, and $0$ only if the number itself is divisible by $3$. The sum $s^2 + t^2$ is divisible by $3$. So both remainders are $0$, and $s$ and $t$ are divisible by $3$. Then $s^2 + t^2$ is divisible by $9$, so $2r^2$ is divisible by $3$, and so is $r$. But then $\frac r3, \frac s3, \frac t3$ are whole numbers with the same property, and $\left|\frac t3\right|$ is smaller than $|t|$. This is a contradiction.
:::

What was special about $6$? First, that $43 + 1$ is divisible by $4$. In general $n^2 + n + 2$ is divisible by $4$ exactly if $n$ leaves the remainder $1$ or $2$ after division by $4$. Second, that $6$ times a square is never a sum of two squares, apart from $0$. The step with the blocks works for every $n$, because [every whole number $n \ge 0$ is a sum of four squares](/atom/nt.squares.four-squares).

:::atom geo.projective.bruck-ryser | The theorem of Bruck and Ryser
Let there be a projective plane of order $n$, where $n$ leaves the remainder $1$ or $2$ after division by $4$. Then $n$ is a sum of two squares of whole numbers.
:::

The same way leads from the plane to $nr^2 = s^2 + t^2$ with $t \ne 0$. That $n$ itself is then a sum of two squares follows from [the theorem that says which numbers are sums of two squares](/atom/nt.squares.which).

So there is no plane of the order $22$ either. The first number that is no power of a prime and passes the test is $10 = 3^2 + 1^2$. Here one had to go through cases again. A computer search that had taken years [came to its end in January 1989](https://doi.org/10.4153/CJM-1989-049-4): there is no deck with $111$ cards. For $12$ nobody knows.

::drills exclude

::live geo-projective/which-decks

## Which decks have numbers?

Which figures must close in a plane, so that it has coordinates? We have seen that [the figures of Desargues close](/read/dev.geo.projective.moulton.half-of-glass) in every plane over a division ring. This is also enough.

:::atom geo.coordinates.theorem | Coordinates from Desargues
The points of an affine plane can be named by the pairs of elements of a division ring $K$, so that the lines are the sets $p + Kv$ with $v \ne 0$, if and only if the theorem of Desargues holds in the plane. The plane determines $K$ up to isomorphism.
:::

The numbers come from [the shifts of the plane](/read/dev.geo.affine.coordinates.nine-players): a number is a way to stretch all shifts at once, and the figures of Desargues make sure that there are enough of them.

:::pause
Suppose that the theorem of Desargues holds in the affine plane that is left when one card is taken out of a deck. What can you say about the number of pictures on each card? You may use that a finite division ring is a field.
+++
The affine plane has coordinates in a division ring $K$, and $K$ has as many elements as a line has points, that is, $n$. As $K$ is finite, it is a field, and $n = p^k$ for a prime number $p$. So each card of the deck has $p^k + 1$ pictures.
:::

So a designer who wants $n + 1$ pictures on each card, where $n$ is no power of a prime, must look for a plane without numbers. Are there finite planes without numbers at all? Yes. With $10$ pictures on each card there is the deck over the field with $9$ elements, and there are other decks of the same size in which [some figures of Desargues do not close](/read/dev.geo.affine.coordinates.nine-players). But no one has ever found a deck for which $n$ is not a power of a prime.

| $n$ | cards | is there a deck? |
|---|---|---|
| $2, 3, 4, 5$ | $7, 13, 21, 31$ | yes, from a field |
| $6$ | $43$ | no, by sums of squares |
| $7, 8, 9$ | $57, 73, 91$ | yes, from a field |
| $10$ | $111$ | no, by a computer |
| $11$ | $133$ | yes, from a field |
| $12$ | $157$ | nobody knows |

::drills numbers

:::recall guess
This was your answer to the designer. What would you say now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite plane one number $n$ fixes all others: $n + 1$ points on each line, $n^2 + n + 1$ in all.
- From a plane of order $n$ one gets $n - 1$ Latin squares, any two of them orthogonal, and from such squares a plane.
- That one recipe fails for $6$ is no proof. One needs a reason that holds for every deck.
- Give numbers to the points, add along the lines, and square. The deck becomes an equation.
- An affine plane has coordinates in a division ring exactly if the figures of Desargues close in it.
:::

## Problems

:::write lost-cards proof | Two lost cards
A deck with $57$ cards, $8$ pictures on each, comes out of the printer. Two cards get lost. (The game in the shops really has only $55$ cards.) You have the other $55$ and want to paint the lost ones again.

1. How often does each picture occur on the $55$ cards? Which picture was on both lost cards?
2. Fourteen pictures were on exactly one of the two lost cards. How do you find out which of them belong together?
3. Now eight cards are lost, and you do not remember any of them. But you have a list of all $57$ pictures. Show that you can still restore all of them.
+++ hint
In the full deck, any two pictures are together on one card. What does it mean if you do not find such a card for $X$ and $Y$?
+++ hint
For the third part: on each lost card there is a picture that is on no other lost card. Why? How do you recognise it?
+++
1. In the full deck every picture is on $8$ cards. The two lost cards had exactly one picture $P$ in common. It now occurs $6$ times, and it is the only one that does. The $7 + 7$ other pictures of the lost cards occur $7$ times. The remaining $57 - 15 = 42$ pictures occur $8$ times.

2. Let $X$ and $Y$ be two of the fourteen. In the full deck exactly one card had both. If you find it among the $55$, then $X$ and $Y$ were on different lost cards, because no second card has both. If you do not find it, it is lost, and $X$ and $Y$ belong together. So take one $X$. One lost card had $P$, $X$ and all those of the fourteen that you never see together with $X$. The other one had the rest and $P$.

3. A lost card shares one picture with each of the seven other lost cards. So at most $7$ of its $8$ pictures are on another lost card, and at least one picture $X$ is on this lost card only. Such an $X$ occurs $7$ times among the cards that you have, and conversely a picture that occurs $7$ times was on exactly one lost card. For each such $X$ paint a card with $X$ and all pictures of the list that you never see together with $X$. This is the lost card on which $X$ was. In this way you get every lost card, some of them perhaps several times. The list is needed only if all eight lost cards had one picture in common. Then this picture is on none of your cards.
:::
