---
id: dev.comb.paths.objects.same-cut
title: Why do brackets, trees and polygons have the same numbers?
status: draft
commission: the reading "what-last-step-tells" of the inquiry "series-memory" in docs/proposals/levels
checks: dev.comb.paths.objects.same-cut/checks/
mathematics: dev.comb.paths.objects.same-cut/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Compute $a \cdot b \cdot c \cdot d$ without changing the order of the letters. This takes three multiplications, and brackets say how to do it. There are $5$ possibilities:

$$a(b(cd)), \quad a((bc)d), \quad (ab)(cd), \quad (a(bc))d, \quad ((ab)c)d .$$

Now cut a regular pentagon into triangles by diagonals that do not cross. This can be done in $5$ ways. For five letters there are $14$ possibilities, and for a hexagon $14$. For six letters $42$, for a heptagon $42$.

But a pentagon has something that a product does not have. One can turn it. If one turns it [by a fifth of a full turn][^turn], each way goes to another one, and after five steps one has seen them all and is back at the first. What is it, then, that one can turn in a product of four letters?

[^turn]: ![turn]
  The five ways to cut a pentagon. Each arises from the one before by a fifth of a full turn.

:::write guess line
Where are the four letters in the pentagon, and where are the three multiplications? Guess in one line.
:::

## The last multiplication

How does one find all five possibilities and forget none? Look at the *last* multiplication. It cuts the product into a left factor and a right factor: after $a$, after $b$ or after $c$. Then each factor has brackets of its own, and these can be chosen independently. For $a \cdot bcd$ there are $1 \cdot 2$ possibilities, for $ab \cdot cd$ there is $1 \cdot 1$, and for $abc \cdot d$ there are $2 \cdot 1$. Together there are $5$.

Let $C_n$ be the number of possibilities with $n$ multiplications, that is, with $n + 1$ letters. A single letter needs no multiplication, so $C_0 = 1$. If there are $n + 1$ multiplications and the last one is taken away, $n$ remain. Some number $i$ of them is on the left, and $n - i$ are on the right. So

$$C_{n+1} = \sum_{i=0}^n C_i\,C_{n-i} .$$

This gives $1, 1, 2, 5, 14, 42, 132, \dots$, the *Catalan numbers*.

One can draw the last multiplication as a point, its two factors to the left and to the right below it, and go on. A single letter needs no multiplication and is not drawn. This is a *binary tree*. Such a tree is either empty, or it consists of a node, a left binary tree and a right one. So a single letter becomes the empty tree. With this definition one no longer has to look for the cut. It is what the word means.

## The same cut in a polygon

Draw a convex polygon with $n + 3$ corners so that one side lies at the bottom. In every way to cut the polygon into triangles, [the bottom side belongs to exactly one triangle][^bottom]. Its third corner is one of the other $n + 1$ corners. To the left and to the right of this triangle there remain two smaller polygons. They are cut independently of each other. One of them, or both, may be only a segment, and there nothing is to be done. If on the left there are $i + 2$ corners, then on the right there are $n - i + 2$. So these numbers obey the same rule, and they also begin with $1$.

[^bottom]: ![bottom]
  The bottom side of a heptagon and its triangle. A quadrilateral remains on the left, and another one on the right.

Now one sees more than equal numbers. The letters are the sides, except the one at the bottom. The bottom side is the finished product. Every triangle is a multiplication: it takes two sides and returns the third. So [each way to cut the polygon *is* a way to compute the product][^same].

::live comb-paths/product

[^same]: ![same]
  Brackets, trees and cut pentagons, the same thing in every row. In each pentagon the letters $a, b, c, d$ stand at the four upper sides as in the first one. The trees show only the multiplications.

:::atom comb.paths.objects | Four families with one recursion
For each $n \ge 0$ the following numbers are equal to $C_n$:

**(Trees.)** the number of binary trees with $n$ nodes,

**(Polygons.)** the number of ways to cut a convex polygon with $n + 2$ corners into triangles by diagonals that do not cross (for $n = 0$ the polygon is a segment, and the number is $1$),

**(Partitions.)** the number of partitions of $1, 2, \dots, n$ into blocks that *do not cross*: there are no $a < b < c < d$ with $a, c$ in one block and $b, d$ in another,

**(Brackets.)** the number of *balanced* sequences of $n$ opening and $n$ closing brackets: every beginning of the sequence contains at least as many opening as closing ones.
:::

In the last family the brackets stand alone, without letters. If the sequence is not empty, its first bracket opens. Look for the place where, for the first time, everything is closed again. So the sequence is $(\,u\,)\,v$ with two shorter balanced sequences $u$ and $v$, and every pair $u, v$ arises exactly once. This is the cut again. The cut of a partition is in the answer to the next question.

:::pause
For four guests at tables [there were fifteen ways](/read/dev.comb.genfun.labelled.names-change). Here there are $14$. Put the four guests on a circle, with the numbers $1, 2, 3, 4$ around it, and join those who sit together. Which one of the fifteen is missing? And how does one cut a partition that does not cross?
+++
Missing is the one with the blocks $\lbrace 1, 3 \rbrace$ and $\lbrace 2, 4 \rbrace$. Only there do two *different* blocks cross. With three guests nothing can cross, and so both sequences begin with $1, 1, 2, 5$.

For the cut look at the last number $n + 1$ and at the largest number $j$ besides it in its block. (If it is alone, let $j = 0$.) The block of $j$ and $n + 1$ contains nothing between them, because $j$ was the largest. Any other block with a number up to $j$ and one of $j + 1, \dots, n$ would cross it. So $j + 1, \dots, n$ have a partition of their own, and so have $1, \dots, j$, where $n + 1$ is only added to the block of $j$. Conversely any two such partitions that do not cross fit together. For each $j$ from $0$ to $n$ there are $C_jC_{n-j}$ of them.
:::

In each of these families there is one empty object, and every other object is cut into a pair of smaller ones. Any pair may occur, and it comes from exactly one object. Then one can translate from one family into another: cut the object, translate the two parts, and put them together again. So one gets not only equal numbers but a bijection.

:::recall guess
This was your guess. Were the letters and the multiplications where you had put them? Now turn the pentagon. What becomes of the letters?
:::

If the pentagon is turned, another side comes to lie at the bottom. The finished product takes the place of a letter, and one of the letters becomes the product. In a product one does not see that the four letters and the result all play the same part. In the polygon one does. The five ways to compute have a hidden symmetry.

::live comb-paths/product show=turn

::drills cut

## Orders are more than brackets

Three multiplications can be done in $3! = 6$ orders. Why are there only five ways to set the brackets?

:::atom comb.genfun.false-orders | A false count
*False:* for $n \ge 1$ there are $n!$ ways to put brackets into a product of $n + 1$ letters, one for each order of its $n$ multiplications.
:::

In $(ab)(cd)$ one can first compute $ab$ or first $cd$. Two orders give the same brackets. In each of the four others every multiplication needs the result of the one before, and there is only one order. So the numbers of orders that give the same brackets are $2, 1, 1, 1, 1$. They are not equal, and one cannot divide $3!$ by one common number.

And yet the orders are cut in a similar way. The last multiplication is cut off, $i$ multiplications are on the left and $n - i$ on the right. But now they have *names*, their positions in time, and one must also say [which moments belong to the left side](/read/dev.comb.genfun.labelled.names-change). So $n!$ and $C_n$ come from almost the same cut, once with names and once without:

$$\begin{aligned} (n+1)! &= \sum_{i=0}^n \binom ni\; i!\;(n-i)! , \\ C_{n+1} &= \sum_{i=0}^n C_i\,C_{n-i} . \end{aligned}$$

In the first line every summand is $n!$, and there are $n + 1$ of them. The second line is harder.

## One equation

Put the Catalan numbers into a series, $C = 1 + X + 2X^2 + 5X^3 + 14X^4 + \cdots$ A [pair of objects belongs to a product](/read/dev.comb.genfun.operations.series-multiply), here to $C \cdot C$. The one step that has been cut off gives a factor $X$. The $1$ is the empty object. So the whole recursion is one equation:

$$C = 1 + X\,C^2 .$$

It is quadratic in $C$. The usual formula would have a root, two signs and a division by $X$. It is simpler to complete the square before one divides:

$$\begin{aligned} (1 - 2XC)^2 &= 1 - 4X\,(C - XC^2) \\ &= 1 - 4X . \end{aligned}$$

So $1 - 2XC$ is a square root of $1 - 4X$. There is [only one that begins with $1$][^unique], and one can write it down.

[^unique]: If $S^2 = T^2$, then $(S - T)(S + T) = 0$. If both begin with $1$, then $S + T$ begins with $2$. So $S + T$ [has an inverse](/read/dev.comb.genfun.operations.series-multiply), and one may cancel it: $S = T$.

For a whole number $m \ge 0$ the coefficients of $(1 + X)^m$ are $\binom m0, \binom m1, \binom m2, \dots$ Now $\binom xk = \frac{x(x-1)\cdots(x-k+1)}{k!}$ also has a meaning for $x = \frac12$. And the series $\sum \binom{1/2}kX^k$ [has the square $1 + X$][^half]. Put $-4X$ for $X$, and compare with $1 - 2XC$ at the place $X^{n+1}$:

$$C_n = -\frac12\,\binom{1/2}{n+1}\,(-4)^{n+1} .$$

[^half]: For whole numbers $r, s \ge 0$ the coefficients of $(1+X)^r(1+X)^s$ say that [$\sum_i\binom ri\binom s{k-i} = \binom{r+s}k$](/atom/comb.count.vandermonde). For each $k$ both sides are polynomials in $r$ and $s$. If $s$ is a whole number, they agree for all whole numbers $r$, and so for all $r$. Now fix such an $r$ and do the same with $s$. So they are equal everywhere, also at $r = s = \frac12$. There the right side is $\binom1k$, which is $1, 1, 0, 0, \dots$

It looks unlikely that this is a whole number. But [the factors arrange themselves][^arrange]:

:::atom comb.count.catalan | The Catalan numbers
For each $n \ge 0$ the number of balanced sequences of $n$ opening and $n$ closing brackets is

$$C_n = \frac1{n+1}\binom{2n}n .$$
:::

[^arrange]: The factors of $\binom{1/2}{n+1}$ are $\frac12, -\frac12, -\frac32, \dots, -\frac{2n-1}2$, and below stands $(n+1)!$. Together with $(-4)^{n+1}$ and $-\frac12$ this gives $\frac{2^n \cdot 1 \cdot 3 \cdots (2n-1)}{(n+1)!}$. Multiply above and below by $n!$. Since $2^n\,n! = 2 \cdot 4 \cdots 2n$ is the product of the even numbers, the result is $\frac{(2n)!}{n!\,(n+1)!}$.

::drills equation

## The first mistake

A second proof does not use the recursion at all. It counts what is *wrong*.

There are $\binom{2n}n$ sequences of $n$ opening and $n$ closing brackets, if one does not ask for balance. How many of them are not balanced? In such a sequence there is a first mistake: a shortest beginning that has one closing bracket too many. In this beginning exchange the two kinds of brackets, and leave the rest as it is. Now the whole sequence has [$n + 1$ opening and $n - 1$ closing brackets][^mirror].

Every sequence with $n + 1$ opening and $n - 1$ closing brackets arises in this way exactly once. For at the end it has more opening than closing ones, so somewhere there is a shortest beginning that has one opening bracket too many. Exchange the kinds there, and one is back, for both steps use the same beginning: one kind is ahead at its end for the first time, and the exchange only changes which. So there are $\binom{2n}{n+1}$ sequences that are not balanced, and

$$C_n = \binom{2n}n - \binom{2n}{n+1} = \frac1{n+1}\binom{2n}n ,$$

because $\binom{2n}{n+1} = \frac n{n+1}\binom{2n}n$. For $n = 3$ this is $20 - 15 = 5$.

[^mirror]: ![mirror]
  An opening bracket is a step up, a closing one a step down. The path of $())(()$ reaches the height $-1$ after three steps. Up to there it is reflected in the line at this height (thin). The new path begins at $-2$.

::drills mistake

::live comb-paths/mistake

::proofs two-ways

The two proofs have only the brackets in common. The first cuts a *good* object into two good ones, and it does not care what the objects are. It works for polygons and trees without a translation, and for trees with three branches it gives an equation as well, though no longer a quadratic one. The second looks at the *bad* objects and needs a path that must pass through a certain height. For trees it is not clear what a bad tree should be. In return the same reflection also counts paths that begin and end at other heights.

And neither explains the fraction. Exactly one in $n + 1$ of all sequences is balanced. Can one put the sequences into sets of $n + 1$, with one balanced sequence in each? One can. [A third proof](/atom/comb.count.catalan.proof-by-rotation) puts one more opening bracket in front, and behind it stands [a sentence about sequences that are turned in a circle](/atom/comb.count.cycle-lemma).

:::write whole-proof proof | Polygons, from memory
For $n \ge 0$ let $P_n$ be the number of ways to cut a convex polygon with $n + 2$ corners into triangles by diagonals that do not cross, with $P_0 = 1$ for a segment. Prove that $P_{n+1} = \sum_{i=0}^n P_iP_{n-i}$. Conclude that the series $P = \sum P_nX^n$ satisfies $P = 1 + XP^2$, and that there is only one series that does.
+++ hint
Choose one side and keep it. What can you say about the triangle at this side?
+++ hint
Which terms of $P$ occur in the coefficient of $X^{n+1}$ in $XP^2$?
+++
Take a convex polygon with $n + 3$ corners, and choose one side $s$. In every cut the side $s$ belongs to exactly one triangle, since the triangles fill the polygon and only one of them can lie along $s$. Its third corner $z$ is one of the $n + 1$ corners that do not lie on $s$.

Let $i$ be the number of corners strictly between the left end of $s$ and $z$. There are $n - i$ strictly between $z$ and the right end, and $0 \le i \le n$. On the two sides of the triangle there remain convex polygons with $i + 2$ and $n - i + 2$ corners, or a segment if this number is $2$. No other diagonal of the cut crosses the triangle, so the cut consists of the triangle, a cut of the left polygon and a cut of the right one. Conversely every such pair gives a cut. For each $i$ there are $P_iP_{n-i}$ pairs. This proves the recursion.

The coefficient of $X^{n+1}$ in $XP^2$ is the coefficient of $X^n$ in $P^2$, that is, $\sum_{i=0}^n P_iP_{n-i} = P_{n+1}$. And the constant term of $1 + XP^2$ is $1 = P_0$. So $P = 1 + XP^2$.

Conversely this equation says that $P_0 = 1$ and that $P_{n+1}$ is computed from $P_0, \dots, P_n$. So there is only one solution. In particular $P = C$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To count objects, look for a last step and ask what remains without it.
- Suppose that in two families there is one empty object, and every other object is cut into a pair of smaller ones, with one step taken away. If every pair comes from exactly one object, then the two families have the same numbers, and there is a bijection.
- Draw the same thing in several ways. One picture may show a symmetry that the others hide.
- A cut into a pair becomes a square in an equation between series.
- If good objects are hard to count, look at the first place where a bad one goes wrong.
:::

## Problems

:::write handshakes proof | Handshakes
Ten people sit around a table. All of them shake hands at the same time, each with one other person, and no two pairs of arms cross. In how many ways is this possible? Find the answer for $2n$ people.
+++ hint
Look at one person. With whom can this person not shake hands?
+++
Take one person, for example the oldest. The arms of this person and of the partner divide the others into two groups, to the left and to the right. No handshake goes from one group to the other. So in each group everybody has a partner, and the number of people in it is even, say $2i$ and $2(n - i)$ if there are $2(n + 1)$ people in all. In the two groups the hands are shaken independently, without crossing. Conversely two such arrangements and the first pair fit together.

Let $H_n$ be the number of ways for $2n$ people. Then $H_{n+1} = \sum_{i=0}^n H_iH_{n-i}$, and $H_0 = 1$. This is the recursion of the Catalan numbers, and $H_n = C_n$. For ten people there are $C_5 = \frac16\binom{10}5 = 42$ ways.
:::

:::write turning proof | What the turning tells
We began with a pentagon that is turned. Let $p \ge 5$ be a prime number. Turn a regular polygon with $p$ corners, and show that $p$ divides the number $C_{p-2}$. (For $p = 5, 7, 11$ this number is $5$, $42$, $4862$.)
+++ hint
Can a cut into triangles go to itself if the polygon is turned by one step? And by two steps?
+++ hint
If a cut goes to itself under a turn by $k$ steps, then also under a turn by $2k$, $3k$, … steps. Use that $p$ is a prime.
+++
Number the corners $0, 1, \dots, p - 1$ around the polygon and calculate with them modulo $p$. A turn by one step sends each corner $j$ to $j + 1$.

*No cut goes to itself under a turn by one step.* Since $p \ge 5$, the cut contains a diagonal, say between $i$ and $j$. If the cut goes to itself, it also contains the diagonal between $i + 1$ and $j + 1$. The corners $i$ and $j$ are not neighbours. So $i, i + 1, j, j + 1$ are four different corners in this order around the polygon, and the two diagonals cross. This is impossible.

*Nor under a turn by $k$ steps with $0 < k < p$.* If a cut went to itself under this turn, it would do so under every repetition of it. Since $p$ is a prime and does not divide $k$, there is an $m$ such that $mk$ leaves the remainder $1$. Then $m$ repetitions are a turn by one step.

So for each cut the $p$ turned cuts are all different: if the turns by $a$ and by $b > a$ steps gave the same, the turn by $b - a$ steps would leave a cut as it is. If two of these sets of $p$ cuts have a cut in common, they are equal. The cuts of the polygon are therefore divided into sets of $p$, and $p$ divides their number $C_{p-2}$.

*If you know groups:* the turns form a group with $p$ elements that acts on the cuts, and an orbit has $p$ elements or one. This is the way in which [fixed points are counted modulo $p$](/read/dev.grp.actions.fixed-point-congruence.modulo-p). Here there are none.
:::

:::write orders proof | How many orders for one bracketing?
A bracketing with $n$ multiplications is given. For each multiplication $v$ let $h(v)$ be the number of multiplications inside it, itself included. For example, in $(ab)(cd)$ these numbers are $3, 1, 1$. An order is allowed if every multiplication comes after all others inside it. Show that the number of allowed orders is

$$\frac{n!}{\prod_v h(v)} .$$
+++ hint
Cut off the last multiplication. How can an order on the left and an order on the right be put together?
+++ hint
For the whole product, $h$ of the last multiplication is $n$.
+++
We use induction on $n$. For $n = 0$ there is nothing to do and one way to do it, and the empty product is $1$.

Let $n \ge 1$. The outermost multiplication must be done last. The others are $i$ multiplications in the left factor and $j$ in the right one, with $i + j = n - 1$. An allowed order of all is given by an allowed order on the left, an allowed order on the right, and the choice of those $i$ of the first $n - 1$ moments at which one works on the left. These three choices are independent. So by induction there are

$$\binom{n-1}i \cdot \frac{i!}{\prod_{\text{left}} h} \cdot \frac{j!}{\prod_{\text{right}} h} = \frac{(n-1)!}{\prod_{\text{left}} h \cdot \prod_{\text{right}} h}$$

orders. The outermost multiplication has $h = n$, and $(n-1)! = \frac{n!}n$. This is the formula.

For three multiplications it gives $\frac6{3 \cdot 1 \cdot 1} = 2$ for $(ab)(cd)$, and $\frac6{3 \cdot 2 \cdot 1} = 1$ for the others. Together these are the six orders. In general the sum of these fractions over all $C_n$ bracketings is $n!$, since every order in which one multiplies at the $n$ places between neighbouring letters belongs to exactly one bracketing.
:::
