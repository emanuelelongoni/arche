---
id: dev.lin.rank.minors.root-in-the-answer
title: How does the rank show without any choice?
status: draft
commission: the reading "how-rank-seen-without-choosing" of the inquiry "rank" in docs/proposals/levels (issue 1297)
checks: dev.lin.rank.minors.root-in-the-answer/checks/
mathematics: dev.lin.rank.minors.root-in-the-answer/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Two equations with four unknowns are given:

$$x + y - z = 0 , \qquad z + w - 3y = 0 .$$

Somebody has found a solution: $x = \sqrt2$, $y = 1$, $z = 1 + \sqrt2$, $w = 2 - \sqrt2$. You can check it. But the coefficients of the equations are plain integers. Why should one need $\sqrt2$?

:::write guess line
Suppose that there are many more equations of this kind, with integers as coefficients, and all you know is that these four numbers satisfy every one of them. Does it follow that there is a solution with fractions, in which not all four numbers are $0$? And what if $\pi$ stood there in place of $\sqrt2$?
:::

## Take the root apart

Sort each number into a part with $\sqrt2$ and a part without:

$$\begin{aligned} &(\sqrt2,\; 1,\; 1 + \sqrt2,\; 2 - \sqrt2) \\ &\quad = (0, 1, 1, 2) + \sqrt2\,(1, 0, 1, -1) . \end{aligned}$$

:::pause
Let $v = a + \sqrt2\,b$ be a solution of $Av = 0$, where $A$, $a$ and $b$ have rational entries. What are $Aa$ and $Ab$?
+++
$Aa + \sqrt2\,Ab = 0$, and $Aa$ and $Ab$ have rational entries. If an entry of $Ab$ were not $0$, one could solve for $\sqrt2$ and get a fraction. But $\sqrt2$ is irrational. So $Ab = 0$, and then $Aa = 0$ too.
:::

So the one solution contained two, $(0, 1, 1, 2)$ and $(1, 0, 1, -1)$, both with integers. If $v \ne 0$, at least one of $a$ and $b$ is not $0$.

We have used only that $\sqrt2$ is irrational. So it works for $a + \pi b$ in the same way. But what if somebody finds a solution with $\pi$ and $\pi^2$ and $\sqrt[3]{5}$ and other real numbers, and nobody knows how these numbers hang together?

## Elimination stays at home

Forget the solution, and look at the equations. Whether there is a nonzero solution depends on one number: the space of solutions has the dimension [$n - r$][^rank], where $n$ is the number of unknowns and $r$ is the rank. So let us ask how the *rank* is found.

[^rank]: This was found in [What does equal dimension buy?](/read/dev.lin.dimension.equal.two-for-one)

One can find it by elimination. One adds multiples of rows to other rows, exchanges rows, and multiplies rows by numbers other than $0$. One goes on until each row that is not $0$ begins with a $1$, in a column where all other rows have $0$. Then one counts the rows that are not $0$.

:::pause
The matrix $A$ has rational entries. First somebody does the elimination with rational numbers. Then somebody else does it with real numbers. What is different?
+++
The steps may be different, but the rank is not. The rank over the real numbers does not depend on the steps, so the second person may as well copy the first. The steps are allowed for real numbers too, and they lead to the same final matrix. Its nonzero rows are independent over both fields, because each begins with a $1$ in a column where the others have $0$. So both count the same rank.
:::

:::atom lin.rank.extension-field | The rank does not change in a larger field
Let $K$ be a subfield of a field $L$, and let $A$ be an $m$ by $n$ matrix with entries in $K$. The rank of $A$ over $K$ equals its rank over $L$.

In particular, if $Av = 0$ has a nonzero solution in $L^n$, it has one in $K^n$.
:::

For the solutions over $K$ and those over $L$ form spaces of the same dimension $n - r$, one over $K$ and one over $L$. If the second is not $0$, then $n > r$, and the first is not $0$ either.

*The larger field can bring new solutions, but no new reason for solutions.*

::drills field

## Marks in the matrix

Elimination needs choices: which row first, which multiples? The rank does not depend on them. Can one see it in the matrix itself, without changing the matrix?

For a square matrix a determinant tells whether [the rank is full][^full]. So let us look for squares inside $A$. Choose $k$ of its rows and $k$ of its columns. The entries where they cross form a [square part of size $k$][^part].

[^full]: A square matrix over a field can be inverted exactly if its determinant is not $0$. See [What does a determinant say where one cannot divide?](/read/dev.lin.det.division.one-in-five)

[^part]: ![part]
  Two rows and two columns are chosen. The four entries where they cross (large dots) form a square part.

:::atom lin.rank.minors | The rank found from determinants
Let $A$ be an $m$ by $n$ matrix over a field, of rank $r$, and let $k \ge 0$. There is a square part of size $k$ in $A$ with a determinant other than $0$ if and only if $k \le r$. (The empty part has the determinant $1$.)
:::

*The rank is the size of the largest square part with a determinant other than $0$.* All square parts are looked at, so nothing depends on a choice.

:::pause
Let a square part of size $k$ have a determinant other than $0$. Why is $k \le r$?
+++
The $k$ columns of the part are independent. If the full columns $a_j$ of $A$ in these places had a relation $\sum c_j a_j = 0$ with some $c_j \ne 0$, the same relation would hold for the shortened columns. So the full columns are independent, and $A$ has $k$ independent columns.
:::

For the converse one has to find a part, and here one needs a theorem.

:::pause
Let $k \le r$. Choose $k$ independent columns of $A$. They form a matrix $A'$ with $m$ rows. How do you go on?
+++
$A'$ has the rank $k$. By [the theorem that rows and columns have the same rank](/read/dev.lin.rank.rows.thousand-rows), $k$ of its rows are independent. Keep only these. This is a square part of $A$ with $k$ independent rows. So it can be inverted, and its determinant is not $0$.
:::

For example, let

$$A = \begin{pmatrix} 1 & 2 & 3 \\ 2 & 4 & 6 \\ 1 & 1 & 1 \end{pmatrix} .$$

The second row is twice the first. So the determinant is $0$, and the rank is at most $2$. The part from the first two rows and the first two columns has the determinant $4 - 4 = 0$. This alone says nothing. But the rows $1, 3$ and the columns $1, 2$ give $1 - 2 = -1$. So the rank is $2$.

::live lin-rank/own-parts

Now look at the theorem about larger fields again. The determinants of the parts are calculated from the entries. They are the same elements, whether one thinks of them in $K$ or in $L$, and $0$ is $0$. So the rank is the same. *This is the whole second proof.*

::proofs two-proofs

::drills parts

## Rank as equations

The theorem turns "the rank is at most $s$" into equations for the entries: all square parts of size $s + 1$ have the determinant $0$. For $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ and $s = 1$ this is the one equation $ad = bc$. So the matrices of small rank form a shape in the space of all matrices, and one can do geometry with them.

:::pause
For which real numbers $t$ does the matrix $\begin{pmatrix} 1 & t \\ t & 1 \end{pmatrix}$ have the rank $1$? What happens to the rank if $t$ is changed a little?
+++
The determinant is $1 - t^2$. So the rank is $1$ for $t = 1$ and $t = -1$, and $2$ for all other $t$. If $t$ moves away from $1$ or $-1$ by a small amount, the rank jumps up to $2$. If $t$ is not $\pm1$, a small enough change does nothing.
:::

In general, a small enough change never makes the rank smaller. Let $A$ be a real matrix of rank $r$. One of its parts of size $r$ has a determinant other than $0$. If the entries are changed by small enough amounts, this determinant stays [different from $0$][^near]. So the rank can jump up, but not down. *How small the change must be depends on the matrix.* The matrix $\begin{pmatrix} 1 & 2 \\ 2 & 4.01 \end{pmatrix}$ has rank $2$, and a change of $0.01$ is already enough to make it $1$.

[^near]: A determinant is made of its entries by adding and multiplying. So it is a continuous function of them. Where it is not $0$, it stays different from $0$ for all nearby entries.

::drills shape

:::write whole-proof proof | Two fields and one rank
(a) Let $A$ be a matrix over a field, and let the part with the rows $i_1, \dots, i_k$ and the columns $j_1, \dots, j_k$ have a determinant other than $0$. Prove that $A$ has $k$ independent columns.

(b) Prove the converse, as in the text: if $A$ has $k$ independent columns, it has a square part of size $k$ with a determinant other than $0$. You may use that the row rank is the column rank.

(c) Let $A$ have rational entries, and let $Av = 0$ for some real $v \ne 0$. Prove that $Aw = 0$ for some rational $w \ne 0$.
+++ hint
(c) Which determinants decide about the rank? Are they different for the two fields?
+++
(a) The determinant is not $0$, so the $k$ shortened columns are independent. A relation between the full columns $a_{j_1}, \dots, a_{j_k}$ holds in each row, also in the rows $i_1, \dots, i_k$. So it is a relation between the shortened columns, and all its coefficients are $0$. So the full columns are independent.

(b) Let $A'$ consist of the $k$ independent columns. Its rank is $k$, so $k$ of its rows are independent. The part with these rows is square, with independent rows. So it can be inverted, and its determinant is not $0$.

(c) By (a) and (b) the rank is the largest $k$ for which some square part of size $k$ has a determinant other than $0$. These determinants are the same numbers for both fields. So $A$ has the same rank $r$ over $\mathbb{Q}$ and over $\mathbb{R}$. As $v \ne 0$, the real solutions have a dimension $n - r > 0$. So the rational solutions have the dimension $n - r > 0$ too, and one of them is not $0$.
:::

:::recall guess
This was your guess about the solution with $\sqrt2$:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Elimination can be done without leaving the field of the entries. So the rank is the same in a larger field, and a system $Av = 0$ that has a nonzero solution there has one in the small field too.
- The rank is the size of the largest square part with a determinant other than $0$. One such part of size $k$ proves that the rank is at least $k$. One part of size $k$ with the determinant $0$ does not prove that it is less than $k$. For this *all* parts of size $k$ must have the determinant $0$.
- "Rank at most $s$" is a system of equations for the entries. For each real matrix, small enough changes never make the rank smaller. They may make it larger.
:::

## Problems

:::write thirteen-weights proof | Thirteen weights
Thirteen weights have a strange property: whichever one of them is taken away, the other twelve can be divided into two groups of six that balance. Show that all thirteen weights are equal.

(a) First let all weights be integers. (For the proof allow $0$ and negative numbers too.) Show that they are all even or all odd. Then subtract the smallest one from all, and go on.

(b) Let the weights be rational.

(c) Let the weights be any real numbers. For each weight that is taken away write down one linear equation. What is the rank of this system over $\mathbb{Q}$? And over $\mathbb{R}$?
+++ hint
(a) If the weight $w_i$ is taken away, the sum of the others is even. If all weights are even, divide them by $2$. How often can one do this? (c) By (b) you know all rational solutions.
+++
(a) Let $S$ be the sum of all weights. If $w_i$ is taken away, the rest is twice the weight of one group. So $S - w_i$ is even for each $i$, and all $w_i$ are even or all are odd.

If one subtracts the same number from all weights, the property remains, since the groups are equally large. So let the smallest weight be $0$. Then all weights are even. Divide them by $2$. They are integers with the same property, and the smallest is still $0$. So they are even again, and so on. So each weight is divisible by $2, 4, 8, \dots$, and this holds only for $0$. All weights are $0$, and before the subtraction they were all equal.

(b) Multiply all weights by a common denominator. This gives integers with the same property. By (a) they are equal, and so were the weights.

(c) For each $i$ choose two groups that balance. This gives an equation for $w = (w_1, \dots, w_{13})$ with coefficients $1$, $-1$, and $0$ at the place $i$. The thirteen equations form a system $Aw = 0$ with rational coefficients. The rational solutions have the property, so by (b) they are multiples of $(1, 1, \dots, 1)$. And $(1, 1, \dots, 1)$ is a solution, because the two groups are equally large. This space has dimension $1$. So the rank over $\mathbb{Q}$ is $12$. Then it is $12$ over $\mathbb{R}$ too, and the real solutions form a space of dimension $1$. It contains $(1, 1, \dots, 1)$. So all real solutions have equal weights.
:::

:::write three-lines proof | Three lines
Three lines in the real plane are given by the equations $a_ix + b_iy = c_i$ for $i = 1, 2, 3$, where $(a_i, b_i) \ne (0, 0)$. Equal lines count as parallel. Let $D$ be the determinant of the matrix with the rows $(a_i, b_i, c_i)$.

(a) Show that $D = 0$ if the lines have a common point, and also if they are parallel.

(b) Show the converse: if $D = 0$, then the three lines have a common point, or they are all parallel.

(c) So $D = 0$ means: the lines have a common point, or they are parallel. Can you make one statement of the two, if you allow points of a new kind?
+++ hint
(b) Which column does the matrix send to $0$? Look at its last entry.
+++
(a) If $(x, y)$ is a common point, the matrix sends the column $(x, y, -1)$ to $0$, and this column is not $0$. If the lines are parallel, all $(a_i, b_i)$ are multiples of one pair. So the first two columns of the matrix are dependent. In both cases $D = 0$.

(b) $D = 0$, so some column $(x, y, z) \ne 0$ is sent to $0$. If $z \ne 0$, multiply it by $-\frac1z$, so that the last entry becomes $-1$. Then the first two are the coordinates of a common point. If $z = 0$, then $(x, y) \ne 0$ and $a_ix + b_iy = 0$ for all $i$. So the vector $(x, y)$ has the direction of all three lines, and they are parallel.

(c) The columns $(x, y, z) \ne 0$ with $z = 0$ belong to directions, and those with $z \ne 0$ to points. If one counts a direction as a point too, "infinitely far away", then parallel lines meet there. So one can say: $D = 0$ exactly if the three lines have a common point, near or far. In projective geometry this is made precise.
:::
