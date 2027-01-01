---
id: dev.lin.rank.rows.thousand-rows
title: Why is the row rank the column rank?
status: draft
commission: the reading "why-row-rank-column-rank" of the inquiry "rank" in docs/proposals/levels (issue 1297)
checks: dev.lin.rank.rows.thousand-rows/checks/
mathematics: dev.lin.rank.rows.thousand-rows/mathematics.yaml
raised: 2026-12-28
mathematics-changed: no
assumes: []
---

Imagine a table of rational numbers with a thousand rows and a thousand columns, numbered from $1$. In row $i$ and column $j$ stands the number $(i + j)^2$. So the table holds a million numbers.

Somebody wants to keep as few of the columns as possible, but so that every other column can be calculated from them as a combination. How many are needed? Three are enough. Look at the formula

$$(i + j)^2 = i^2 \cdot 1 + 2i \cdot j + 1 \cdot j^2 .$$

Whatever $j$ is, the column $j$ is a combination of the three lists with the entries $i^2$, $2i$ and $1$. So all columns lie in a space of dimension at most $3$, and three well chosen columns are enough to combine all the others. The same line shows that three *rows* are enough.

:::write guess line
Now take any table of numbers, without a formula. Say that seven columns are enough to combine all the others, and six are not. Are seven rows enough too? Guess. And whatever you guess: what could force the rows to follow the columns?
:::

## How to store a table

Here the formula showed everything. It writes the table as a sum of three products, and each product has one factor that depends only on the row and one that depends only on the column. Put the first factors into a matrix $B$ with three columns, and the second ones into a matrix $C$ with three rows. Then [the table is the product $BC$][^thin]. Instead of a million numbers one stores $3 \cdot 1000 + 3 \cdot 1000 = 6000$.

[^thin]: ![thin]
  A table as the product of a tall and a low matrix.

For which tables can this be done, and how thin can the two matrices be? The *rank* of a matrix $A$ is the dimension of the image of $v \mapsto Av$, and the image is spanned by the columns. So the rank is the number of columns that one needs.

:::atom lin.rank.factorisation | The rank is the least width of a factorisation
Let $A$ be an $m$ by $n$ matrix over a field, and let $k \ge 0$. Then $A = BC$ for some matrices $B$ of size $m \times k$ and $C$ of size $k \times n$ if and only if the rank of $A$ is at most $k$. We call $k$ the *width* of the factorisation. The entry of $BC$ at the place $(i,j)$ is $\sum_{l=1}^k b_{il}c_{lj}$, so $BC$ is the sum of the $k$ products of the $l$-th column of $B$ with the $l$-th row of $C$. The rank is therefore the least number of products of a column and a row whose sum is $A$.
:::

For $k = 0$ the product is the zero matrix.

:::pause
Prove both directions. Let $A = BC$ with width $k$. Why is the rank at most $k$? And let the rank be $r$. Where do you get a $B$ with $r$ columns?
+++
The column $j$ of $BC$ is the combination of the columns of $B$ with the coefficients in the column $j$ of $C$. So all columns of $A$ lie in the span of $k$ vectors.

For the other direction let the columns of $B$ be a basis of the span of the columns of $A$. Each column of $A$ is a combination of them. Write its coefficients into the corresponding column of $C$. This gives $A = BC$ with width $r$. For a greater width fill up with zeros.
:::

For the table with the entries $(i + j)^2$ the rank is at most $3$. It is $3$, because the first three columns are independent: already in the first three rows, $(4, 9, 16)$, $(9, 16, 25)$ and $(16, 25, 36)$, [they satisfy no relation][^relation]. So [two columns are not enough][^elsewhere].

[^elsewhere]: The column $j$ is the sequence of the squares, moved by $j$ places. For the whole sequence $a_n = n^2$ one finds the rule $a_{n+3} = 3a_{n+2} - 3a_{n+1} + a_n$. There is no shorter [rule of this kind](/read/dev.comb.genfun.solutions.recurrence-knows), which adds fixed multiples of the terms before and nothing else: it would be a relation between the first three columns.

[^relation]: Let $x, y, z$ be the coefficients of a relation between the three columns. So $4x + 9y + 16z = 0$, $9x + 16y + 25z = 0$ and $16x + 25y + 36z = 0$. The differences of neighbouring lines are $5x + 7y + 9z = 0$ and $7x + 9y + 11z = 0$. The difference of these is $2x + 2y + 2z = 0$. So $x = -y - z$, then $2y + 4z = 0$, so $y = -2z$ and $x = z$. The first line gives $2z = 0$. So all three are $0$.

::drills width

## One product, read twice

Now for the rows. Look at the product $A = BC$ once more, but row by row.

:::pause
What is the row $i$ of $BC$ made of?
+++
Its entry at $j$ is $\sum_l b_{il}c_{lj}$. So [the row $i$ of $BC$][^rows] is the combination of the *rows of $C$*, with the coefficients in the row $i$ of $B$.
:::

[^rows]: ![rows]
  The shaded row of the table is made from the shaded row of $B$ and all of $C$.

If $A$ has rank $r$, we can choose the product with width $r$. Then $C$ has $r$ rows. So all rows of $A$ are combinations of $r$ rows. That is the whole idea: *a product is a statement about columns and a statement about rows at the same time.*

::live lin-rank/own-width

:::atom lin.rank.row-is-column | Row rank equals column rank
Let $A$ be an $m$ by $n$ matrix over a field $K$. The *column rank* of $A$ is the dimension of the subspace of $K^m$ spanned by its $n$ columns. This is the rank of $A$. The *row rank* is the dimension of the subspace of $K^n$ spanned by its $m$ rows. The two numbers are equal.

In other words, $A$ and its transpose $A^{\mathsf T}$ have the same rank.
:::

What we have seen so far is that the row rank is at most the column rank, for *every* matrix. Now apply this to the transpose, where rows and columns are exchanged: the column rank is at most the row rank. So they are equal.

## The rows as measurements

The proof is short, and one may still wonder. The columns live in $K^m$ and the rows in $K^n$. In general these are different spaces, and even for $m = n$ the two spans are in general different. What have the rows to do with the map $T : K^n \to K^m$, $T(v) = Av$?

A row measures. The entry $i$ of $Av$ is the row $i$ of $A$, applied to $v$. So the rows of $A$ are [functionals on $K^n$](/read/dev.lin.dual.basis.three-heights): they are the measurements that $T$ makes. And every functional $y$ on $K^m$ has the form $w \mapsto y_1w_1 + \dots + y_mw_m$. So the combination of the rows with the coefficients $y_1, \dots, y_m$ is the functional $v \mapsto y(Av)$. This is $T^*(y)$, the value of [the dual map](/read/dev.lin.dual.transpose.all-lamps-on) at $y$. So

*the rows of $A$ span the image of $T^*$.*

Now we know this image: $\operatorname{im} T^* = (\ker T)^0$. In words, the combinations of the rows are exactly the functionals that vanish on the kernel. And we know the dimension of an annihilator. So

$$\begin{aligned} \text{row rank} &= \dim\,(\ker T)^0 \\ &= n - \dim \ker T \\ &= \dim \operatorname{im} T = \text{column rank} . \end{aligned}$$

This says more than the equality. It says which functionals one can calculate from the rows: all those that vanish on what $T$ sends to $0$.

::drills both

## Three proofs side by side

There is a third way, and you know all its parts. Bring $A$ by row operations into [the reduced form](/read/dev.lin.pivot.unique.same-form). The row operations do not change the span of the rows. They do not change the relations between the columns either, since $Ax = 0$ keeps its solutions. So the column rank stays the same. In the reduced form the rows with a pivot are a basis of the span of the rows, and the columns with a pivot are a basis of the span of the columns. There are as many of the one as of the other.

What does each proof give?

- The *pivots* give a method: calculate, and count. But the equality looks like a lucky property of the final shape.
- The *product* gives the reason in one line. From $A = BC$ follows $A^{\mathsf T} = C^{\mathsf T}B^{\mathsf T}$, with the same width. So the least width does not prefer rows or columns, and the theorem is no surprise any more.
- The *measurements* say what the rows span: the image of the dual map. For every linear map $T$ between spaces of finite dimension this gives $\dim \operatorname{im} T^* = \dim \operatorname{im} T$, before anybody has written a table.

::proofs two-readings

:::write whole-proof proof | Rows against columns
Let $A$ be an $m$ by $n$ matrix over a field. Prove that the span of its rows and the span of its columns have the same dimension. Choose the proof that you like best, and do not look back.

When you have finished, say in one or two lines why you chose it.
+++ hint
If you do not know where to begin: write $A$ as a product $BC$, where the columns of $B$ are a basis of the span of the columns of $A$.
+++
Here is the proof with the product. Let $r$ be the dimension of the span of the columns, and let the columns of the $m$ by $r$ matrix $B$ be a basis of it. Each column of $A$ is a combination of the columns of $B$. Let $C$ be the $r$ by $n$ matrix whose column $j$ holds the coefficients for the column $j$ of $A$. Then $A = BC$.

The row $i$ of $A$ is the combination of the rows of $C$ with the coefficients in the row $i$ of $B$. So the rows of $A$ lie in the span of $r$ vectors, and the row rank is at most $r$.

So for every matrix the row rank is at most the column rank. The rows of $A^{\mathsf T}$ are the columns of $A$, and its columns are the rows of $A$. So the same statement for $A^{\mathsf T}$ says that the column rank of $A$ is at most the row rank. So they are equal.
:::

:::recall guess
This was your guess about seven columns and seven rows:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The rank is the least width of a product $BC$ that gives the table. A table of rank $r$ can be stored in $r(m + n)$ numbers.
- A product can be read by columns and by rows. This is why the two ranks agree.
- The rows of $A$ span the image of the dual map. These are the functionals that vanish on the kernel.
- One theorem may have several proofs. Each explains something different.
:::

## Problems

:::write crossing proof | A few rows and a few columns
Let $A$ be an $m$ by $n$ matrix over a field, of rank $r \ge 1$. Choose $r$ rows of $A$ that are independent, and $r$ columns that are independent. Let $U$ be the $r$ by $r$ matrix of [the entries where they cross][^cross].

(a) Show that $U$ is invertible.

(b) Let $R$ be the matrix of the chosen rows and $S$ the matrix of the chosen columns. Show that $A = S\,U^{-1}R$. So the whole table can be calculated from the chosen rows and columns.

(c) A table of rational numbers with four rows and four columns has rank $2$. Fill it.

$$\begin{pmatrix} 1 & 2 & 0 & 4 \\ 1 & 3 & 1 & 2 \\ 2 & 5 & ? & ? \\ 0 & 1 & ? & ? \end{pmatrix}$$
+++ hint
For (a): the chosen rows are a basis of the span of all rows. So $A = XR$ with a matrix $X$. What does this say about the chosen columns?
+++
(a) The row rank is $r$, so the chosen rows are a basis of the span of all rows. So every row of $A$ is a combination of them, and $A = XR$ with an $m$ by $r$ matrix $X$. In the chosen columns this says $S = XU$. Let $Uv = 0$. Then $Sv = XUv = 0$, and since the columns of $S$ are independent, $v = 0$. So the square matrix $U$ is injective, and it is invertible.

(b) From $S = XU$ follows $X = SU^{-1}$. So $A = XR = SU^{-1}R$.

(c) The first two rows are independent, and so are the first two columns. So every row is a combination of the first two rows, and the first two entries decide which. From $(2, 5) = a(1, 2) + b(1, 3)$ we get $a = b = 1$. So the third row is $(2, 5, 1, 6)$. From $(0, 1) = a(1, 2) + b(1, 3)$ we get $a = -1$ and $b = 1$. So the fourth row is $(0, 1, 1, -2)$.

In such a way one also tries to guess what somebody will think of a film. In the rows stand people and in the columns films, and most entries are missing. Suppose that an opinion is nearly a sum with one product for each of a few properties: how much the person cares for it, times how much of it the film has. Then the table is close to one of small rank, and well spread known entries can say much about the others.
:::

:::write two-variables proof | Functions of two variables
A function $f(x, y)$ of two real numbers is an endless table. Let us say that it has *width at most $k$* if

$$f(x, y) = g_1(x)h_1(y) + \dots + g_k(x)h_k(y)$$

for all $x$ and $y$, with some functions $g_l$ and $h_l$.

(a) Let $f$ have width at most $k$. Choose finitely many numbers $x_1, \dots, x_m$ and $y_1, \dots, y_n$. Show that the matrix with the entries $f(x_i, y_j)$ has rank at most $k$.

(b) Show that $\cos(x - y)$ has width at most $2$ and not at most $1$.

(c) Let $n \ge 1$ be a whole number. Show that $(x + y)^n$ has width at most $n + 1$ and not at most $n$.

(d) Let $\max(x, y)$ be the greater of the two numbers. Show that for no $k$ this function has width at most $k$.
+++ hint
For (c): take $x_i$ and $y_j$ from $0, 1, \dots, n$. If a combination of the columns is $0$, look at it as a polynomial in $x$.
+++ hint
For (d): take the numbers $1, 2, \dots, N$ for $x$ and for $y$, and subtract neighbouring rows.
+++
(a) The matrix is the product of the matrices with the entries $g_l(x_i)$ and $h_l(y_j)$, and this product has width $k$.

(b) We have $\cos(x - y) = \cos x \cos y + \sin x \sin y$. For $x, y \in \{0, \frac{\pi}2\}$ one gets the identity matrix with two rows, of rank $2$. So by (a) the width is not at most $1$.

(c) We have $(x + y)^n = \sum_{k=0}^n \binom nk x^k y^{n-k}$, with $n + 1$ products. Now take the numbers $0, 1, \dots, n$ for $x$ and for $y$, and suppose that numbers $a_0, \dots, a_n$ satisfy $\sum_j a_j(x + j)^n = 0$ for all these $n + 1$ values of $x$. The left side is a polynomial in $x$ of degree at most $n$ with $n + 1$ zeros, so it is $0$ as a polynomial. Its coefficient at $x^k$ is $\binom nk \sum_j a_j\,j^{n-k}$. So $\sum_j a_j\,j^m = 0$ for $m = 0, \dots, n$, with $0^0 = 1$. So $\sum_j a_j\,p(j) = 0$ for every polynomial $p$ of degree at most $n$. For each $i$ there is such a polynomial with $p(i) = 1$ and $p(j) = 0$ for the other $j$, a multiple of the product of all $x - j$ with $j \ne i$. So $a_i = 0$. So the matrix has $n + 1$ independent columns, and by (a) the width is not at most $n$.

(d) Take $1, \dots, N$ for $x$ and $y$. In the matrix with the entries $\max(i, j)$ subtract row $i$ from row $i + 1$. The difference is $1$ at the places $j \le i$ and $0$ at the others. For $i = 1, \dots, N - 1$ these differences are independent, since each reaches one place further than the one before. They lie in the span of the rows, so the rank is at least $N - 1$. If the width were at most $k$, then by (a) $N - 1 \le k$ for every $N$, and this is impossible.

What cannot be written with finitely many products can sometimes be written with infinitely many, or approximated by a few. This is the beginning of a large chapter of analysis.
:::

[^cross]: ![cross]
  Two rows and two columns of a table. The places where they cross are the matrix $U$.
