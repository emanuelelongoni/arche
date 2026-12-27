---
id: dev.lin.det.clever.seventy-seven-years
title: How is a determinant computed cleverly?
status: draft
commission: the reading "how-determinant-computed-cleverly" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.clever.seventy-seven-years/checks/
mathematics: dev.lin.det.clever.seventy-seven-years/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

The determinant of a matrix of size $20$ is a sum with [one term for each permutation][^sum] of $20$ things. There are

$$20! = 2\,432\,902\,008\,176\,640\,000$$

of them. A computer that adds a thousand million terms in each second needs about $77$ years.

:::aloud
$20!$ | twenty factorial
:::

[^sum]: The sum was found in [Why are all volumes multiples of one?](/read/dev.lin.det.unique.twenty-seven-terms)

And yet every computer finds such determinants, in much less time than you need to read this sentence.

:::write guess line
How many multiplications and divisions are enough for size $20$? Guess the number of digits, and say what you would do.
:::

## Make zeros

The sum is long because a matrix can have many entries that are not $0$. In [a triangular matrix][^tri] only one term is left, the product of the diagonal. So let us make zeros, with steps that we understand:

- To add a multiple of one row to another row does not change the determinant.
- To exchange two rows changes its sign.

[^tri]: Below the diagonal, or above it, all entries are $0$. The rules for columns hold for rows too, because [a matrix and its transpose have the same determinant](/read/dev.lin.det.unique.twenty-seven-terms).

For example, subtract the first row twice from the second, and three times from the third:

$$\begin{pmatrix} 1 & 2 & 1 \\ 2 & 5 & 4 \\ 3 & 8 & 10 \end{pmatrix} \to \begin{pmatrix} 1 & 2 & 1 \\ 0 & 1 & 2 \\ 0 & 2 & 7 \end{pmatrix} .$$

Now subtract the second row twice from the third. The last row becomes $(0, 0, 3)$, and the determinant is $1 \cdot 1 \cdot 3 = 3$.

:::pause
Count for size $n$, over a field. How many multiplications and divisions make the first column $0$ below its first entry? And how many are enough altogether for $n = 20$?
+++
For each of the $n - 1$ lower rows one division gives the factor. Then the factor is multiplied with the $n - 1$ other entries of the first row. Together these are $(n - 1) + (n - 1)^2 = (n-1)n$. If the first entry is $0$, exchange two rows first, which costs nothing. And if the whole column is $0$, the determinant is $0$.

The next column has the same problem for size $n - 1$. So $19 \cdot 20 + 18 \cdot 19 + \dots + 1 \cdot 2 = 2660$ are enough, and at the end $19$ multiplications for the diagonal. This is $2679$.
:::

Not $77$ years, but less than three thousand multiplications and divisions, and fewer subtractions than that. Their number [grows like $\frac{n^3}{3}$][^growth], and not like $n!$. The sum over all permutations explains what a determinant *is*. For calculating with large matrices it is the wrong tool.

[^growth]: For $n \ge 1$ at most $\frac{(n-1)n(n+1)}{3} + (n - 1)$ multiplications and divisions.

This needs division. Over a ring one can still use every step that does not divide. And sometimes one can see a determinant without eliminating, or see what it is made of. Here are three examples.

::drills zeros

## A matrix of powers

Which polynomials $p = c_0 + c_1X + c_2X^2$ have given values at three points $x_1, x_2, x_3$? The coefficients solve the system with the matrix

$$V = \begin{pmatrix} 1 & x_1 & x_1^2 \\[3pt] 1 & x_2 & x_2^2 \\[3pt] 1 & x_3 & x_3^2 \end{pmatrix} .$$

Do not multiply out. The third column holds the values of the polynomial $X^2$ at the three points. If we add multiples of the first two columns, we get the values of $X^2 + aX + b$, and the determinant stays the same. We may choose $a$ and $b$.

:::pause
Which polynomials would you choose for the third column and for the second, to get a triangular matrix? What is $\det V$?
+++
Choose $(X - x_1)(X - x_2)$. It is $0$ at $x_1$ and at $x_2$. For the second column choose $X - x_1$. This leaves

$$\begin{pmatrix} 1 & 0 & 0 \\ 1 & x_2 - x_1 & 0 \\ 1 & x_3 - x_1 & (x_3 - x_1)(x_3 - x_2) \end{pmatrix} .$$

So $\det V = (x_2 - x_1)(x_3 - x_1)(x_3 - x_2)$. It is easiest to change the third column first, while the second still holds the values of $X$.
:::

:::atom lin.exterior.vandermonde | The determinant of a matrix of powers
Let $x_1, \dots, x_n$ be elements of a commutative ring, and let $V$ be the $n$ by $n$ matrix with the entry $x_i^{\,j-1}$ in row $i$ and column $j$. Then

$$\det V = \prod_{i<j} (x_j - x_i) .$$
:::

The same steps prove it for every $n$. You will write them down below. This is the *determinant of Vandermonde*. Over a field it is $0$ only if two of the $x_i$ are equal. So for $n$ different points the matrix can be inverted, and this means:

:::aloud
$\prod_{i<j}$ | the product over all i less than j
$x_i^{\,j-1}$ | x i, to the power j minus one
:::

*Over a field, for $n$ different points and any $n$ values, there is [exactly one polynomial][^curve] of degree less than $n$ that has these values at these points.* (The polynomial $0$ is counted among them.)

::live lin-det/own-points

[^curve]: ![curve]
  Three points, and the only polynomial of degree less than $3$ through them.

You may know this theorem. It can be proved [with a basis made for the points](/read/dev.lin.bases.basis.one-name), or [with remainders](/read/dev.ring.interpolation.crt.three-theorems). Here existence and uniqueness come together, from one number that is not $0$.

::drills powers

## A way through a larger space

Let $A$ have $m$ rows and $n$ columns, and let $B$ have $n$ rows and $m$ columns, with entries in a commutative ring $R$. Then $AB$ is square, of size $m$. It goes from $R^m$ to $R^m$, but on the way it passes through $R^n$. If $A$ and $B$ are not square, $\det A \cdot \det B$ makes no sense. What takes its place?

Take $m = 2$ and $n = 3$. Let $a_1, a_2, a_3$ be the columns of $A$, and $b_{kj}$ the entries of $B$. The first column of $AB$ is $b_{11}a_1 + b_{21}a_2 + b_{31}a_3$, and the second is $b_{12}a_1 + b_{22}a_2 + b_{32}a_3$.

:::pause
Multiply out $\det(AB)$. Which terms are $0$? Collect the terms with $a_1$ and $a_2$.
+++
The terms in which the same $a_k$ stands twice are $0$. With $a_1$ and $a_2$ there are two terms, $b_{11}b_{22}\det(a_1, a_2) + b_{21}b_{12}\det(a_2, a_1)$. Together they are $\det(a_1, a_2)\,(b_{11}b_{22} - b_{21}b_{12})$. This is a determinant of two columns of $A$, times the determinant of the two rows of $B$ with the same numbers.
:::

The pairs $1, 3$ and $2, 3$ work in the same way. In general one must [choose $m$ of the $n$ columns][^choice]. The terms with these columns differ in the order of the columns. The signs of these orders, with the entries of $B$, add up to a determinant of $B$. Then add over all choices.

[^choice]: ![choice]
  Two of five columns of $A$, and the two rows of $B$ with the same numbers. There are ten such choices.

:::atom lin.exterior.cauchy-binet | The product of two matrices that are not square
Let $A$ be an $m$ by $n$ matrix and $B$ an $n$ by $m$ matrix over a commutative ring. For a set $S$ of $m$ of the numbers $1, \dots, n$ let $A_S$ consist of the columns of $A$, and $B_S$ of the rows of $B$, with the numbers in $S$, in increasing order. Then

$$\det(AB) = \sum_S \det A_S \cdot \det B_S .$$

For $m > n$ there is no $S$, and $\det(AB) = 0$.
:::

This is the *formula of Cauchy and Binet*. For $m = n$ there is only one choice, and the formula is the product rule. For $m > n$ the way from $R^m$ to $R^m$ leads through a space that is too small, and all volumes are lost.

It has a beautiful special case. Let the rows of $A$ be two vectors $v$ and $w$ of $\mathbb{R}^3$, and $B = A^{\mathsf T}$. Then $\det(AA^{\mathsf T})$ is [the square of the area][^gram] of the parallelogram with the sides $v$ and $w$. The formula says: *this square is the sum of the squares of the areas of its three shadows*, which it casts at right angles on the three coordinate planes. For the shadow on the first plane simply forgets the third coordinate, and its area is $|\det A_S|$ with $S = \{1, 2\}$. For lengths this is the theorem of Pythagoras. For areas it is again true.

[^gram]: $\det(AA^{\mathsf T}) = |v|^2|w|^2 - (v \cdot w)^2$. If $\varphi$ is the angle between $v$ and $w$, both not $0$, this is $|v|^2|w|^2(1 - \cos^2\varphi)$, the square of side times height.

For $v = (1, 2, 2)$ and $w = (2, 0, 1)$ the shadows have the areas $4$, $3$ and $2$. And $4^2 + 3^2 + 2^2 = 29 = 9 \cdot 5 - 4^2$.

::drills larger

## In the other order

What is the determinant of the matrix of size $20$ with $2$ in each place of the diagonal and $1$ everywhere else? You can find it without paper. Try it before you read on.

Write it as $I_{20} + uu^{\mathsf T}$, where $I_{20}$ is the identity matrix of size $20$, and $u$ is the column with twenty entries $1$. The product $uu^{\mathsf T}$ has size $20$. But in the other order, $u^{\mathsf T}u$ is a single number, namely $20$.

:::atom lin.exterior.weinstein | Exchanging the order inside a determinant
Let $A$ be an $m$ by $n$ matrix and $B$ an $n$ by $m$ matrix over a commutative ring. Then

$$\det(I_m + AB) = \det(I_n + BA) .$$
:::

With $A = u$ and $B = u^{\mathsf T}$ the determinant is $1 + 20 = 21$.

The proof puts $A$ and $B$ into one matrix of size $m + n$, made of four blocks:

$$M = \begin{pmatrix} I_m & -A \\ B & I_n \end{pmatrix} .$$

:::pause
Add multiples of the first $m$ rows to the last $n$, so that $B$ becomes $0$. What is $\det M$? Now begin again with $M$, and remove $-A$ instead.
+++
Subtract $B$ times the upper rows from the lower ones. The lower left block becomes $B - B = 0$, and the lower right one $I_n + BA$. So [$\det M = \det(I_n + BA)$][^blocks].

Or add $A$ times the lower rows to the upper ones. The upper right block becomes $-A + A = 0$, and the upper left one $I_m + AB$. So $\det M = \det(I_m + AB)$.
:::

[^blocks]: If the lower left or the upper right block is $0$, the determinant is [the product of the determinants of the two blocks on the diagonal](/read/dev.lin.det.unique.twenty-seven-terms). One of them is an identity matrix here.

*To compute something in two ways gives an equation between the results.*

The example can be made more general in another way. Take any square matrix $A$ with the columns $a_1, \dots, a_n$, and add to it a column $u$ times a row $(v_1, \dots, v_n)$. The columns of the new matrix are $a_j + v_ju$. Multiply out. A term with $u$ in two places is $0$. So there remain $\det A$, and the terms with $u$ only in the place $j$, which have the factor $v_j$. These we know [from the page before][^adj].

[^adj]: The determinant of $A$ with $u$ in the place of column $j$ is [the $j$th entry of $\operatorname{adj}(A)\,u$](/read/dev.lin.det.division.one-in-five).

:::atom lin.exterior.rank-one-change | Adding a column times a row
Let $A$ be an $n$ by $n$ matrix over a commutative ring, with $n \ge 1$, and let $u$ and $v$ be columns of length $n$. Then

$$\det(A + uv^{\mathsf T}) = \det A + v^{\mathsf T}\operatorname{adj}(A)\,u .$$
:::

::drills order

:::write whole-proof proof | From powers to values
Let $K$ be a field, and let $x_1, \dots, x_n$ be different elements of $K$, $n \ge 1$. Let $V$ be the matrix with the entry $x_i^{\,j-1}$ in row $i$ and column $j$. Prove:

(a) $\det V = \prod_{i<j}(x_j - x_i)$.

(b) For all $y_1, \dots, y_n$ in $K$ there is exactly one polynomial $p$ of degree less than $n$ (or $p = 0$) with $p(x_i) = y_i$ for each $i$.
+++ hint
(a) Column $j$ holds the values of $X^{j-1}$. Which other polynomial with the same highest term is $0$ at $x_1, \dots, x_{j-1}$? In which order is it easiest to change the columns?
+++
(a) Let $p_j = (X - x_1)\cdots(X - x_{j-1})$. This is $X^{j-1}$ plus a combination of lower powers. Go from the last column to the first. In step $j$ add to column $j$ those multiples of the earlier columns that turn it into the values of $p_j$. The earlier columns are still the old ones, and the determinant does not change. At the end the entry in row $i$ and column $j$ is $p_j(x_i)$, and for $i < j$ it is $0$. So the matrix is triangular, and the determinant is the product of the entries $p_j(x_j)$. Now $p_j(x_j)$ is the product of all $x_j - x_i$ with $i < j$. Multiplied over all $j$ this gives the formula.

(b) For $p = c_0 + c_1X + \dots + c_{n-1}X^{n-1}$ and the column $c$ of its coefficients, $Vc$ is the column of the values $p(x_i)$. All factors in (a) are different from $0$, and in a field their product is not $0$. So $V$ has an inverse, and $Vc = y$ has exactly one solution $c$.
:::

:::recall guess
This was your guess about the size $20$:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The sum over permutations says what a determinant is. To calculate over a field, make zeros. About $\frac{n^3}{3}$ multiplications and divisions are enough, in place of $n!$ terms.
- In a matrix of powers one may replace $X^k$ by any polynomial that has $X^k$ as its highest term. The determinant is the product of the differences. So over a field $n$ values at $n$ different points belong to exactly one polynomial of degree less than $n$.
- The determinant of a product through a larger space is a sum over all choices of columns. Each choice gives a product of two determinants.
- $\det(I + AB) = \det(I + BA)$. Choose the order in which the matrix is small.
:::

## Problems

::problem x.lin.exterior.minimum-matrix

::problem x.lin.exterior.lagrange

:::write differences proof | A product that is divisible
Take any three integers, for example $2, 7, 11$. The product of their differences is $5 \cdot 9 \cdot 4 = 180$. It is even, and this is so for all triples.

(a) Show it. Can you do it without a determinant?

(b) For four integers show that the product of the six differences is divisible by $12$. Look for a way that would work for every number of integers.

(c) What is the largest number that divides the product of all differences for all choices of $n$ integers?
+++ hint
(b) Use the polynomials $1$, $X$, $\frac{X(X-1)}{2}$, $\frac{X(X-1)(X-2)}{6}$ in place of the powers. Their values at integers are integers. (c) Try the integers $1, 2, \dots, n$.
+++
(a) Among three integers there are two that are both even or both odd. Their difference is even.

(b) Let $W$ be the matrix with the values of $1$, $X$, $\frac{X(X-1)}{2}$ and $\frac{X(X-1)(X-2)}{6}$ at the four integers. One of two integers that follow each other is even, and one of three that follow each other is divisible by $3$. So $X(X-1)$ has even values, and those of $X(X-1)(X-2)$ are divisible by $2$ and by $3$, and so by $6$. So all entries of $W$ are integers, and $\det W$ is an integer. For integers $x \ge 3$ the entry $\frac{x(x-1)(x-2)}{6}$ is the number of ways to choose three of $x$ things.

Multiply the third column by $2$ and the fourth by $6$. Now the columns hold the values of polynomials with the highest terms $1, X, X^2, X^3$. As in the text, they can be changed into the powers without changing the determinant. So $\prod_{i<j}(x_j - x_i) = \det V = 2 \cdot 6 \cdot \det W = 12\det W$.

(c) In the same way the product is divisible by $1!\cdot 2! \cdots (n-1)!$, because [the product of $k$ integers that follow each other is divisible by $k!$][^follow]. For the integers $1, 2, \dots, n$ the product of all differences is exactly this number: the differences $j - i$ with a fixed $j$ have the product $(j-1)!$. So no larger number divides all these products.
:::

[^follow]: For integers $x \ge k$, $\frac{x(x-1)\cdots(x-k+1)}{k!}$ counts the ways to choose $k$ of $x$ things. For $0 \le x < k$ it is $0$. For negative $x$ change the sign of all factors, and read them from the other end: again $k$ integers $\ge 1$ that follow each other.
