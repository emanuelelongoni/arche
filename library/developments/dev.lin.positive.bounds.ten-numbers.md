---
id: dev.lin.positive.bounds.ten-numbers
title: How can one enclose the growth without calculating it?
status: draft
commission: the reading "how-bound-growth" of the inquiry "positive-matrices" in docs/proposals/levels (issue 3234)
mathematics: dev.lin.positive.bounds.ten-numbers/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.positive.direction.any-fraction, dev.lin.positive.zeros.three-year-beetles]
---

A savings club has ten accounts and a table with ten rows and ten columns of positive numbers. Each year the ten accounts are multiplied by this table. The treasurer says: *in the long run our money grows by at most $5$ percent a year.* As a proof they write down ten positive numbers, and nothing else.

You check it in a few minutes with a pencil.

*How can ten numbers prove something about all the years to come?*

:::write guess line | Write your guess
What would you do with the table and the ten numbers? Can ten other numbers prove that the money grows by at least $4$ percent?
:::

## One inequality for all years

Let $A$ be the table and $x$ the column of the ten numbers. You calculate $Ax$, and you see that no coordinate has grown by more than $5$ percent:
$$Ax \le 1.05\,x \qquad\text{in every coordinate.}$$

:::pause
What does this say about $A^2x$? Where do you use that $A$ has no negative entry?
+++
A matrix without negative entries keeps inequalities: from $y \le z$ follows $Ay \le Az$. So $A(Ax) \le 1.05\,Ax \le 1.05^2x$. In general *$A^kx \le 1.05^kx$ for every $k$.*
:::

But the accounts of the club are some other column $z$, and not $x$. This does not matter. All $x_i$ are positive, so there is a number $C$ with $z \le Cx$. Then $A^kz \le C\,A^kx \le C \cdot 1.05^k\,x$. So whatever the beginning is, in the long run the money does not grow faster than $1.05^k$.

*The ten numbers are a certificate.* It may have been hard to find them, but it is easy to check them, and nobody has to trust the treasurer.

In the same way $Ax \ge 1.04\,x$ with positive $x$ proves a growth of at least $4$ percent, if there is any money at the beginning. One account of $z$ may be empty at first. But all numbers in the table are positive, so after one year no account is empty. Then there is a number $c > 0$ with $Az \ge c\,x$, and so $A^{k+1}z \ge c \cdot 1.04^k\,x$.

## Every guess is a proof

Let us try it with three accounts and take the simplest guess, three equal numbers:
$$A = \begin{pmatrix}1 & 4 & 1\\ 2 & 1 & 3\\ 1 & 2 & 2\end{pmatrix}, \quad x = \begin{pmatrix}1\\1\\1\end{pmatrix} .$$
Then $Ax = (6, 6, 5)$, written as a row.
So in the long run the accounts grow by a factor between $5$ and $6$ in each step.

:::pause
Find better bounds. Which column would you try next?
+++
The column $(6, 6, 5)$, because [a matrix with positive entries turns every positive column towards its own direction](/read/dev.lin.positive.direction.any-fraction). It is sent to $(35, 33, 28)$. The ratios are $\frac{35}6 = 5.833\ldots$, $\frac{33}6 = 5.5$ and $\frac{28}5 = 5.6$. *So the growth lies between $5.5$ and $\frac{35}6 < 5.84$.* [The next step][^enclose] gives $5.571$ and $5.667$.
:::

[^enclose]: ![enclose]
  The three ratios, for four guesses one after another. The growth, 5.6208…, always lies between the least and the greatest. The guess $(1556, 1485, 1250)$ goes to $(8746, 8347, 7026)$, and this shows that the growth lies between $5.6208$ and $5.6209$.

:::atom lin.positive.collatz-wielandt | A guess encloses the growth
Let $A$ be an irreducible matrix without negative entries, with the Perron number $\rho$. For every column $x$ with positive entries
$$\min_i\frac{(Ax)_i}{x_i} \le \rho \le \max_i\frac{(Ax)_i}{x_i} ,$$
and if one of the two is an equality, then $Ax = \rho x$. (Collatz, Wielandt)
:::

So it is a game from two sides. Whoever wants to show that $\rho$ is small looks for a column with a small greatest ratio. Whoever wants to show that it is large looks for a column with a large least ratio. *Both of them can win everything, with the same column:* for the eigenvector $v$ all ratios are $\rho$.

::live lin-positive/own-guess

A frequent mistake is to think that the largest entry decides the growth, or the largest sum of a row. The sums of the rows are the ratios for the column of ones. So the largest one is a bound, and no more. Compare
$$\begin{pmatrix}1 & 1\\ 1 & 5\end{pmatrix} \quad\text{and}\quad \begin{pmatrix}1 & 1\\ 5 & 1\end{pmatrix} .$$
The sums of the rows are $2$ and $6$ in both, and the same numbers stand in both. But the first has the Perron number $3 + \sqrt5 \approx 5.24$, and the second $1 + \sqrt5 \approx 3.24$. *It counts whether the large number feeds itself.*

::drills guess

## What is a coordinate worth?

Why is the theorem true? We could repeat the argument with the powers. But there is a proof in one line, and it uses the positive *row* $u$ with $uA = \rho u$:

$$\rho = \frac{uAx}{ux} = \sum_i \frac{u_ix_i}{ux} \cdot \frac{(Ax)_i}{x_i} .$$

:::pause
Read this formula. What are the numbers $\frac{u_ix_i}{ux}$?
+++
They are positive, and their sum is $1$. So *$\rho$ is an average of the ratios, with positive weights.* An average lies between the least and the greatest value, and it is equal to one of them only if all are equal.
:::

What does the row $u$ mean? For every column $x$ the number $ux$ is multiplied by exactly $\rho$ in each step, because $u(Ax) = \rho\,ux$. The single coordinates of $x$ may be multiplied by different numbers in different steps, but this one combination is multiplied by $\rho$ from the first step on. So $u_i$ is what a unit in the coordinate $i$ is *worth for the future*.

For [the beetles](/read/dev.lin.positive.zeros.three-year-beetles) $\rho = 1$ and $u = (1, 2, 6)$. A young beetle is worth $1$. One of the second age is worth $2$, because it has already survived what half of the young ones do not survive. One in its last year is worth $6$, the number of its young ones. The total value never changes: $600$ young beetles are worth as much as $100$ old ones.

::drills worth

## What the size remembers

In [the reading on fractions](/read/dev.lin.positive.direction.any-fraction) the direction forgot the beginning, but the size did not. Now we can say what it remembers. Choose the lengths of $u$ and $v$ such that $uv = 1$, and split the beginning into two parts:
$$x = (ux)\,v + y .$$

:::pause
What is $uy$? What does this mean for $A^ky$, if $A$ is primitive?
+++
$uy = ux - (ux)(uv) = 0$. This stays so, because $uAy = \rho\,uy = 0$. The columns with $uy = 0$ form a subspace that $A$ keeps, and $v$ is not in it. So all eigenvalues of $A$ there are smaller than $\rho$ in absolute value. *So $\rho^{-k}A^ky$ tends to $0$.*
:::

:::atom lin.positive.growth | What is left of the beginning
Let $A$ be primitive, and let $u$ and $v$ be the positive row and column with $uA = \rho u$, $Av = \rho v$ and $uv = 1$. Then $\rho^{-k}A^k$ tends to the matrix $vu$. So for every column $x$ the columns $\rho^{-k}A^kx$ tend to $(ux)\,v$.
:::

*After division by $\rho^k$ only one number is left of the whole beginning, $ux$.* Everything else belongs to the matrix: the growth $\rho$ and the proportions, which are those of $v$. If the beginning is not $0$ and has no negative entries, the share of the coordinate $i$ in the whole tends to $\frac{v_i}{v_1 + \cdots + v_n}$.

:::pause
The rule $\frac pq \mapsto \frac{p + 2q}{p + q}$ has the matrix $\begin{pmatrix}1 & 2\\ 1 & 1\end{pmatrix}$. One person begins with $17, 3$, and another with $5, 12$. The first one has the larger sum. Who has the larger numbers in the end?
+++
The row is $u = (1, \sqrt2)$ up to a factor, because $(1, \sqrt2)A = (1 + \sqrt2, 2 + \sqrt2) = (1 + \sqrt2)(1, \sqrt2)$. The first beginning is worth $17 + 3\sqrt2 \approx 21.2$ and the second one $5 + 12\sqrt2 \approx 22.0$. *So the second one wins.* After two steps it has $63, 46$, and the first one has $63, 43$.
:::

## If one entry grows

Last, a question of the club: does the growth become larger if one single entry of the table is raised a little? Take the old eigenvector $v$ as a guess for the new table $B$. Then $Bv \ge Av = \rho v$, so the new growth is at least $\rho$. If it were equal to $\rho$, then $Bv = \rho v = Av$ by the case of equality. But the raised entry makes one coordinate larger.

:::atom lin.positive.monotone | A larger entry makes the growth larger
Let $A$ be irreducible without negative entries. If one or more entries are raised, the Perron number becomes strictly larger.
:::

*If every place can be reached from every other along the arrows, no improvement is lost.* The raised entry may stand in the smallest account.

::drills raise

:::write whole-proof proof | One vector, two bounds
Let $A$ be irreducible without negative entries, let $u$ be a positive row with $uA = \rho u$, and let $x$ be a positive column. Prove without looking back that $\min_i\frac{(Ax)_i}{x_i} \le \rho \le \max_i\frac{(Ax)_i}{x_i}$, and that $Ax = \rho x$ if one of them is an equality.
+++ hint
Calculate $uAx$ in two ways.
+++
Let $r_i = \frac{(Ax)_i}{x_i}$, let $m$ be the least and $M$ the greatest of them. Then
$$\rho\,ux = uAx = \sum_i u_i\,r_i\,x_i .$$
All $u_ix_i$ are positive, and their sum is $ux$. So $m\,ux \le \rho\,ux \le M\,ux$, and we can divide by $ux > 0$.

If $\rho = M$, then $\sum_i u_ix_i(M - r_i) = 0$. No term is negative, so all are $0$, and $r_i = M = \rho$ for all $i$. This is $Ax = \rho x$. For $\rho = m$ it is the same with $r_i - m$.
:::

:::recall guess
One multiplies the table by the ten numbers and looks at each coordinate. If none has grown by more than $5$ percent, this is repeated in every year, because a table without negative numbers keeps inequalities. Ten numbers of which each grows by at least $4$ percent prove the bound from below. The best ten numbers are a positive eigenvector. They prove both bounds at once, and both bounds are the growth itself. So a proof of $4$ percent from below exists exactly if the money really grows by at least $4$ percent. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A certificate can be easy to check even if it was hard to find.
- Matrices without negative entries keep inequalities. So one inequality holds for all times.
- If the matrix is primitive, the column $v$ says in which proportions the parts of the system stand in the end. The row $u$ says what each part is worth for its size.
- A bound is best if somebody can reach it from the other side as well.
:::

The two bounds even hold [for the pace of a timetable](/read/dev.lin.positive.pace.four-minutes), with differences in place of ratios.

If the growth number is less than $1$, everything dies out, and this can be good news: [then an economy can meet every demand](/read/dev.lin.positive.economy.steel-for-steel).

## Problems

:::write exact proof | What a raised entry gives
Let $A$ be irreducible with the Perron number $\rho$ and the row $u$, $uA = \rho u$. Raise the entry in row $i$ and column $j$ by $\varepsilon > 0$. Let $\rho'$ be the Perron number of the new matrix $A'$ and $v'$ its positive eigenvector.

(a) Show that $\rho' - \rho = \varepsilon\,\dfrac{u_i\,v'_j}{uv'}$ exactly.

(b) The club can raise only one entry by a small amount. Choose the lengths of $v$ and $v'$ such that $uv = uv' = 1$. Then $v'$ tends to $v$ as $\varepsilon$ tends to $0$ (you may use this). For which entries is the limit of $\frac{\rho' - \rho}\varepsilon$ greatest?
+++ hint
Calculate $uA'v'$ in two ways.
+++
(a) We have $uA'v' = \rho'\,uv'$. On the other hand $A'v' = Av' + \varepsilon v'_j e_i$, where $e_i$ is a column of the unit matrix. So $uA'v' = \rho\,uv' + \varepsilon\,u_iv'_j$. Compare, and divide by $uv' > 0$.

(b) The quotient is $u_iv'_j$, and it tends to $u_iv_j$. So choose a row $i$ with the greatest $u_i$ and a column $j$ with the greatest $v_j$. If there is only one such entry, it gives the greatest gain for all small $\varepsilon$. If there are several, the gains can still differ a little. For example, let all $n^2$ entries be equal to $a > 0$, with $n \ge 2$. Then the limit is the same for all entries. But let the sum of the $v'_l$ be $1$ now. The rows of $A'v' = \rho'v'$ add up to $\rho' = na + \varepsilon v'_j$. Every coordinate of $v'$ except $v'_i$ is $\frac a{\rho'} < \frac1n$, so $v'_i > \frac1n$. So the gain $\varepsilon v'_j$ is greater than $\frac\varepsilon n$ on the diagonal, where $j = i$, and less outside of it. For the club, whose table is positive, this says: *take from the account that has the largest share in the long run, and give to the one that is worth most for the future.* (If the table has zeros, the shares may go round for ever without a limit. Then only the entries of $u$ and $v$ count.)
:::

:::write scaling proof | Better bounds from the sums of the rows
Let $A$ be irreducible, and let $D$ be a diagonal matrix with positive entries $d_1, \ldots, d_n$.

(a) Show that $D^{-1}AD$ has the same Perron number, and that its sums of the rows are the ratios of $A$ for the column $d$.

(b) So every bound of the theorem is a bound by sums of rows, in other units. In which units are all sums of the rows equal?
+++ hint
If $Av = \rho v$, which column is kept by $D^{-1}AD$?
+++
(a) The column $D^{-1}v$ is positive, and $D^{-1}AD\,D^{-1}v = D^{-1}Av = \rho D^{-1}v$. The arrows are the same, so the matrix is irreducible, and $\rho$ is its Perron number. The entry in row $i$ and column $j$ is $\frac{a_{ij}d_j}{d_i}$. So the sum of the row $i$ is $\frac{(Ad)_i}{d_i}$.

(b) They are all equal exactly if $Ad = \rho d$. This is so if $d$ is a multiple of $v$. *These are the units in which [the largest eigenvalue was found](/read/dev.lin.positive.direction.any-fraction).*
:::

:::write root-of-square proof | Two steps at once
Let $A$ be irreducible. For a positive column $x$ let $M(x)$ be the greatest ratio of $Ax$ to $x$.

(a) Show that $M(Ax) \le M(x)$. So a step never makes the upper bound worse.

(b) Let $x$ be a positive column and $q$ a number with $A^2x \le q\,x$. Show that $\rho \le \sqrt q$.

(c) For the beetles take $x = (1, 1, 1)$. Show that $M(x) = 6$ and that three steps at once give the exact value $\rho = 1$.
+++ hint
In (b) use the row $u$, or the argument with $A^kz \le C\,q^{k/2}x$.
+++
(a) From $Ax \le M(x)\,x$ follows $A(Ax) \le M(x)\,Ax$, because $A$ keeps inequalities.

(b) Multiply by the positive row $u$: $\rho^2\,ux = uA^2x \le q\,ux$. So $\rho^2 \le q$.

(c) $Ax = \left(6, \frac12, \frac13\right)$, so $M(x) = 6$. For the beetles $A^3 = I$, so $A^3x = x$. In the same way as in (b), $\rho^3\,ux = uA^3x = ux$, and $\rho = 1$. *One single step can look very uneven. For these beetles a full round brings every column back, because $A^3 = I$.* A clock alone does not do this. The matrix with the rows $(0, 0, 1)$, $(0, 0, 2)$ and $(1, 1, 0)$ has the period $2$, and two steps take $(1, 1, 1)$ to $(2, 4, 3)$.
:::
