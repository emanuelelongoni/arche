---
id: dev.lin.nearest.best.three-points
title: Which solution is best when none exists?
status: draft
commission: the reading "which-solution-best-when-none" of the inquiry "nearest" in docs/proposals/levels (issue 1297)
checks: dev.lin.nearest.best.three-points/checks/
mathematics: dev.lin.nearest.best.three-points/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody measures three points: $(0, 0)$, $(1, 1)$ and $(2, 1)$. They should lie on a line $y = c + dx$, but they do not. So the three equations

$$c = 0, \qquad c + d = 1, \qquad c + 2d = 1$$

have no solution. Which line should one draw?

One could leave out a point, and draw the line through the other two. There are three such lines. At one point such a line is wrong by $1$, by $1$, or by $\frac12$. The third one, $y = \frac12x$, looks good. The error at a point is its height minus the height of the line. Can one make the sum of the squares of the three errors still smaller?

:::write guess line | Draw your line
Draw the three points and the line that you think is best. Through how many of the three points does it go?
:::

## One vector instead of three points

Write the equations as $Ax = b$, where $x$ is the column with the entries $c$ and $d$, and

$$A = \begin{pmatrix} 1 & 0 \\ 1 & 1 \\ 1 & 2 \end{pmatrix}, \qquad b = \begin{pmatrix} 0 \\ 1 \\ 1 \end{pmatrix} .$$

The three errors are the entries of $b - Ax$, and the sum of their squares is $\|b - Ax\|^2$. Now let $x$ run through all columns. Then $Ax$ runs through the image of $A$, a plane in $\mathbb{R}^3$. That there is no solution means only that $b$ does not lie in this plane.

:::pause
For which $x$ is $\|b - Ax\|$ least? Which right angles does this give? Find $c$ and $d$.
+++
$Ax$ must be the [point of the plane that is nearest to $b$][^nearest]. So $b - Ax$ must be perpendicular to both columns of $A$. This gives two equations, one for each column:

$$3c + 3d = 2, \qquad 3c + 5d = 3 .$$

So $d = \frac12$ and $c = \frac16$. The best line is [$y = \frac16 + \frac12x$][^line].
:::

[^nearest]: A point $p$ of a subspace $U$ is nearest to $b$ exactly if $b - p$ is perpendicular to $U$. See [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

[^line]: ![line]
  The best line goes through none of the points. The three errors, dashed, are $-\frac16$, $\frac13$ and $-\frac16$.

The sum of the squares is $\frac16$. For $y = \frac12x$ it is $\frac14$. *The best line may miss every point.*

The errors form [a vector that is perpendicular to both columns][^errors]. For the first column this says that the errors add up to $0$.

[^errors]: ![errors]
  The plane is the image of $A$. The errors are the entries of the vector from $Ax$ up to $b$.

## Equations that always have a solution

Let $A$ be any matrix over $\mathbb{R}$ or $\mathbb{C}$, and let $A^*$ be $A$, transposed and with all entries conjugated. (Over $\mathbb{R}$ this is $A^{\mathsf T}$.) The entries of $A^*v$ are the products of $v$ with the columns of $A$. So $v$ is perpendicular to all columns of $A$ exactly if $A^*v = 0$. For $v = b - Ax$ this is the equation $A^*Ax = A^*b$. Its rows are called the *normal equations*. ("Normal" is also a word for perpendicular.) To look for the least sum of squares is called the *method of least squares*.

:::atom lin.svd.least-squares | Least squares and the normal equations
Let $A$ be an $m$ by $n$ matrix over $\mathbb{R}$ or $\mathbb{C}$, and let $b$ be a column of length $m$. For a column $x$ of length $n$ the following are equivalent.

(a) $\|Ax - b\| \le \|Ay - b\|$ for every $y$.

(b) $A^*Ax = A^*b$.

Such an $x$ always exists, whether or not $Ax = b$ has a solution. The vector $Ax$ is the same for all of them.
:::

*An equation without a solution is replaced by one that always has a solution.* And if $Ax = b$ can be solved, the best $x$ are exactly its solutions, for then the least error is $0$.

Why squares? The sum of the squares is the product of the vector of errors with itself. So one can use right angles, and the best $x$ is found by linear equations. But this is a choice. If one adds up the errors themselves, without signs, then $y = \frac12x$ is better: it gives $\frac12$, and our line gives $\frac23$.

::drills equations

::live lin-nearest/own-points

## When many are best

The best point $Ax$ is unique. Is $x$ unique too?

:::pause
Let $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $b = \begin{pmatrix} 1 \\ 3 \end{pmatrix}$. Find all best $x$. Which of them is the shortest?
+++
The image of $A$ is the line of $(1, 1)$, and its point nearest to $b$ is $(2, 2)$. So all $x$ with $x_1 + x_2 = 2$ are best. They form a line, and the shortest one is perpendicular to the direction $(1, -1)$ of this line: it is $(1, 1)$.
:::

If $x$ is one best column, all others are $x + h$ with $Ah = 0$. So there is only one exactly if the columns of $A$ are independent. If not, one takes the shortest. It is the one that is perpendicular to the kernel of $A$. (Take away from any best $x$ its shadow on the kernel. What is left is still best, and by Pythagoras all others are longer.) So each $b$ gets one definite answer, and this answer is again given by a matrix.

::live lin-nearest/own-points show=many

:::atom lin.svd.pseudo-inverse | The pseudo-inverse
Let $A$ be an $m$ by $n$ matrix over $\mathbb{R}$ or $\mathbb{C}$. There is exactly one $n$ by $m$ matrix $X$ with

$$\begin{aligned} AXA &= A, & XAX &= X, \\ (AX)^* &= AX, & (XA)^* &= XA . \end{aligned}$$

It is written $A^+$. If $A$ is invertible, $A^+ = A^{-1}$. For every column $b$, $x = A^+b$ is the shortest of all $x$ for which $\|Ax - b\|$ is least.
:::

:::aloud
$A^+$ | A plus
$(AX)^*$ | A X, star
:::

What do the four equations say? Let $W$ be the image of $A$ and $N$ its kernel. By the first two, $AX$ and $XA$ do not change if they are applied twice. By the last two [they are orthogonal projections][^shadows]. The image of $AX$ lies in $W$, and it is all of $W$, because $A = (AX)A$. And $XA$ has the kernel $N$, because $XAv = 0$ gives $Av = AXAv = 0$. So $AX$ is the projection onto $W$, and $XA$ is the one onto $N^\perp$, the space of all vectors perpendicular to $N$.

[^shadows]: An operator with $P^2 = P$ and $\langle Pv, w \rangle = \langle v, Pw \rangle$ sends each vector to the nearest point of its image. For a matrix the last condition says $P^* = P$.

And how does one find $X$? Let $P$ and $Q$ be the orthogonal projections onto $W$ and onto $N^\perp$. We have them before we know $X$. $A$ is injective on $N^\perp$, for only $0$ lies both in $N$ and in $N^\perp$. And $x - Qx$ lies in $N$, so $Ax = AQx$. So $A$ maps $N^\perp$ *onto* $W$. *So between $N^\perp$ and $W$ one can go back.* For $b$ take its shadow $Pb$ in $W$, and then go back to $N^\perp$. Both steps are linear, so together they are given by a matrix $X$.

::proofs go-back

That there is only one such $X$ needs a second argument. Let $X$ and $Y$ both satisfy the four equations. Then $AX = P = AY$ and $XA = Q = YA$. So $X = XAX = XAY = YAY = Y$.

::drills undo

:::write whole-proof proof | The best solution
Let $A$ be an $m$ by $n$ matrix over $\mathbb{R}$, and $b$ a column of length $m$. Prove without looking back:

(a) If $A^{\mathsf T}(Ax - b) = 0$, then $\|Ax - b\| \le \|Ay - b\|$ for every $y$.

(b) There is an $x$ with $A^{\mathsf T}Ax = A^{\mathsf T}b$. (You may use that each vector has a nearest point in a subspace of $\mathbb{R}^m$, and that the difference is perpendicular to the subspace.)

(c) If $x$ and $y$ are both best, then $Ax = Ay$.
+++ hint
(a) $Ay - b = (Ax - b) + A(y - x)$.
+++
(a) The product of $Ax - b$ with $Az$ is $(Az)^{\mathsf T}(Ax - b) = z^{\mathsf T}A^{\mathsf T}(Ax - b) = 0$, for every $z$. In $Ay - b = (Ax - b) + A(y - x)$ the two parts are perpendicular. By Pythagoras $\|Ay - b\|^2 = \|Ax - b\|^2 + \|A(y - x)\|^2$, and this is at least $\|Ax - b\|^2$.

(b) Let $p$ be the nearest point to $b$ in the image of $A$. Then $p = Ax$ for some $x$, and $b - Ax$ is perpendicular to the image, so in particular to each column of $A$. This says $A^{\mathsf T}(b - Ax) = 0$.

(c) Let $x_0$ be a solution of the equation in (b). For each $y$ we have $\|Ay - b\|^2 = \|Ax_0 - b\|^2 + \|A(y - x_0)\|^2$, by the calculation in (a). So $y$ is best only if $A(y - x_0) = 0$, that is, $Ay = Ax_0$. So all best columns give the same vector.
:::

:::recall guess
This was the line that you drew:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $Ax$ runs through the image of $A$. So the best $x$ are those for which $Ax$ is the nearest point to $b$ in the image.
- The test is a right angle: $A^*(Ax - b) = 0$. This equation always has a solution.
- The point $Ax$ is unique. The column $x$ is unique exactly if the columns of $A$ are independent.
- The matrix $A^+$ gives the shortest best $x$ for each $b$. It projects onto the image of $A$, and then goes back to the space perpendicular to the kernel.
:::

## Problems

:::write line-through-centre proof | The line of the best fit
Let $(x_1, y_1), \dots, (x_n, y_n)$ be points of the real plane, and let $\bar x$ and $\bar y$ be the averages of the $x_i$ and of the $y_i$. A line $y = c + dx$ is best if the sum of all $(y_i - c - dx_i)^2$ is least.

(a) Show that each best line goes through the point $(\bar x, \bar y)$.

(b) Suppose that the $x_i$ are not all equal. Show that there is only one best line, and that its slope is
$$d = \frac{\sum (x_i - \bar x)(y_i - \bar y)}{\sum (x_i - \bar x)^2} .$$

(c) What happens if all $x_i$ are equal?

(d) Suppose that the $y_i$ are not all equal either. Now measure the errors in the direction of the other axis: find the line $x = c' + d'y$ for which the sum of all $(x_i - c' - d'y_i)^2$ is least. Is it the same line? Try the three points $(0, 0)$, $(1, 1)$, $(2, 1)$.
+++ hint
(a) What does it mean that the errors are perpendicular to the column of ones? (b) Move the origin to $(\bar x, \bar y)$.
+++
(a) The first column of $A$ consists of ones. The errors are perpendicular to it, so $\sum (y_i - c - dx_i) = 0$. Divided by $n$ this is $\bar y = c + d\bar x$.

(b) Put $x_i' = x_i - \bar x$ and $y_i' = y_i - \bar y$. By (a) the errors are $y_i' - dx_i'$. Let $x'$ and $y'$ be the columns of these numbers. Then $dx'$ must be as near as possible to $y'$. So it is the shadow of $y'$ on the line of $x' \ne 0$. So $d = \frac{\langle y', x' \rangle}{\langle x', x' \rangle}$, and $c = \bar y - d\bar x$.

(c) Then $x' = 0$, and each $d$ is as good as any other. All lines through $(\bar x, \bar y)$ that are not vertical are best.

(d) In general it is another line. For the three points the averages are $1$ and $\frac23$, and the products are $\sum x_i'y_i' = 1$, $\sum x_i'^2 = 2$, $\sum y_i'^2 = \frac23$. So $d = \frac12$, but $d' = \frac32$. The second line has the slope $\frac23$ in the picture, not $\frac12$. *Which line is best depends on which numbers one takes to be wrong.*
:::

:::write ranking-teams proof | How strong are the teams?
Three teams have played. $A$ has beaten $B$ by $3$ goals, $B$ has beaten $C$ by $2$, and $C$ has beaten $A$ by $1$. One would like to give each team a number, its strength, so that each result is the strength of the winner minus the strength of the loser.

(a) Show that this is impossible.

(b) Find strengths with the sum $0$ for which the sum of the squares of the three errors is least.

(c) Now let $n$ teams play, each against each other once. Let $s_i$ be the sum of all results of the team $i$, where goals by which it has lost count negatively. Show that $x_i = \frac{s_i}{n}$ are best strengths, and that all others arise from these by adding one number to all of them.
+++ hint
(b) The three errors must be perpendicular to three columns. What does this say about them? (c) What is the column of the matrix that belongs to the team $i$?
+++
(a) The differences $x_A - x_B$, $x_B - x_C$ and $x_C - x_A$ have the sum $0$. But $3 + 2 + 1 = 6$.

(b) The errors are $e_1 = 3 - (x_A - x_B)$, $e_2 = 2 - (x_B - x_C)$ and $e_3 = 1 - (x_C - x_A)$. The column that belongs to the team $A$ is $(1, 0, -1)$, so $e_1 = e_3$, and in the same way $e_2 = e_1$. Their sum is $6$, so each is $2$. So $x_A - x_B = 1$ and $x_B - x_C = 0$. With the sum $0$ this gives $x_A = \frac23$ and $x_B = x_C = -\frac13$. *The contradiction is shared equally among the three games.*

(c) Write each game once, as the team $i$ against $j$ with the result $r_{ij}$, and put $r_{ji} = -r_{ij}$. The column of the team $i$ has an entry $\pm 1$ for each of its games. That the errors are perpendicular to it says
$$\sum_{j \ne i} \bigl(r_{ij} - (x_i - x_j)\bigr) = 0 .$$
This is the equation $n x_i - \sum_j x_j = s_i$, where $j$ runs through all teams.
The $s_i$ add up to $0$, because each result is counted once with each sign. So $x_i = \frac{s_i}n$ satisfies all equations. All best strengths give the same differences $x_i - x_j$. So two best lists differ by one number that is added everywhere. And if one adds a number everywhere, no difference changes, so the list stays best.
:::

:::write rules-for-undoing proof | Which rules does the way back keep?
(a) Let the columns of $A$ be independent. Show that $A^+ = (A^*A)^{-1}A^*$. What is $A^+$ if $A$ is a single column $a \ne 0$?

(b) Show that $(A^+)^+ = A$ and $(A^*)^+ = (A^+)^*$.

(c) For invertible matrices $(AB)^{-1} = B^{-1}A^{-1}$. Find matrices with $(AB)^+ \ne B^+A^+$.

(d) Show that $A^+ = A^*$ exactly if $AA^*A = A$. What does such a matrix do to lengths?
+++ hint
Use that only one matrix satisfies the four equations. (c) A row times a column is enough.
+++
(a) As the columns are independent, $A^*A$ is invertible: if $A^*Ax = 0$, then $\|Ax\|^2 = x^*A^*Ax = 0$, so $Ax = 0$ and $x = 0$. Put $X = (A^*A)^{-1}A^*$. Then $XA = I$. So $AXA = A$, $XAX = X$ and $(XA)^* = XA$. And $AX = A(A^*A)^{-1}A^*$ does not change if one transposes and conjugates it. For one column $a$ this gives $a^+ = \frac{1}{\|a\|^2}a^*$.

(b) The four equations for $X = A^+$ are the same if one exchanges $A$ and $X$. So $A$ is the matrix that belongs to $X$. If one transposes and conjugates all four equations, one gets the four equations for $A^*$ and $X^*$.

(c) Let $A = \begin{pmatrix} 1 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$. Then $AB = (1)$, and $(AB)^+ = (1)$. But $B^+ = \begin{pmatrix} \frac12 & \frac12 \end{pmatrix}$ and $A^+ = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, so $B^+A^+ = \left(\frac12\right)$.

(d) If $A^+ = A^*$, the first equation is $AA^*A = A$. Conversely let $AA^*A = A$, and put $X = A^*$. The second equation is the first one, transposed and conjugated. And $AA^*$ and $A^*A$ do not change if one transposes and conjugates them. For $x$ in $N^\perp$ we have $A^*Ax = Qx = x$, so $\|Ax\|^2 = x^*A^*Ax = \|x\|^2$. *Such a map keeps all lengths in $N^\perp$, and sends the kernel $N$ to $0$.*
:::
