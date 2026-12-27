---
id: dev.lin.perturb.discs.where-to-look
title: Where must the eigenvalues lie?
status: draft
commission: the reading "where-must-eigenvalues-lie" of the inquiry "perturb" in docs/proposals/levels (issue 1651)
checks: dev.lin.perturb.discs.where-to-look/checks/
mathematics: dev.lin.perturb.discs.where-to-look/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Is this matrix invertible?

$$A = \begin{pmatrix} 10 & 2 & -3 \\ 1 & -7 & 4 \\ 2 & -3 & 6 \end{pmatrix}$$

One could calculate the determinant. But one can also just look. The numbers on the diagonal are large, and the others are small.

:::write guess line | Write your guess
What exactly must be larger than what, so that the argument is a proof?
:::

## The largest coordinate

Suppose that $A$ sends a vector $x \ne 0$ to $0$. Then every row of $A$ gives an equation. Which one shall we look at? In the first one stands $10x_1$, but $x_1$ may be tiny, and then the $10$ is of no use.

:::pause
Look at the row that belongs to a coordinate of the largest size, that is, with the largest absolute value. Say, $|x_2|$ is the largest of the three. What is wrong with $x_1 - 7x_2 + 4x_3 = 0$?
+++
It says $7x_2 = x_1 + 4x_3$. The left side has the size $7|x_2|$. The right side has at most the size $|x_1| + 4|x_3| \le 5|x_2|$. Since $x_2 \ne 0$, this cannot be.
:::

The same works in every row in which the diagonal entry is larger in size than the others together. *One need not know which coordinate is the largest. One only needs that every row is ready for it.* And a square matrix that sends only $0$ to $0$ is invertible. We call this the criterion:

:::atom lin.positive.dominant | A dominant diagonal
Let $A = (a_{ij})$ be a complex matrix with $n$ rows and $n$ columns, and let

$$|a_{ii}| > \sum_{j \ne i} |a_{ij}| \quad \text{for every } i .$$

Then $A$ is invertible.
:::

:::recall guess
This was your condition:
:::

Here the sums off the diagonal are $5$, $5$ and $5$, and the diagonal has the sizes $10$, $7$ and $6$. So $A$ is invertible.

## A disc for every row

A complex number $\lambda$ is an eigenvalue of $A$ if and only if $A - \lambda$ is not invertible, where $A - \lambda$ is short for $A - \lambda I$. This matrix has the entries of $A$ off the diagonal, and $a_{ii} - \lambda$ on it.

:::pause
Let $\lambda$ be an eigenvalue of $A$. What does the criterion say about the distance of $\lambda$ from the diagonal entries?
+++
The criterion must fail for $A - \lambda$. So for at least one $i$

$$|a_{ii} - \lambda| \le \sum_{j \ne i} |a_{ij}| .$$

This says that $\lambda$ lies in a disc around $a_{ii}$. Its radius is the sum of the sizes in the rest of the row.
:::

:::atom lin.positive.gershgorin | Gershgorin's discs
Let $A = (a_{ij})$ be a complex matrix with $n$ rows and $n$ columns, and let $r_i = \sum_{j \ne i} |a_{ij}|$. Every eigenvalue of $A$ lies in at least one of the discs

$$\{z \in \mathbb{C} : |z - a_{ii}| \le r_i\}, \quad i = 1, \dots, n .$$

The same holds with the sums over the columns in place of the rows.
:::

The columns come for free, because $A$ and $A^{\mathsf T}$ have the same eigenvalues.

In our matrix the discs have the centres $10$, $-7$ and $6$ and the radius $5$. The point $0$ lies in none of them. That was the first question. But now we know more: *every eigenvalue has a real part of at most $-2$ or of at least $1$, and none is further away from $0$ than $15$.*

::drills look

## One eigenvalue for each disc?

The theorem says that every eigenvalue is in some disc. Does each disc contain an eigenvalue? One would like to believe it.

:::pause
Take the matrix $\begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix}$. Draw its discs and find its eigenvalues.
+++
Both discs have the centre $0$. The radii are $1$ and $4$. The square of the matrix is $4$ times the identity and the trace is $0$, so the eigenvalues are $2$ and $-2$. Both lie in the large disc. The small one contains no eigenvalue.
:::

So the answer is no. The two rows are of very different sizes, although the eigenvalues are not. This is an accident of the units. Measure the coordinates in other units, $x_i = s_iy_i$ with positive numbers $s_i$. Then the map has another matrix, but the eigenvalues are the same.

:::pause
Which entry stands in place of $a_{ij}$? Choose the units in the example so that the larger one of the two radii becomes as small as possible.
+++
If $x$ goes to $x' = Ax$ and $x_i' = s_iy_i'$, then $s_iy_i' = \sum_j a_{ij}s_jy_j$. So we get the entries $a_{ij}s_j/s_i$. The diagonal does not change. In the example the two radii are $s_2/s_1$ and $4s_1/s_2$, and their product is always $4$. So the larger one is at least $2$. With $s_1 = 1$ and $s_2 = 2$ both are $2$, and [the eigenvalues lie on the border][^empty].
:::

[^empty]: ![empty]
  The discs with the radii $1$ and $4$ and the eigenvalues $2$ and $-2$. In the new units both discs have the radius $2$, the broken circle.

So for each choice of units there are $n$ discs:

$$|z - a_{ii}| \le \sum_{j \ne i} |a_{ij}|\frac{s_j}{s_i} .$$

*For each choice every eigenvalue lies in the union of the discs. So it lies in all these unions.* If one makes one $s_i$ large, the $i$-th disc shrinks, unless its radius is $0$ already, and the others may grow. As long as the others do not reach the old $i$-th disc, an eigenvalue that lay in the old disc must lie in the smaller one.

## Counting with symmetric matrices

For a real symmetric matrix all eigenvalues are real, so only the intervals matter in which the discs meet the real line. Look at

$$S = \begin{pmatrix} 10 & 1 & 0 \\ 1 & 4 & 1 \\ 0 & 1 & 0 \end{pmatrix} .$$

The intervals are $[9, 11]$, $[2, 6]$ and $[-1, 1]$, and they are disjoint. Is there one eigenvalue in each? The theorem does not say so. All three could lie in $[2, 6]$, as far as it is concerned.

But we may let the matrix grow. Let $D$ be the diagonal of $S$, and let $S_t = D + t(S - D)$ for $0 \le t \le 1$. At the beginning this is $D$, at the end it is $S$.

:::pause
Where are the eigenvalues of $S_0$? Which intervals belong to $S_t$? What could an eigenvalue do on the way from $t = 0$ to $t = 1$, and what not? You may use that [no eigenvalue moves further than the push](/read/dev.lin.perturb.sum.no-further-than-the-push): the $k$-th largest eigenvalues of two real symmetric matrices $S$ and $S'$ differ by at most the largest $|\mu|$ of an eigenvalue $\mu$ of $S' - S$.
+++
At $t = 0$ they are $10$, $4$ and $0$, one in the middle of each interval. The intervals of $S_t$ have the same centres and $t$ times the radii. So they lie in the intervals of $S$. The eigenvalue with the number $k$ moves without a jump. To leave its interval, it would have to pass through a gap, and at no time is an eigenvalue in a gap.
:::

So there is exactly one eigenvalue in each interval. The argument does not need that all intervals are apart:

*If $m$ of the intervals of a real symmetric matrix are disjoint from the others, then exactly $m$ eigenvalues lie in the union of these $m$ intervals, counted with multiplicity.* Here each row counts as one interval, even if two rows give the same one. For at $t = 0$ exactly $m$ eigenvalues lie in this union, and none can cross a gap between it and the other intervals.

::live lin-perturb/discs

::drills stretch

:::write dominant proof | The criterion, from memory
Let $A = (a_{ij})$ be a complex matrix of size $n$ with $|a_{ii}| > \sum_{j \ne i} |a_{ij}|$ for every $i$.

(a) Prove that $A$ is invertible.

(b) Conclude that each eigenvalue $\lambda$ of a complex matrix $B = (b_{ij})$ of size $n$ satisfies $|\lambda - b_{ii}| \le \sum_{j \ne i} |b_{ij}|$ for at least one $i$.
+++ hint
(a) Suppose $Ax = 0$ with $x \ne 0$. Which row do you choose? (b) Which matrix is not invertible?
+++
(a) It is enough to show that $Ax = 0$ only for $x = 0$, because $A$ is a square matrix. Let $Ax = 0$ and $x \ne 0$, and let $x_i$ be a coordinate of the largest size, so $x_i \ne 0$. The $i$-th row says $a_{ii}x_i = -\sum_{j \ne i} a_{ij}x_j$. So

$$|a_{ii}||x_i| \le \sum_{j \ne i} |a_{ij}||x_j| \le \Bigl(\sum_{j \ne i} |a_{ij}|\Bigr)|x_i| .$$

We divide by $|x_i| > 0$ and get a contradiction to the condition on the row $i$.

(b) The matrix $B - \lambda$ is not invertible. So by (a) the condition fails in at least one row: $|b_{ii} - \lambda| \le \sum_{j \ne i} |b_{ij}|$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If in every row of a square matrix the diagonal entry is larger in size than all others together, the matrix is invertible. One sees it in the row of a coordinate of the largest size.
- Applied to $A - \lambda$ this gives a disc for every row. Each eigenvalue lies in at least one of them.
- A disc may contain no eigenvalue.
- Other units change the radii but not the eigenvalues. So one has many families of discs, and all of them are right.
- For a real symmetric matrix one can count: the intervals of $m$ rows, if they are disjoint from those of the other rows, hold exactly $m$ eigenvalues together, with multiplicity.
:::

## Problems

::problem x.lin.positive.root-bound

:::write chain proof | When the rows are just too weak
For $n \ge 2$ let $T$ be the matrix with $n$ rows that has $2$ on the diagonal, $-1$ directly above and directly below it, and $0$ elsewhere.

(a) What do the discs say about the eigenvalues of $T$? Does the criterion with the rows show that $T$ is invertible?

(b) Let $Tx = 0$, and let $|x_i|$ be the largest size of a coordinate. What follows for the neighbours of $x_i$? Show that $x = 0$.

(c) Show that all eigenvalues of $T$ lie strictly between $0$ and $4$.
+++ hint
Put $x_0 = x_{n + 1} = 0$. Then every row reads $2x_i = x_{i - 1} + x_{i + 1}$. When is a sum of two numbers of the size at most $M$ of the size $2M$? For (c) look at $Tx = 4x$ in the same way.
+++
(a) The centres are $2$. The radius is $1$ in the first and the last row, and $2$ in the rows between them, if there are any. $T$ is real and symmetric, so all eigenvalues are real, and they lie between $0$ and $4$. For $n = 2$ they even lie between $1$ and $3$, and $T$ is invertible by the criterion. For $n \ge 3$ the middle rows have $2 = 1 + 1$, and the criterion with the rows says nothing.

(b) With $x_0 = x_{n + 1} = 0$ we have $2x_i = x_{i - 1} + x_{i + 1}$ for $1 \le i \le n$. Let $M = |x_i|$ be the largest size. Then $2M \le |x_{i - 1}| + |x_{i + 1}| \le 2M$, so both neighbours have the size $M$ too. Now the same is true of the neighbour on the left, if it is not yet $x_0$, and so on. In the end $|x_0| = M$. So $M = 0$ and $x = 0$.

(c) By (a) the eigenvalues lie between $0$ and $4$, and by (b) $0$ is none. If $Tx = 4x$, then $-2x_i = x_{i - 1} + x_{i + 1}$ for all $i$. The sizes give the same inequality as in (b), so $x = 0$. So $4$ is no eigenvalue either.

*A row that is only just balanced hands the argument on to its neighbours. At the end of the chain stands a row that is strong enough.*
:::
