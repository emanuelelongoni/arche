---
id: dev.lin.svd.compress.fifty-terms
title: How well can a matrix be compressed?
status: draft
commission: the reading "how-well-can-matrix-compressed" of the inquiry "svd" in docs/proposals/levels (issue 1651)
checks: dev.lin.svd.compress.fifty-terms/checks/
mathematics: dev.lin.svd.compress.fifty-terms/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A photograph in grey, a thousand points wide and a thousand points high, is a table of a million numbers. Suppose that the table happens to be a product of one column and one row: the entry in row $i$ and column $j$ is $a_ib_j$. Then two thousand numbers are enough.

If it is a sum of fifty such products, a hundred thousand numbers are enough. The table of a real photograph need not be such a sum. But perhaps it is *near* to one.

:::write guess line | Write your guess
A sum of $k$ products $a_ib_j$ has [at most rank $k$][^rank]. How would you look for the one that is nearest to a given table?
:::

[^rank]: Every matrix of rank at most $k$ is a sum of $k$ products of a column and a row, and conversely. Here zero products may be added, and the number $0$ of products gives the table of zeros. The theorem on factorisations is in [Why is the row rank the column rank?](/read/dev.lin.rank.rows.thousand-rows).

## Terms in order of size

Let $A$ be a real matrix with $m \ge 1$ rows and $n \ge 1$ columns, and let $p = \min(m, n)$. There are [two orthonormal bases with $Av_i = \sigma_iu_i$][^svd] for $i \le p$, where $\sigma_1 \ge \cdots \ge \sigma_p \ge 0$, and $Av_i = 0$ for $i > p$. The product $u_iv_i^{\mathsf T}$ of a column and a row is the matrix that sends $v_i$ to $u_i$ and all the other $v_j$ to $0$. So

$$A = \sigma_1u_1v_1^{\mathsf T} + \cdots + \sigma_pu_pv_p^{\mathsf T} .$$

[^svd]: The singular value decomposition. For complex matrices take the conjugate transpose in place of the transpose, and $|c|^2$ in place of $c^2$. Then everything here stays true. The number $\sigma_1$ is the greatest length of $Av$ for vectors of length $1$: [Which axes does a map prefer?](/read/dev.lin.svd.axes.cross-on-rubber)

*This is a sum of products, and it is ordered by size.* What is more natural than to keep the first $k$ terms and leave out the rest? Call this sum $A_k$. Its rank is at most $k$. For $k \ge p$ nothing is left out, and we put $A_k = A$. We also put $\sigma_i = 0$ for $i > p$.

:::aloud
$A_k$ | A k
$u_1v_1^{\mathsf T}$ | u one, v one transposed
:::

:::pause
How large is the error? Measure a matrix $M$ by its norm $\|M\|$, the greatest length of $Mv$ for vectors $v$ of length $1$. What is $\|A - A_k\|$?
+++
For $k < p$ the error is $A - A_k = \sigma_{k+1}u_{k+1}v_{k+1}^{\mathsf T} + \cdots + \sigma_pu_pv_p^{\mathsf T}$. This is its singular value decomposition, only with other numbers of the terms. So its norm is its largest singular value, $\sigma_{k+1}$. For $k \ge p$ the error is $0$, and so is $\sigma_{k+1}$.
:::

[So one reads the error from the list of singular values.][^bars] If they fall quickly, a few terms are enough.

Paint a small picture of your own. It is a table of zeros and ones.

::live lin-svd/own-picture

[^bars]: ![bars]
  Singular values in order of size. If one keeps the first three, the error is the fourth.

## Could one be cleverer?

For $k = 0$ there is only the zero matrix to choose. But for $k \ge 1$ there are infinitely many matrices of rank at most $k$. We have looked at one, and it was chosen because it was easy to write down. Perhaps another choice of rows and columns comes nearer?

Let $k < p$, and let $B$ be any matrix of the same shape and of rank at most $k$. (For $k \ge p$ there is nothing to show, because the error is already $0$.) To see that $A - B$ is large, we need one vector on which $A$ and $B$ differ a lot. On which vectors does $B$ do the least? On its kernel. *If $Bw = 0$, then $(A - B)w = Aw$.* So look for a vector $w$ in the kernel of $B$ that $A$ stretches strongly.

:::pause
$A$ stretches all vectors in the span of $v_1, \dots, v_{k+1}$ at least by the factor $\sigma_{k+1}$. Why must the kernel of $B$ contain one of these vectors besides $0$?
+++
The kernel of $B$ has at least the dimension $n - k$. The span has the dimension $k + 1$. Together this is more than $n$, so [the two subspaces share a line](/read/dev.lin.dimension.meeting.forced-to-share). Take $w$ of length $1$ on it. Then $\|(A - B)w\| = \|Aw\| \ge \sigma_{k+1}$.
:::

So nothing comes nearer than $A_k$. A count of dimensions has beaten all the clever choices at once.

:::atom lin.svd.low-rank | The best approximation by a matrix of small rank
Let $A$ be an $m$ by $n$ matrix over $\mathbb{R}$ or $\mathbb{C}$ with $m, n \ge 1$ and singular values $\sigma_1 \ge \cdots \ge \sigma_p$. Put $\sigma_i = 0$ for $i > p$. For every $k \ge 0$,

$$\min_{\operatorname{rank}B \le k}\|A - B\| = \sigma_{k+1} .$$

For $k \le p$ the minimum is reached by the matrix $A_k$ with $A_kv_i = \sigma_iu_i$ for $i \le k$ and $A_kv_i = 0$ for $i > k$.
:::

*So the singular values have a second meaning. They are the distances from $A$ to the matrices of rank at most $0$, $1$, $2$, and so on.* This description uses no bases.

For a photograph one would rather measure the error by the squares of the differences of all points. [Carl Eckart and Gale Young](https://doi.org/10.1007/BF02288367) looked at this in 1936. The same matrix $A_k$ is best there too, and this is the first problem below.

::drills distance

## Nearly without an inverse

Let $A$ be a square matrix of size $n \ge 1$ with an inverse. How far is the nearest matrix that has none? These are the matrices of rank at most $n - 1$. So the distance is $\sigma_n$, the smallest singular value.

A tempting idea is to look at the determinant instead. It is $0$ exactly if there is no inverse. So a small determinant should mean that such a matrix is near.

:::pause
Test this with $\frac1{10}I$ of size $100$, and with the triangular matrix $T$ that has $1$ on the diagonal, $-1$ everywhere above it and $0$ below it. What are the determinants? For $T$ of size $n \ge 2$, calculate $Tx$ for $x = (2^{n-2}, \dots, 4, 2, 1, 1)$.
+++
$\frac1{10}I$ has the determinant $10^{-100}$. But all its singular values are $\frac1{10}$, as large as its norm. Every matrix without an inverse differs from it by at least as much as the matrix $0$ does.

$T$ has the determinant $1$. In $Tx$ each entry is one number of the list minus the sum of all later ones. This is $0$, except in the last place, where it is $1$. So $Tx = (0, \dots, 0, 1)$ is very short in comparison with $x$, and $\sigma_n \le \frac{\|Tx\|}{\|x\|} \le 2^{2-n}$.
:::

One can even see the matrix without inverse that lies near $T$: write $-2^{2-n}$ in the lower left corner in place of $0$. Then $x$ is sent to $0$. For $n = 100$ this entry is smaller than $10^{-29}$.

*The absolute value of the determinant is the product of all singular values. It cannot tell many moderate ones from one that is tiny.*

::drills singular

:::write whole-proof proof | Nothing comes nearer
Let $A$ be a real $m$ by $n$ matrix with orthonormal bases $v_1, \dots, v_n$ and $u_1, \dots, u_m$ and numbers $\sigma_1 \ge \cdots \ge \sigma_p \ge 0$ with $p = \min(m, n)$, $Av_i = \sigma_iu_i$ for $i \le p$ and $Av_i = 0$ for $i > p$. Let $k < p$, and let $B$ be an $m$ by $n$ matrix of rank at most $k$. Prove without looking back that $\|(A - B)w\| \ge \sigma_{k+1}$ for some vector $w$ of length $1$.
+++ hint
Look for $w$ in the kernel of $B$.
+++
The kernel of $B$ has at least the dimension $n - k$, and the span $E$ of $v_1, \dots, v_{k+1}$ has the dimension $k + 1$. The sum of the dimensions is greater than $n$, so there is a vector $w \ne 0$ in both. Divide it by its length. Write $w = c_1v_1 + \cdots + c_{k+1}v_{k+1}$ with $c_1^2 + \cdots + c_{k+1}^2 = 1$. As the $u_i$ are orthonormal,

$$\begin{aligned} \|(A - B)w\|^2 &= \|Aw\|^2 \\ &= \sigma_1^2c_1^2 + \cdots + \sigma_{k+1}^2c_{k+1}^2 \\ &\ge \sigma_{k+1}^2 . \end{aligned}$$
:::

:::recall guess
This was your plan for finding the nearest one:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Every matrix is a sum of products of a column and a row, ordered by size. The sizes are the singular values.
- The first $k$ terms are a best approximation by a matrix of rank at most $k$. In the norm the error is $\sigma_{k+1}$.
- The proof looks at the kernel of the other matrix. If $k$ is smaller than the numbers of rows and columns, this kernel is so large that it contains a vector $\ne 0$ from the span of $v_1, \dots, v_{k+1}$, which $A$ stretches at least by $\sigma_{k+1}$.
- The smallest singular value of a square matrix of size at least $1$ is the distance to the matrices without inverse. From size two on the determinant alone does not tell this distance: $I$ and $\begin{pmatrix} 2 & 0 \\ 0 & \frac12 \end{pmatrix}$ have the same determinant and the distances $1$ and $\frac12$.
:::

## Problems

:::write squares proof | All points of the photograph
For a real matrix $M$ let $|M|^2$ be the sum of the squares of its entries. It is also the sum of the squares of its singular values, since both are the trace of $M^{\mathsf T}M$. Let $A$ have the singular values $\sigma_1 \ge \sigma_2 \ge \cdots$, continued by zeros, and let $M_j = M$ if $j$ is at least the number of rows or of columns.

(a) Calculate $|A - A_k|^2$.

(b) Let $B$ have rank at most $k$, and let $\tau_1 \ge \tau_2 \ge \cdots$ be the singular values of $C = A - B$, continued by zeros. Show that $\tau_i \ge \sigma_{k+i}$ for every $i \ge 1$.

(c) Conclude that $|A - B|^2 \ge |A - A_k|^2$.
+++ hint
(b) Let $C_{i-1}$ be the sum of the first $i - 1$ terms of $C$. What is the rank of $B + C_{i-1}$ at most?
+++
(a) $A - A_k$ has the singular values $\sigma_{k+1}, \sigma_{k+2}, \dots$ and zeros. So $|A - A_k|^2 = \sigma_{k+1}^2 + \sigma_{k+2}^2 + \cdots$

(b) $B + C_{i-1}$ has rank at most $k + i - 1$. By the theorem its distance from $A$ is at least $\sigma_{k+i}$. But $A - (B + C_{i-1}) = C - C_{i-1}$, and its norm is $\tau_i$. So $\tau_i \ge \sigma_{k+i}$.

(c) $|A - B|^2 = \tau_1^2 + \tau_2^2 + \cdots \ge \sigma_{k+1}^2 + \sigma_{k+2}^2 + \cdots$ *The theorem for the norm, used for all ranks at once, gives the theorem for the squares.*
:::

:::write smooth-tables proof | Smooth tables
Let $x_1, \dots, x_n$ and $y_1, \dots, y_n$ be numbers from $0$ to $1$, and let $A$ be the table with the entries $e^{x_iy_j}$.

(a) Show that a matrix of size $n$ whose entries all lie between $-\delta$ and $\delta$ has at most the norm $n\delta$.

(b) Use $e^t = 1 + t + \frac{t^2}{2} + \frac{t^3}{6} + \cdots$ to find a matrix $B$ of rank at most $k$ whose entries differ from those of $A$ by at most $\frac e{k!}$.

(c) Let $n = 1000$. How many products of a column and a row are enough for an error of at most $10^{-6}$ in the norm? How many numbers does one store in place of a million?

(d) Is the identity matrix of size $1000$ near to a matrix of rank $500$?
+++ hint
(b) $(x_iy_j)^r = x_i^r \cdot y_j^r$ is a product of a column and a row.
+++
(a) By the inequality of Cauchy and Schwarz each entry of $Mv$ is at most $\sqrt n\,\delta\|v\|$ in absolute value. There are $n$ entries, so $\|Mv\| \le \sqrt n \cdot \sqrt n\,\delta\|v\|$.

(b) Let $B$ have the entries $\sum_{r<k}\frac{x_i^ry_j^r}{r!}$. This is a sum of $k$ products of a column and a row. The rest of the series for $t = x_iy_j$ between $0$ and $1$ is at most $\sum_{r \ge k}\frac1{r!} \le \frac1{k!}\left(1 + \frac1{1!} + \frac1{2!} + \cdots\right) = \frac e{k!}$, because $(k + s)! \ge k!\,s!$.

(c) By (a) and (b) the error is at most $\frac{1000e}{k!}$. This is at most $10^{-6}$ if $k! \ge 2.8 \cdot 10^9$, and $13! \approx 6.2 \cdot 10^9$. So $13$ products are enough, and one stores $26000$ numbers.

(d) No. All its singular values are $1$. So its distance to every matrix of rank $500$ is at least $1$, as large as its distance to $0$. *For the table of $e^{xy}$ a few terms give a small error, so the singular values fall quickly. For the identity they do not fall at all, and even $999$ terms leave the error $1$.*
:::
