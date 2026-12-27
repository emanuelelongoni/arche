---
id: dev.lin.perturb.diagonal.six-corners
title: Which diagonals can a symmetric matrix have?
status: draft
commission: the reading "which-diagonals-can-symmetric-matrix" of the inquiry "perturb" in docs/proposals/levels (issue 1651)
checks: dev.lin.perturb.diagonal.six-corners/checks/
mathematics: dev.lin.perturb.diagonal.six-corners/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

A real symmetric matrix with three rows has the eigenvalues $6$, $2$ and $1$. You are not told anything else. What can stand on its diagonal?

The numbers $6, 2, 1$ themselves can, in any order. In every case the sum must be $9$, because the trace is the sum of the eigenvalues. But is $3, 3, 3$ possible? And $5, 3, 1$? And $4\frac12, 4\frac12, 0$?

:::write guess line | Write your guess
Which of these three diagonals are possible?
:::

## Every entry is an average

Let $A$ be a real symmetric or complex Hermitian matrix with $n$ rows, with the eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$ and orthonormal eigenvectors $v_1, \dots, v_n$. The $i$-th diagonal entry is a value at a unit vector, $d_i = \langle Ae_i, e_i \rangle$.

:::pause
Write $e_i = \sum_j c_{ij}v_j$. What is $d_i$?
+++
$$d_i = \sum_j w_{ij}\lambda_j \quad \text{with} \quad w_{ij} = |c_{ij}|^2 .$$

The weights $w_{ij}$ are not negative, and their sum over $j$ is $1$, because $e_i$ has the length $1$. So $d_i$ is an average of the eigenvalues.
:::

An average of $6$, $2$ and $1$ is never $0$. This excludes $4\frac12, 4\frac12, 0$. Nothing excludes the two other diagonals so far.

One is tempted to stop here: each entry between the smallest and the largest eigenvalue, and the right sum. Try this with size four. Let the eigenvalues be $6, 3, 2, 1$ and the diagonal $5, 5, 1, 1$. The sum is right, and each entry lies between $1$ and $6$. *And yet no matrix does this.* Two entries near $6$ would both have to live on the same eigenvector.

:::pause
How much of the eigenvalue $\lambda_j$ can all the diagonal entries together use? Add the weights $w_{1j} + w_{2j} + \dots + w_{nj}$.
+++
$c_{ij} = \langle e_i, v_j \rangle$, so $\sum_i |c_{ij}|^2$ is the square of the length of $v_j$, and this is $1$. *All entries together use each $\lambda_j$ with the total weight $1$.* In the table of the weights each row and also each column has the sum $1$.
:::

So in $d_1 + d_2$ each $\lambda_j$ has a weight of at most $1$, and all weights together are $2$. Such a sum is largest if the two largest eigenvalues get the full weight, as we shall prove in a moment. For $6, 3, 2, 1$ this is $9$, and $5 + 5$ is too much.

## The best orthonormal system

Nothing in this argument depends on the vectors $e_1$ and $e_2$, only that they are orthonormal. So for $k$ of them we get a principle that describes a whole sum of eigenvalues as a maximum:

:::atom lin.inequalities.ky-fan | The sum of the largest eigenvalues
Let $A$ be a Hermitian matrix of size $n$ with the eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$, and let $1 \le k \le n$. Then

$$\lambda_1 + \dots + \lambda_k = \max \sum_{i = 1}^k \langle Au_i, u_i \rangle ,$$

where $u_1, \dots, u_k$ runs through the orthonormal systems with $k$ vectors.
:::

:::pause
Why is a sum $\sum_j w_j\lambda_j$ with $0 \le w_j \le 1$ and $\sum_j w_j = k$ at most $\lambda_1 + \dots + \lambda_k$? Measure all eigenvalues from $\lambda_k$. And for which $u_i$ is the maximum reached?
+++
$$\begin{aligned} \sum_j w_j\lambda_j - k\lambda_k &= \sum_j w_j(\lambda_j - \lambda_k) \\ &\le \sum_{j \le k} (\lambda_j - \lambda_k) \\ &= \lambda_1 + \dots + \lambda_k - k\lambda_k . \end{aligned}$$

For $j > k$ the terms are at most $0$, and we may leave them out. For $j \le k$ they are at least $0$, and the weight $1$ makes them largest. For $u_i = v_i$ there is equality.
:::

Applied to the vectors $e_i$ this gives a condition for every $k$: *the $k$ largest diagonal entries are together at most the sum of the $k$ largest eigenvalues.* For $k = n$ there is equality. We write $d \prec \lambda$ if two lists of real numbers of the same length satisfy all of this, and say that $\lambda$ *majorises* $d$.

::drills diagonals

## Turning two coordinates

Now the other direction. The eigenvalues are $6, 2, 1$, and we want a matrix. Begin with the diagonal matrix and [turn two basis vectors in their plane][^bars]. The entries of the matrix in the new basis are again values at unit vectors. In the plane of the first two we take

[^bars]: ![bars]
  From $6, 2, 1$ to $5, 3, 1$ and then to $3, 3, 3$. In each step one entry gives something to a smaller one.

$$\begin{aligned} e_1' &= \cos\varphi\, e_1 + \sin\varphi\, e_2, \\ e_2' &= -\sin\varphi\, e_1 + \cos\varphi\, e_2 . \end{aligned}$$

:::pause
What stands on the new diagonal? For which angle between $0°$ and $90°$ is it $5, 3, 1$?
+++
The first entry is $6\cos^2\varphi + 2\sin^2\varphi = 6 - 4\sin^2\varphi$, and the second is $2 + 4\sin^2\varphi$. For $\sin^2\varphi = \frac14$, that is, for a turn by $30°$, we get $5$ and $3$. Beside the diagonal stands $-4\sin\varphi\cos\varphi = -\sqrt3$. If one replaces $e_2'$ by $-e_2'$, the sign changes, and the matrix is

$$\begin{pmatrix} 5 & \sqrt3 & 0 \\ \sqrt3 & 3 & 0 \\ 0 & 0 & 1 \end{pmatrix} .$$
:::

So $5, 3, 1$ is possible. Go on from here. The entries $5$ and $1$ at the first and third place shall both become $3$. Take $\frac1{\sqrt2}(1, 0, 1)$ and $\frac1{\sqrt2}(1, 0, -1)$ as the new first and third vectors. In the new basis the matrix is

$$\begin{pmatrix} 3 & \frac12\sqrt6 & 2 \\ \frac12\sqrt6 & 3 & \frac12\sqrt6 \\ 2 & \frac12\sqrt6 & 3 \end{pmatrix} ,$$

and its eigenvalues are still $6$, $2$ and $1$. *Nobody would guess them from the diagonal $3, 3, 3$.*

In general two diagonal entries $p \ge q$ stand in a small block $\begin{pmatrix} p & c \\ \bar c & q \end{pmatrix}$, and $c$ need not be $0$. Then one cannot always write the angle down so simply. But it exists.

:::pause
Turn the two basis vectors from $\varphi = 0$ to $\varphi = 90°$. How does the first of the two entries move? What happens to the sum of the two, and to the other diagonal entries?
+++
At the beginning the first entry is $p$ and at the end it is $q$, and it changes continuously. So on the way it takes every value between $p$ and $q$. The sum of the two remains $p + q$, because the trace does not change and the other diagonal entries do not either. So for every $\delta$ with $0 \le \delta \le p - q$ there is an angle for which the two entries are $p - \delta$ and $q + \delta$.
:::

This we call a *transfer*: the richer gives to the poorer, at most until they have changed places. So the question about matrices has become a question about lists of numbers.

## Transfers are enough

Let $d \prec \lambda$, and let both lists be in decreasing order. For the other orders one only has to renumber the basis vectors at the end. We go from $\lambda$ to $d$ by transfers. If the lists are different, look at the *last* place $j$ where $\lambda_j$ is too large, $\lambda_j > d_j$. Behind it there must be a place where $\lambda$ is too small, since the sums agree and since the end of the list $d$ is together at least as large as the end of $\lambda$. Let $k$ be the first such place after $j$. In between the lists agree.

:::pause
How much should the place $j$ give to the place $k$? What is better afterwards?
+++
As much as both can bear: the smaller one of the numbers $\lambda_j - d_j$ and $d_k - \lambda_k$. It is a transfer, because $\lambda_j > d_j \ge d_k > \lambda_k$, and nothing goes beyond the goal. Afterwards the lists agree at one of the two places, and where they agreed before, they still do.
:::

The new list is again in decreasing order: the place $j$ still has at least $d_j$, the place $k$ at most $d_k$, and in between the lists agree. It still majorises $d$, too. (At the places from $j$ to $k - 1$ the sum of the first entries exceeded that of $d$ by at least $\lambda_j - d_j$, and it has become smaller by no more than this.) So one can go on. After at most $n - 1$ transfers all places agree, because the last one is right as soon as the others are. All turns are real, so the matrix stays real and symmetric.

:::atom lin.inequalities.schur-horn | Diagonals and eigenvalues
Let $d$ and $\lambda$ be two lists of $n$ real numbers.

(a) If a Hermitian matrix has the diagonal entries $d_1, \dots, d_n$ and the eigenvalues $\lambda_1, \dots, \lambda_n$, then $d \prec \lambda$.

(b) If $d \prec \lambda$, there is a real symmetric matrix with the diagonal entries $d_1, \dots, d_n$ and the eigenvalues $\lambda_1, \dots, \lambda_n$.
:::

Part (a) is due to Issai Schur, part (b) to Alfred Horn.

:::recall guess
This was your guess about the three diagonals:
:::

## Six corners

For size three one can see the whole answer. All lists $(d_1, d_2, d_3)$ with the sum $9$ form a plane in space. The conditions say: no entry is larger than $6$, and no two are together larger than $8$. With the sum $9$ the latter means that no entry is smaller than $1$. *So for size three "between the smallest and the largest eigenvalue" is enough after all, if the sum is right.*

Three upper and three lower bounds cut a hexagon out of the plane. At a corner two bounds are reached. They cannot both be upper ones or both be lower ones, because of the sum. So one entry is $6$, one is $1$, and the last is $2$: the corners are the six orders of $6, 2, 1$.

::live lin-perturb/hexagon

:::pause
What becomes of the hexagon if two eigenvalues are equal? If all three are?
+++
If exactly two are equal, there are only three different orders, and the hexagon is a triangle. If all three are equal, the matrix is a multiple of the identity in every orthonormal basis, and there is only one diagonal: a single point.
:::

For larger $n$ the possible diagonals form a body of the same kind in a space of the dimension $n - 1$, if not all eigenvalues are equal. It consists of all weighted averages of the orders of $\lambda$. We do not prove this here.

## More even

$d \prec \lambda$ says that the diagonal is more evenly spread than the eigenvalues, or equally evenly. One can measure this with any convex function $f$, that is, a function whose value at an average is at most the average of its values.

:::pause
Let $f$ be a convex function on an interval that contains all eigenvalues. Compare $\sum_i f(d_i)$ with $\sum_j f(\lambda_j)$.
+++
Since $d_i = \sum_j w_{ij}\lambda_j$ is an average, $f(d_i) \le \sum_j w_{ij}f(\lambda_j)$. Add over $i$. Each column of the weights has the sum $1$, so

$$\sum_i f(d_i) \le \sum_j f(\lambda_j) .$$
:::

::drills even

:::write diagonal proof | Schur's half, from memory
Let $A$ be a real symmetric matrix of size $n$ with the eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$ and the diagonal entries $d_1, \dots, d_n$. Let $1 \le k \le n$. Prove:

$$d_1 + \dots + d_k \le \lambda_1 + \dots + \lambda_k .$$
+++ hint
Expand $e_1, \dots, e_k$ in an orthonormal basis of eigenvectors. Which weight does $\lambda_j$ get in the sum? What do you know about it from the rows and from the columns?
+++
Let $v_1, \dots, v_n$ be orthonormal eigenvectors. Then $d_i = \langle Ae_i, e_i \rangle = \sum_j \langle e_i, v_j \rangle^2\lambda_j$. So $d_1 + \dots + d_k = \sum_j w_j\lambda_j$ with $w_j = \sum_{i \le k} \langle e_i, v_j \rangle^2$. We have $0 \le w_j \le \sum_{i \le n} \langle e_i, v_j \rangle^2 = \|v_j\|^2 = 1$, and $\sum_j w_j = \sum_{i \le k} \|e_i\|^2 = k$. So

$$\begin{aligned} \sum_j w_j\lambda_j - k\lambda_k &= \sum_j w_j(\lambda_j - \lambda_k) \\ &\le \sum_{j \le k} (\lambda_j - \lambda_k) \\ &= \lambda_1 + \dots + \lambda_k - k\lambda_k , \end{aligned}$$

because for $j > k$ the terms are at most $0$, and for $j \le k$ the factor $\lambda_j - \lambda_k$ is at least $0$ and $w_j \le 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The diagonal entries of a Hermitian matrix are averages of its eigenvalues, and all entries together use each eigenvalue exactly once.
- So the $k$ largest entries are together at most the sum of the $k$ largest eigenvalues, and for all entries there is equality.
- Every real list with this property occurs. Turning two basis vectors in their plane lets one diagonal entry give to a smaller one, and such transfers lead from the eigenvalues to every list that is allowed.
- For size three and three different eigenvalues the possible diagonals fill a hexagon. Its corners are the six orders of the eigenvalues.
- For a convex function $f$ the sum over the diagonal is at most the sum over the eigenvalues.
:::

## Problems

::problem x.lin.inequalities.determinant

:::write together proof | All eigenvalues together
Let $A$ and $B$ be real symmetric matrices of size $n$, with the eigenvalues $\alpha_1 \ge \dots \ge \alpha_n$ and $\beta_1 \ge \dots \ge \beta_n$.

(a) Let $d_1, \dots, d_n$ be real numbers with $d_1 + \dots + d_k \le \beta_1 + \dots + \beta_k$ for all $k$, and with equality for $k = n$. Show that $\sum_i \alpha_id_i \le \sum_i \alpha_i\beta_i$.

(b) Show that $\operatorname{tr}(AB) \le \sum_i \alpha_i\beta_i$.

(c) Show that

$$\sum_i (\alpha_i - \beta_i)^2 \le \sum_{i, j} (a_{ij} - b_{ij})^2 .$$

(d) Let $\rho$ be the largest absolute value of an eigenvalue of $B - A$. It is known that $|\alpha_i - \beta_i| \le \rho$ for every $i$: [no eigenvalue moves further than the push](/read/dev.lin.perturb.sum.no-further-than-the-push). What does (c) say that this does not say?
+++ hint
(a) Write the sum with the partial sums $D_k = d_1 + \dots + d_k$, and use that $\alpha_k - \alpha_{k + 1} \ge 0$. (b) What is the trace in a basis of eigenvectors of $A$? (c) The right side is $\operatorname{tr}\bigl((A - B)^2\bigr)$.
+++
(a) With $D_0 = 0$ we have $d_k = D_k - D_{k - 1}$, and so

$$\sum_k \alpha_kd_k = \sum_{k < n} (\alpha_k - \alpha_{k + 1})D_k + \alpha_nD_n .$$

The factors $\alpha_k - \alpha_{k + 1}$ are at least $0$, so the sum does not become smaller if we replace $D_k$ by $\beta_1 + \dots + \beta_k$ for $k < n$. For $k = n$ nothing changes. The result is $\sum \alpha_k\beta_k$.

(b) The trace of $AB$ does not change if both matrices are written in another basis. Take orthonormal eigenvectors of $A$ in the order of the $\alpha_i$. Then $A$ is diagonal, and $\operatorname{tr}(AB) = \sum_i \alpha_id_i$, where $d_1, \dots, d_n$ is the diagonal of $B$ in this basis. Any $k$ diagonal entries are together at most $\beta_1 + \dots + \beta_k$, and all together are the trace. So (a) applies.

(c) The matrix $A - B$ is symmetric, so the right side is $\operatorname{tr}\bigl((A - B)^2\bigr) = \operatorname{tr}(A^2) - 2\operatorname{tr}(AB) + \operatorname{tr}(B^2)$. The first and the last term are $\sum \alpha_i^2$ and $\sum \beta_i^2$. By (b) the whole is at least $\sum \alpha_i^2 - 2\sum \alpha_i\beta_i + \sum \beta_i^2$, and this is the left side.

(d) The bound $\rho$ speaks of each eigenvalue alone, and says nothing about all of them together. By (c) they cannot always move by $\rho$ at the same time. Let, for example, $B - A$ have one eigenvalue of the size $\rho > 0$ with multiplicity one, and let all others be $0$. Then the sum of the squares of all movements is at most $\rho^2$, and not only at most $n\rho^2$.
:::
