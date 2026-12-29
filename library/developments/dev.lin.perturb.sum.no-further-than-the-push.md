---
id: dev.lin.perturb.sum.no-further-than-the-push
title: How far can each eigenvalue move?
status: draft
commission: the reading "how-far-can-each-move" of the inquiry "perturb" in docs/proposals/levels (issue 1651)
checks: dev.lin.perturb.sum.no-further-than-the-push/checks/
mathematics: dev.lin.perturb.sum.no-further-than-the-push/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

A real symmetric matrix $A$ has the eigenvalues $3$ and $1$. Another one, $B$, has the eigenvalues $1$ and $-1$. What are the eigenvalues of $A + B$?

If both are diagonal, one adds: $4$ and $0$, or, in the other order, $2$ and $2$. But the eigenvectors of $B$ may lie askew to those of $A$, and then one cannot add. *The two lists do not decide the answer.* But they do not leave everything open either.

:::write guess line | Write your guess
Which pairs of eigenvalues can $A + B$ have? Could one of them be $5$?
:::

## Size two is a triangle

A symmetric matrix with two rows is a multiple of the identity and a rest:

$$\begin{aligned} & \begin{pmatrix} m + x & y \\ y & m - x \end{pmatrix} \\[4pt] & \quad = m \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} + \begin{pmatrix} x & y \\ y & -x \end{pmatrix} . \end{aligned}$$

:::pause
Square the rest. What are the eigenvalues of the whole matrix?
+++
The square is $(x^2 + y^2)$ times the identity, and the trace is $0$. So the eigenvalues of the rest are $r$ and $-r$ with $r = \sqrt{x^2 + y^2}$, and those of the whole matrix are $m + r$ and $m - r$.
:::

So a symmetric matrix of size two is a number $m$ and an arrow $(x, y)$ in the plane, and the length of the arrow says how far the eigenvalues are from $m$. If we add two matrices, [we add their arrows][^arrows].

[^arrows]: ![arrows]
  The arrow of the sum closes a triangle. Its length lies between the difference and the sum of the two other lengths. The eigenvector for $m + r$ at the angle $\theta$ belongs to the arrow $r(\cos 2\theta, \sin 2\theta)$. So if the eigenvectors of $B$ are turned by an angle, the arrow turns by twice this angle.

For $A$ we have $m = 2$ and $r = 1$, for $B$ it is $m = 0$ and $r = 1$. In a triangle with two sides of the length $1$ the third side can have every length from $0$ to $2$. So the eigenvalues of $A + B$ are $2 + r$ and $2 - r$ with $0 \le r \le 2$, and nothing else is possible.

::live lin-perturb/turn

Look at one eigenvalue alone. The larger one of $A$ was $3$, and the larger one of the sum lies between $2$ and $4$. The smaller one was $1$ and lies between $0$ and $2$. So $5$ is impossible. *Each has moved by at most $1$, and $1$ is the largest size of an eigenvalue of $B$.*

:::recall guess
This was your guess about the pairs:
:::

## One line for every size

In a larger matrix there is no triangle, and the eigenvectors of $A$, of $B$ and of $A + B$ can all be different. It would be hard to follow a single eigenvector from $A$ to $A + B$. But the extremal principle finds the eigenvalues without them:

:::atom lin.spectral.courant-fischer | The extremal principle of Courant and Fischer
Let $T$ be a self-adjoint operator on an inner product space $V$ of dimension $n$ over $\mathbb{R}$ or $\mathbb{C}$, with the eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$, each listed as often as an orthonormal basis of eigenvectors requires. For $1 \le k \le n$

$$\lambda_k = \max_{\dim U = k}\ \min_{u \in U,\ \|u\| = 1} \langle Tu, u \rangle ,$$

where $U$ runs through the subspaces of dimension $k$.
:::

Let $A$ and $B$ be real symmetric or complex Hermitian matrices of size $n$. For a Hermitian matrix $M$ we write $\lambda_1(M) \ge \dots \ge \lambda_n(M)$ for its eigenvalues. The value $\langle Bu, u \rangle$ at a unit vector is an average of the eigenvalues of $B$.

:::pause
Compare $\langle (A + B)u, u \rangle$ with $\langle Au, u \rangle$ for one unit vector $u$. What follows for the least value on a subspace? And for the best least value?
+++
For every unit vector

$$\begin{aligned} \langle Au, u \rangle + \lambda_n(B) &\le \langle (A + B)u, u \rangle \\ &\le \langle Au, u \rangle + \lambda_1(B) . \end{aligned}$$

If all values on a subspace rise by at least $\lambda_n(B)$ and at most $\lambda_1(B)$, then so does the least of them. This holds on every subspace of dimension $k$, and so also for the largest of the least values. This one is $\lambda_k$.
:::

That is the whole proof. For all $k$

$$\begin{aligned} \lambda_k(A) + \lambda_n(B) &\le \lambda_k(A + B) \\ &\le \lambda_k(A) + \lambda_1(B) . \end{aligned}$$

If $\|B\|$ denotes the largest $|\lambda_l(B)|$, this says that *no eigenvalue moves further than the push*:

$$|\lambda_k(A + B) - \lambda_k(A)| \le \|B\| .$$

And if no eigenvalue of $B$ is negative, then no eigenvalue of $A$ goes down when $B$ is added.

Often one does not know the eigenvalues of $B$, but only that its entries are small.

:::pause
Let every entry of the Hermitian matrix $B$ have a size of at most $\varepsilon$. How large can an eigenvalue of $B$ be? Look at the largest coordinate of an eigenvector.
+++
Let $Bv = \beta v$ and let $v_i$ be a coordinate of the largest size, so $v_i \ne 0$. Then

$$|\beta||v_i| = \Bigl|\sum_j b_{ij}v_j\Bigr| \le n\varepsilon|v_i| .$$

So $|\beta| \le n\varepsilon$. It can be reached: if all entries are $\varepsilon$, then $(1, \dots, 1)$ is an eigenvector for $n\varepsilon$.
:::

So if a real symmetric matrix with a hundred rows is known to six decimals, each entry with an error of at most $10^{-6}$ and the table of the known values symmetric too, then every eigenvalue is known with an error of at most $10^{-4}$. Nothing else about the matrix is needed.

::drills bounds

## Three subspaces

The bound uses only the two outermost eigenvalues of $B$. Suppose now that $B$ has one large eigenvalue and that all others are small. Then the bound with $\lambda_1(B)$ can be much too large for most of the eigenvalues, although only one direction is to blame. *Can one give up one number in the list, and in return forget one bad direction?*

Yes, and this time the proof is a direct count. Take $\lambda_i(A)$ and $\lambda_j(B)$. Choose orthonormal eigenvectors for each of the three matrices, in the order of the eigenvalues. On the span of the last $n - i + 1$ eigenvectors of $A$ all values of $A$ are at most $\lambda_i(A)$. On the span of the last $n - j + 1$ eigenvectors of $B$ all values of $B$ are at most $\lambda_j(B)$. At a unit vector in both, the value of $A + B$ is at most $\lambda_i(A) + \lambda_j(B)$.

:::pause
Which eigenvalue of $A + B$ does this bound? On the span of the first $k$ eigenvectors of $A + B$ all its values are at least $\lambda_k(A + B)$. For which $k$ must this space share a unit vector with the two others?
+++
Two subspaces of dimensions $a$ and $b$ share a subspace of dimension at least $a + b - n$. This one and a third subspace of dimension $c$ share a vector other than $0$ if $(a + b - n) + c > n$. So three subspaces do so if their dimensions add up to more than $2n$. Here the sum is

$$\begin{aligned} & (n - i + 1) + (n - j + 1) + k \\ & \quad = 2n + 2 + k - i - j . \end{aligned}$$

This is more than $2n$ exactly if $k \ge i + j - 1$. The smallest such $k$ gives the strongest bound. If there is an eigenvalue with this number, that is, if $i + j - 1 \le n$, then at the common unit vector the value is at least $\lambda_{i + j - 1}(A + B)$ and at most $\lambda_i(A) + \lambda_j(B)$.
:::

:::atom lin.inequalities.weyl | Weyl's inequalities
Let $A$ and $B$ be Hermitian matrices of size $n$, and let $1 \le i, j \le n$.

(a) If $i + j \le n + 1$, then $\lambda_{i + j - 1}(A + B) \le \lambda_i(A) + \lambda_j(B)$.

(b) If $i + j \ge n + 1$, then $\lambda_{i + j - n}(A + B) \ge \lambda_i(A) + \lambda_j(B)$.

(c) For all $k$ we have $\lambda_k(A) + \lambda_n(B) \le \lambda_k(A + B) \le \lambda_k(A) + \lambda_1(B)$.
:::

Part (b) is part (a) for $-A$ and $-B$. The $i$-th eigenvalue of $A$ is there the one with the number $n + 1 - i$, with the other sign. These are not [all restrictions][^horn] on the three lists. Part (c) is what we had before, and it is also (a) with $j = 1$ and (b) with $j = n$. So its upper bound now has two proofs.

::proofs two-ways

[^horn]: For size two, together with the trace, nothing else is needed. For larger matrices there are more inequalities. In 1962 Alfred Horn described a list of inequalities that he believed to be enough, each size built from the smaller ones. That he was right was shown only in the late 1990s, one part by Alexander Klyachko and the missing one by Allen Knutson and Terence Tao.

::drills lists

## Where the symmetry was needed

The bound says that small errors do no harm. This is so convenient that one forgets the condition. Let $N$ be the matrix with sixteen rows that has ones directly above the diagonal and zeros elsewhere. It sends $e_1$ to $0$ and every other $e_i$ to $e_{i - 1}$. It is not symmetric, and its only eigenvalue is $0$. Now put $\varepsilon = 10^{-16}$ in the lower left corner.

:::pause
The new matrix sends $e_1$ to $\varepsilon e_{16}$. What is its sixteenth power? How large are its eigenvalues?
+++
It moves the basis vectors around in a circle, and once in each round there is a factor $\varepsilon$. So its sixteenth power is $\varepsilon$ times the identity, and every complex eigenvalue satisfies $\lambda^{16} = 10^{-16}$. So $|\lambda| = \frac1{10}$.
:::

A change in the sixteenth decimal, and every eigenvalue moves by a tenth. *They have moved $10^{15}$ times as far as the push.*

::live lin-perturb/corner

Which step of the proof fails? The value $\langle Nu, u \rangle$ is no longer an average of the eigenvalues. All eigenvalues of $N$ are $0$, but at $u = \frac1{\sqrt2}(e_1 + e_2)$ the value is $\frac12$. The values on unit vectors still move by little if the matrix does. But they are no longer tied to the eigenvalues in this way.

## Follow the number, not the vector

And the eigenvectors of a symmetric matrix? Do they also move only a little? Let us walk through a family of matrices,

$$M_t = \begin{pmatrix} t & c \\ c & -t \end{pmatrix},$$

with the eigenvalues $\sqrt{t^2 + c^2}$ and $-\sqrt{t^2 + c^2}$, and let $t$ run from $-1$ to $1$, with a fixed small number $c > 0$.

::live lin-perturb/pass

At $t = -1$ the eigenvector for the larger eigenvalue points almost along $e_2$, at $t = 1$ almost along $e_1$. In between it must turn through almost a right angle, and it does most of this near $t = 0$, where the two eigenvalues come close to each other. The smaller $c$ is, the more sudden is the turn. For $c = 0$ it is a jump.

The numbers have no such trouble. The *larger* eigenvalue and the *smaller* one move without a jump, and never faster than $t$. So the inequality numbers the eigenvalues by size, and does not ask which one belongs to which vector.

:::write follow proof | The bound, from memory
Let $A$ and $B$ be Hermitian matrices of size $n$. Prove for $1 \le k \le n$:

$$\lambda_k(A + B) \le \lambda_k(A) + \lambda_1(B) .$$

You may use the extremal principle, or two subspaces that must meet.
+++ hint
What is the largest value of $\langle Bu, u \rangle$ on unit vectors? Then either compare the least values on one and the same subspace, or look for a vector on which $A$ is small and $A + B$ is large.
+++
*With the principle.* For each unit vector $\langle (A + B)u, u \rangle \le \langle Au, u \rangle + \lambda_1(B)$, because $\langle Bu, u \rangle$ is an average of the eigenvalues of $B$. So on each subspace $U$ of dimension $k$ the least value of $A + B$ is at most the least value of $A$ plus $\lambda_1(B)$, and this is at most $\lambda_k(A) + \lambda_1(B)$. Take the $U$ for which the least value of $A + B$ is the largest possible, $\lambda_k(A + B)$.

*With two subspaces.* Let $U$ be spanned by orthonormal eigenvectors of $A + B$ for its first $k$ eigenvalues, and $W$ by orthonormal eigenvectors of $A$ for its last $n - k + 1$ eigenvalues. The dimensions add up to $n + 1$, so $U$ and $W$ share a unit vector $u$. For it

$$\begin{aligned} \lambda_k(A + B) &\le \langle (A + B)u, u \rangle \\ &= \langle Au, u \rangle + \langle Bu, u \rangle \\ &\le \lambda_k(A) + \lambda_1(B) . \end{aligned}$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The eigenvalues of two Hermitian matrices in general do not decide those of the sum, but they bound them.
- Number the eigenvalues by size. When $B$ is added to $A$, the $k$-th one rises by at least the smallest and at most the largest eigenvalue of $B$. A negative rise is a fall.
- If all entries of a Hermitian matrix with $n$ rows change by at most $\varepsilon$, no eigenvalue moves by more than $n\varepsilon$, if the new matrix is Hermitian too.
- The reason: at a unit vector the value of a Hermitian matrix is an average of its eigenvalues. Without the symmetry this can fail, and then the bound can fail too.
- The eigenvectors of a symmetric matrix can turn quickly where two eigenvalues are close.
:::

## Problems

:::write nearest proof | The nearest singular matrix
Let $A$ be a real symmetric matrix, and let $\|B\|$ be the largest size of an eigenvalue of a symmetric matrix $B$.

(a) Let $A = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$. Find a symmetric $B$ with the smallest possible $\|B\|$ for which $A + B$ has no inverse.

(b) Which number is this smallest possible $\|B\|$ for an arbitrary real symmetric $A$?

(c) Suppose that $A$ has exactly $p$ positive eigenvalues, counted with multiplicity, and that $|\lambda| \ge d > 0$ for each eigenvalue $\lambda$ of $A$. Show that $A + B$ has exactly $p$ positive eigenvalues if $\|B\| < d$.
+++ hint
$A + B$ has no inverse if and only if one of its eigenvalues is $0$. How far has this one moved? To reach the bound, change only one eigenvalue.
+++
(a) The eigenvalues of $A$ are $3$, for $(1, 1)$, and $-1$, for $(1, -1)$. To lift $-1$ to $0$ and to leave the rest alone, take

$$\begin{aligned} B &= \frac12\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}, \\ A + B &= \frac32\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} . \end{aligned}$$

The eigenvalues of $B$ are $1$ and $0$, so $\|B\| = 1$. By (b) nothing smaller will do.

(b) It is the smallest $|\lambda_k(A)|$. If $A + B$ has no inverse, then $\lambda_k(A + B) = 0$ for some $k$, and $|\lambda_k(A)| = |\lambda_k(A + B) - \lambda_k(A)| \le \|B\|$. On the other hand, let $u$ be a unit eigenvector for an eigenvalue $\lambda$ of the smallest size. The matrix $B = -\lambda uu^{\mathsf T}$ has the eigenvalues $-\lambda$ and, for vectors perpendicular to $u$, $0$. And $(A + B)u = \lambda u - \lambda u = 0$.

(c) For $k \le p$ we have $\lambda_k(A) \ge d$, and so $\lambda_k(A + B) \ge d - \|B\| > 0$. For $k > p$ we have $\lambda_k(A) \le -d$, and so $\lambda_k(A + B) \le -d + \|B\| < 0$.
:::

::problem x.lin.inequalities.rank-one
