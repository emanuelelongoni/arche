---
id: dev.lin.spectral.root.the-preferred-root
title: What is the square root of a positive operator?
status: draft
commission: the reading "what-square-root-positive-operator" of the inquiry "spectral" in docs/proposals/levels (issue 1297)
checks: dev.lin.spectral.root.the-preferred-root/checks/
mathematics: dev.lin.spectral.root.the-preferred-root/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The number $1$ has two square roots, $1$ and $-1$. How many has the identity matrix of size two?

Reflect the plane in a line, and then once more in the same line. Nothing has happened. So every reflection is a square root of the identity, and there is one for each line through the origin. The matrix $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ has infinitely many square roots.

For a number like $9$ nobody is in doubt which root is meant by $\sqrt9$: the one that is not negative. Can one prefer a root of a matrix in the same way, so that there is always one, and only one?

:::write guess line | Find a root
Find a matrix $R$ with $R^2 = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$. (The vectors $(1, 1)$ and $(1, -1)$ help.) How many can you find? Which one would you call the root?
:::

## Operators that are not negative

First one must say what "not negative" means for a self-adjoint operator $T$. There is a natural way: the number $\langle Tv, v \rangle$, which is [always real][^real], should never be negative.

[^real]: For self-adjoint $T$ we have $\langle Tv, v \rangle = \langle v, Tv \rangle = \overline{\langle Tv, v \rangle}$. An operator is self-adjoint if $\langle Tv, w \rangle = \langle v, Tw \rangle$ for all $v, w$. In an orthonormal basis its matrix is equal to its conjugate transpose.

:::pause
Let $S$ be any operator on an inner product space of finite dimension, and $T = S^*S$, where $S^*$ is [the adjoint][^adjoint]. Show that $T$ is self-adjoint and that $\langle Tv, v \rangle \ge 0$ for all $v$. When is it $0$?
+++
$\langle S^*Sv, w \rangle = \langle Sv, Sw \rangle = \langle v, S^*Sw \rangle$. For $w = v$ this is $\|Sv\|^2$. It is $0$ exactly if $Sv = 0$.
:::

[^adjoint]: The operator with $\langle Sv, w \rangle = \langle v, S^*w \rangle$ for all $v, w$. For a product $(ST)^* = T^*S^*$. See [What is the adjoint of an operator?](/read/dev.lin.spectral.adjoint.tests-for-an-equation)

Every operator of this kind is an example. There are no others.

:::atom lin.spectral.positive | Positive operators
Let $T$ be a self-adjoint operator on an inner product space $V$ of finite dimension over $\mathbb{R}$ or $\mathbb{C}$. The following are equivalent.

(a) $\langle Tv, v \rangle \ge 0$ for all $v \in V$.

(b) All eigenvalues of $T$ are at least $0$.

(c) $T = S^*S$ for some operator $S$ on $V$.

Such an operator is called [*positive*][^word].
:::

[^word]: Many books say positive semidefinite. Here $0$ is allowed: the operator $0$ is positive, as is every orthogonal projection.

From (a) to (b) put an eigenvector for $v$. From (b) to (c) use [an orthonormal basis of eigenvectors][^spectral], and take the root of each eigenvalue. This gives a self-adjoint $R$ with $T = R^2 = R^*R$. From (c) to (a) was the question above.

[^spectral]: Every self-adjoint operator in finite dimension has one. See [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse) and [Which complex operators have an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.normal.row-and-column)

The entries of a matrix do not show at a glance whether it is positive. $\begin{pmatrix} 1 & 3 \\ 3 & 2 \end{pmatrix}$ has only positive entries, but the vector $(1, -1)$ gives $-3$.

::drills positive

## The root

Let $T$ be positive. In an orthonormal basis of eigenvectors it is a list of numbers $\lambda_i \ge 0$. Take the root of each: let $R$ multiply the vector $e_i$ of the basis by $\sqrt{\lambda_i}$. Then $R$ is positive, and $R^2 = T$.

So a positive root exists. But the basis was chosen. If another basis gave another root, there would still be no preferred one. A single idea removes the doubt.

:::pause
Let $T$ have the eigenvalues $1$ and $9$ and no others. Find a polynomial $p(t) = a + bt$ with $p(1) = 1$ and $p(9) = 3$. What is $p(T) = a + bT$?
+++
$p(t) = \frac14(t + 3)$. On an eigenvector for $1$ the operator $p(T)$ multiplies by $1$, and on one for $9$ it multiplies by $3$. So $p(T)$ [is the root $R$][^ellipses], and no basis was used to write it down. For the matrix of your guess $R = \frac14\begin{pmatrix} 8 & 4 \\ 4 & 8 \end{pmatrix} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$.
:::

[^ellipses]: ![ellipses]
  The unit circle, and what $R$ and $T = R^2$ make of it. Here $R$ is the matrix with the rows $(2, 1)$ and $(1, 2)$. The two ellipses have the same axes. Along $(1, 1)$ each step stretches by $3$, and along $(1, -1)$ nothing changes.

In general one takes a polynomial $p$ with $p(\lambda) = \sqrt\lambda$ for each eigenvalue $\lambda$ of $T$. There are finitely many, so there is one by interpolation.

:::pause
Now let $R$ be *any* positive operator with $R^2 = T$. Why is $R = p(T)$?
+++
$R$ has an orthonormal basis $f_1, \dots, f_n$ of its own, with $Rf_i = \rho_if_i$ and $\rho_i \ge 0$. Then $Tf_i = \rho_i^2f_i$. So $\rho_i^2$ is an eigenvalue of $T$, and $p(T)f_i = p(\rho_i^2)f_i = \rho_if_i = Rf_i$. And $p$ was chosen from $T$ alone. So every positive root is the same operator.
:::

:::atom lin.spectral.square-root | The positive square root
Let $T$ be a positive operator on an inner product space of finite dimension over $\mathbb{R}$ or $\mathbb{C}$. There is exactly one positive operator $R$ with $R^2 = T$.
:::

One writes $\sqrt T$ for it. *The other roots of $T$ change signs on some eigenvectors, or are not self-adjoint. Only one has no negative eigenvalue and is self-adjoint.* [A second proof][^second] compares the eigenspaces.

:::aloud
$\sqrt T$ | the root of T, or: the positive root of T
:::

[^second]: If $Rv = \rho v$, then $Tv = \rho^2v$. Different numbers $\rho \ge 0$ have different squares. And the eigenspaces of $R$ together span the space, because $R$ is self-adjoint. So the eigenspace of $T$ for $\rho^2$ is not larger than that of $R$ for $\rho$. So $R$ is known on each eigenspace of $T$.

::proofs one-polynomial

::drills root

Choose the signs yourself.

::live lin-spectral/own-root show=roots

## Products and order

Numbers that are not negative can be added, multiplied and compared. What remains of this?

Sums are harmless: $\langle (S + T)v, v \rangle = \langle Sv, v \rangle + \langle Tv, v \rangle$. For products one must be careful.

:::atom lin.spectral.false-product-positive | Is a product of positive operators positive?
If $S$ and $T$ are positive operators on an inner product space of finite dimension, then $ST$ is positive.
:::

:::pause
Take $S = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ and $T = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$. What goes wrong? What if $ST = TS$?
+++
$ST = \begin{pmatrix} 2 & 0 \\ 1 & 0 \end{pmatrix}$ is not symmetric, so it is not a positive operator. In general $(ST)^* = T^*S^* = TS$. So the product is self-adjoint exactly if $S$ and $T$ commute. Then $T$ also commutes with $\sqrt S$, which is a polynomial in $S$. So $ST = \sqrt S\sqrt S\,T = \sqrt S\,T\sqrt S$, and $\langle STv, v \rangle = \langle T\sqrt Sv, \sqrt Sv \rangle \ge 0$. So then $ST$ is positive.
:::

For self-adjoint operators write $A \le B$ if $B - A$ is positive. This is an order, but [some pairs cannot be compared][^compare]. Is $A^2 \le B^2$ then true for $0 \le A \le B$, as for numbers? And $\sqrt A \le \sqrt B$?

:::aloud
$A \le B$ | A is at most B
:::

[^compare]: For $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ neither $B - A$ nor $A - B$ is positive.

:::pause
Let $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. Is $A \le B$? Is $A^2 \le B^2$?
+++
$B - A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ gives $(x + y)^2 \ge 0$ for $v = (x, y)$. So $A \le B$. But $B^2 - A^2 = \begin{pmatrix} 4 & 3 \\ 3 & 2 \end{pmatrix}$ has the determinant $-1$, so it has a negative eigenvalue. *Squaring need not keep the order.*
:::

It is all the more surprising that the root does. (A matrix is called Hermitian if it is equal to its conjugate transpose.)

:::atom lin.inequalities.root-monotone | The square root keeps the order
For Hermitian $n$ by $n$ matrices write $A \le B$ if $B - A$ is positive, that is, if $\langle (B - A)v, v \rangle \ge 0$ for all $v \in \mathbb{C}^n$. If $0 \le A \le B$, then $\sqrt A \le \sqrt B$.
:::

For the proof put $S = \sqrt A$ and $T = \sqrt B$. For numbers one would use $b^2 - a^2 = (b - a)(b + a)$. Here $S$ and $T$ need not commute. But one may test on an eigenvector.

:::pause
Let $(T - S)v = \lambda v$ with $\|v\| = 1$. Use $T^2 - S^2 = T(T - S) + (T - S)S$ to calculate $\langle (T^2 - S^2)v, v \rangle$. What follows for $\lambda$?
+++
The first part gives $\langle T(\lambda v), v \rangle = \lambda\langle Tv, v \rangle$. In the second one moves $T - S$ to the other side: $\langle Sv, (T - S)v \rangle = \lambda\langle Sv, v \rangle$, since $T - S$ is self-adjoint and $\lambda$ is real. So $\langle (B - A)v, v \rangle = \lambda\left(\langle Tv, v \rangle + \langle Sv, v \rangle\right)$. The left side is at least $0$, and so is the bracket. If the bracket is not $0$, then $\lambda \ge 0$. If it is $0$, then $\langle Tv, v \rangle = \langle Sv, v \rangle = 0$, and so [$Tv = Sv = 0$][^zero] and $\lambda = 0$.
:::

[^zero]: Write $T = Q^*Q$. Then $0 = \langle Tv, v \rangle = \|Qv\|^2$, so $Qv = 0$ and $Tv = Q^*Qv = 0$.

So no eigenvalue of $T - S$ is negative, and $S \le T$.

::drills order

Compare two matrices of your own, their squares and their roots.

::live lin-spectral/own-root show=order

:::write whole-proof proof | One root and no other
Let $T$ be a positive operator on an inner product space of finite dimension. Prove without looking back:

(a) There is a positive operator $R$ with $R^2 = T$.

(b) There is only one.

(You may use that every self-adjoint operator has an orthonormal basis of eigenvectors, and that a self-adjoint operator is positive exactly if no eigenvalue is negative.)
+++ hint
(b) Choose a polynomial $p$ with $p(\lambda) = \sqrt\lambda$ for each eigenvalue $\lambda$ of $T$. Look at $p(T)$ in a basis of eigenvectors of the other root.
+++
(a) Let $e_1, \dots, e_n$ be an orthonormal basis with $Te_i = \lambda_ie_i$. All $\lambda_i$ are at least $0$. Let $R$ be the operator with $Re_i = \sqrt{\lambda_i}\,e_i$. In this orthonormal basis its matrix is real and diagonal, so $R$ is self-adjoint. Its eigenvalues are at least $0$, so it is positive. And $R^2e_i = \lambda_ie_i = Te_i$.

(b) Let $p$ be a polynomial with $p(\lambda) = \sqrt\lambda$ for every eigenvalue $\lambda$ of $T$. It exists, because there are finitely many different eigenvalues. Let $R$ be any positive operator with $R^2 = T$, and $f_1, \dots, f_n$ an orthonormal basis with $Rf_i = \rho_if_i$, $\rho_i \ge 0$. Then $Tf_i = \rho_i^2f_i$, so $\rho_i^2$ is an eigenvalue of $T$ and $p(T)f_i = \sqrt{\rho_i^2}\,f_i = \rho_if_i$. So $R = p(T)$. The right side does not depend on $R$.
:::

:::recall guess
These were your roots:
:::

The matrix $\begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$ has four real roots: $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, $\begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$, and the negatives of the two. A root commutes with $T$, so it keeps the two lines of eigenvectors, and on each it can only choose a sign. The first one is positive. The second sends $(1, -1)$ to its negative.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In finite dimension a self-adjoint operator is positive if $\langle Tv, v \rangle \ge 0$ for all $v$. This is the same as having no negative eigenvalue, and the same as being of the form $S^*S$.
- A positive operator in finite dimension has exactly one positive square root. Every positive root is equal to one polynomial in the operator, chosen from its eigenvalues. So there is only one.
- A product of positive operators is positive exactly if the two commute.
- The square root keeps the order of positive operators. Squaring need not keep it.
:::

## Problems

:::write clouds proof | A cloud of points and its shape
Many points $x_1, \dots, x_m$ of $\mathbb{R}^n$ are given, for example the heights and the weights of $m$ persons, each measured from the average. So the average of the points is $0$. Let $C$ be the operator with $Cv = \frac1m\sum_i \langle v, x_i \rangle x_i$.

(a) Let $v$ be a unit vector. Show that $\langle Cv, v \rangle$ is the average of the squares of the numbers $\langle x_i, v \rangle$, and that $C$ is positive.

(b) Call the root of $\langle Cv, v \rangle$ the width of the cloud in the direction of the unit vector $v$. In which direction is it widest?

(c) When is $C$ invertible?

(d) Let $C$ be invertible, and let $W$ be the inverse of $\sqrt C$. Show that the cloud of the points $Wx_i$ is equally wide in all directions.
+++ hint
(b) On unit vectors the largest value of $\langle Cv, v \rangle$ is the largest eigenvalue. (d) Which operator belongs to the new cloud?
+++
(a) $\langle Cv, v \rangle = \frac1m\sum_i \langle v, x_i \rangle\langle x_i, v \rangle = \frac1m\sum_i \langle x_i, v \rangle^2 \ge 0$. And $\langle Cv, w \rangle = \frac1m\sum_i \langle v, x_i \rangle\langle x_i, w \rangle$ does not change if one exchanges $v$ and $w$. So $C$ is self-adjoint.

(b) In an orthonormal basis of eigenvectors $\langle Cv, v \rangle = \sum \lambda_iv_i^2$ with $\sum v_i^2 = 1$. This is at most the largest $\lambda_i$, and it is reached at a unit eigenvector of $C$ for this eigenvalue.

(c) $C$ is invertible exactly if $0$ is not an eigenvalue. Since $C$ is positive, $Cv = 0$ holds exactly if $\langle Cv, v \rangle = 0$, that is, if $v$ is perpendicular to all $x_i$. So $C$ is invertible exactly if the points span $\mathbb{R}^n$.

(d) $W$ is self-adjoint, like $\sqrt C$. The operator of the new cloud sends $v$ to $\frac1m\sum_i \langle v, Wx_i \rangle Wx_i = W\left(\frac1m\sum_i \langle Wv, x_i \rangle x_i\right) = WCWv$. Since $C = \sqrt C\sqrt C$, this is $v$. So the width is $1$ in every direction. *The lines of the eigenvectors of $C$ are called the principal axes of the data. The root of $C$ says how to undo its shape.*
:::

:::write nearest-turn proof | A stretch and a turn
Let $A$ be an invertible real $n$ by $n$ matrix. Every complex number other than $0$ is a positive number times a number of absolute value $1$. Something like this holds for $A$.

(a) Let $P = \sqrt{A^{\mathsf T}A}$. Show that $P$ is invertible, and that $Q = AP^{-1}$ is orthogonal, that is, $Q^{\mathsf T}Q = I$.

(b) Show that there is only one way to write $A = QP$ with an orthogonal $Q$ and a positive $P$.

(c) Find $P$ and $Q$ for $A = \begin{pmatrix} 1 & -2 \\ 2 & 1 \end{pmatrix}$ and for $A = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$.

(d) Which matrices $A$ satisfy $QP = PQ$?
+++ hint
(b) What is $A^{\mathsf T}A$ if $A = QP$? (d) Compare $A^{\mathsf T}A$ and $AA^{\mathsf T}$.
+++
(a) $A^{\mathsf T}A$ is positive, so $P$ exists. $P^2 = A^{\mathsf T}A$ is invertible, so $P$ is, and $P^{-1}$ is symmetric like $P$. $Q^{\mathsf T}Q = P^{-1}A^{\mathsf T}AP^{-1} = P^{-1}P^2P^{-1} = I$.

(b) If $A = QP$, then $A^{\mathsf T}A = PQ^{\mathsf T}QP = P^2$. So $P$ is the positive root of $A^{\mathsf T}A$, and there is only one. Then $Q = AP^{-1}$.

(c) In the first case $A^{\mathsf T}A = 5I$. So $P = \sqrt5\,I$, and $Q = \frac{1}{\sqrt5}A$ is a turn. In the second case $A^{\mathsf T}A = \begin{pmatrix} 1 & 0 \\ 0 & 4 \end{pmatrix}$, so $P = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ and $Q = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, a reflection.

(d) $AA^{\mathsf T} = QP^2Q^{\mathsf T}$. If $QP = PQ$, this is $P^2QQ^{\mathsf T} = P^2 = A^{\mathsf T}A$. Conversely, if $AA^{\mathsf T} = A^{\mathsf T}A$, then $QP^2Q^{\mathsf T} = P^2$, so $Q$ commutes with $P^2$. Then it commutes with $P$, which is a polynomial in $P^2$. So these are the invertible matrices that commute with their transposes, the normal ones. *An invertible matrix stretches or shrinks along perpendicular axes, and then an orthogonal matrix moves the result without changing a length.*
:::

::problem x.lin.spectral.product
