---
id: dev.lin.svd.polar.hidden-turn
title: How can turning and stretching be told apart?
status: draft
commission: the reading "how-turning-stretching-told-apart" of the inquiry "svd" in docs/proposals/levels (issue 1651)
checks: dev.lin.svd.polar.hidden-turn/checks/
mathematics: dev.lin.svd.polar.hidden-turn/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A shear moves every point of the plane along a horizontal line:

$$S = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad (x, y) \mapsto (x + y, y) .$$

The $x$-axis does not move at all. Nobody would say that $S$ turns the plane. And yet it does. This shear is a stretch along two perpendicular axes, followed by a turn through about $26.6$ degrees.

:::write guess line | Write your guess
How could one find out how much a linear map turns, if different vectors are turned by different angles?
:::

## As for complex numbers

For a map of the complex line it is easy. Multiplication by a number $z \ne 0$ is $z = e^{i\varphi}r$ with $r > 0$: it stretches by $r$ and turns by $\varphi$. To find $r$, one takes a root: $r^2 = \bar zz$. Then $e^{i\varphi} = z/r$.

A square matrix $A$ should be $A = UP$, where $P$ stretches and $U$ keeps all lengths. What should "$P$ only stretches" mean? It multiplies the vectors of some orthonormal basis by numbers that are at least $0$. This is [a positive operator][^positive]. And $U$ keeps lengths if $U^*U = 1$.

[^positive]: An operator $P$ with $P^* = P$ whose eigenvalues are at least $0$. It has exactly one positive root: [What is the square root of a positive operator?](/read/dev.lin.spectral.root.the-preferred-root)

:::pause
Suppose that $A = UP$ in this way. Do as with numbers: what is $A^*A$? What follows for $P$?
+++
$A^*A = P^*U^*UP = P^2$. So $P$ is a positive root of $A^*A$, and there is only one. *So we have no choice for $P$.*
:::

If $A$ is invertible, then $P$ is invertible too, and $U = AP^{-1}$. So there is at most one such pair, and one can calculate it.

But does it exist? [We know the axes that $A$ prefers][^axes]: there are orthonormal bases with $Av_i = \sigma_iu_i$. Two things happen here, and one can do them one after the other. First stretch, $v_i \mapsto \sigma_iv_i$. This is $P$. [Then carry one basis to the other][^two-steps], $v_i \mapsto u_i$. This is $U$. It keeps all lengths. In the real plane it is a turn or a reflection, and we shall see when it is a turn.

[^axes]: The singular value decomposition: [Which axes does a map prefer?](/read/dev.lin.svd.axes.cross-on-rubber)

[^two-steps]: ![steps]
  A square on the axes $v_1$ and $v_2$ is stretched to a rectangle, and then the rectangle is turned. Here $U$ is a turn.

:::atom lin.svd.polar | The polar decomposition
Let $A$ be a square matrix over $\mathbb{R}$ or $\mathbb{C}$. There are a positive matrix $P$ and a matrix $U$ with $U^*U = I$ such that $A = UP$. The matrix $P$ is determined by $A$: it is the positive square root of $A^*A$. If $A$ is invertible, $U$ is determined too.
:::

If $A$ is not invertible, some axis is pressed to $0$, and nobody can see where $U$ sends it. $U$ is determined on the image of $P$, and on the kernel of $P$ there are several possibilities. For example $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ is its own $P$, and $U$ can be $I$ or the reflection $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. For numbers it is the same: $0 = e^{i\varphi} \cdot 0$ for every angle.

## The turn in the shear

:::pause
Calculate $S^{\mathsf T}S$. Then check that $P = \frac1{\sqrt5}\begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}$ is its positive root, and find $U = SP^{-1}$.
+++
$S^{\mathsf T}S = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$, and $P^2 = \frac15\begin{pmatrix} 5 & 5 \\ 5 & 10 \end{pmatrix}$ is the same. $P$ is symmetric, and its trace and its determinant $1$ are positive. So both eigenvalues are positive. Then

$$\begin{aligned} P^{-1} &= \frac1{\sqrt5}\begin{pmatrix} 3 & -1 \\ -1 & 2 \end{pmatrix}, \\ U &= \frac1{\sqrt5}\begin{pmatrix} 2 & 1 \\ -1 & 2 \end{pmatrix} . \end{aligned}$$
:::

$U$ keeps lengths and has the determinant $1$, so it is a turn and not a reflection. It sends $(1, 0)$ to $\frac1{\sqrt5}(2, -1)$. So it turns clockwise, by the angle whose tangent is $\frac12$, and this is about $26.6$ degrees.

But $S$ does not move $(1, 0)$. Is this a contradiction? No. $P$ first moves $(1, 0)$ to $\frac1{\sqrt5}(2, 1)$, up by $26.6$ degrees, and $U$ takes it back. *The change of direction from $v$ to $Sv$ can come in part from $P$. One needs a vector that $P$ does not turn*, and these are the ones on the axes $v_1$ and $v_2$. For them $Sv$ has the direction of $Uv$, and this shows the angle.

::drills factors

Take a map of your own apart, and see how much of the change of direction comes from each factor.

::live lin-svd/own-polar show=steps

## The nearest map without stretching

In this section all matrices are real. Suppose that a camera has measured how a stiff body was turned. The result is a matrix $A$. The true one keeps all lengths, but $A$ does not quite do so, because of small errors. Which matrix $Q$ with $Q^{\mathsf T}Q = 1$ should one take in its place? We allow reflections too.

A natural answer is the one that is nearest. Let us measure the error by the sum of the squares of the differences of the entries. This is the square of a distance, and it is smallest where the distance is smallest.

This sum can be calculated in [any orthonormal basis][^any]: for a matrix $M$ it is $\|Mv_1\|^2 + \cdots + \|Mv_n\|^2$. So take the basis that $A$ prefers.

[^any]: The sum of the squares of the entries of $M$ is the trace of $M^{\mathsf T}M$. If $V$ has the columns $v_1, \dots, v_n$, then $\|Mv_1\|^2 + \cdots + \|Mv_n\|^2$ is the trace of $V^{\mathsf T}M^{\mathsf T}MV$, and this is the same number, because $V^{\mathsf T} = V^{-1}$.

:::pause
Let $Q^{\mathsf T}Q = 1$ and $Av_i = \sigma_iu_i$. Which unit vector $Qv_i$ is nearest to $\sigma_iu_i$? Conclude.
+++
If $\sigma_i > 0$, then among all vectors of length $1$ the vector $u_i$ is nearest to $\sigma_iu_i$, since both point in the same direction. The distance is $|\sigma_i - 1|$. If $\sigma_i = 0$, then $\sigma_iu_i$ is the zero vector, and all vectors of length $1$ have the distance $1$ from it. So

$$\sum_{i=1}^n\|(A - Q)v_i\|^2 \ge \sum_{i=1}^n(\sigma_i - 1)^2 .$$

When does equality hold? Multiplying out gives $\|\sigma_iu_i - Qv_i\|^2 = (\sigma_i - 1)^2 + \sigma_i\|Qv_i - u_i\|^2$. So it holds exactly if $Qv_i = u_i$ for all $i$ with $\sigma_i > 0$. So it holds for the $Q$ with $Qv_i = u_i$ for all $i$, that is, for $Q = U$. If all $\sigma_i > 0$, it holds only then.
:::

So the best $Q$ can be chosen for all $n$ directions at once. *The factor $U$ is a nearest map that keeps lengths, and the only one if $A$ is invertible.* As for a number $z \ne 0$: the point of the unit circle that is nearest to $z$ is $z/|z|$.

::drills nearest

Look for the nearest map yourself.

::live lin-svd/own-polar show=near

:::write whole-proof proof | Two factors
Let $A$ be an invertible real matrix. Prove without looking back that $A = UP$ with an orthogonal matrix $U$ and a symmetric matrix $P$ that has only positive eigenvalues, and that there is only one such pair. You may use the singular value decomposition, and that a positive matrix has only one positive root.
+++ hint
$Av_i = \sigma_iu_i$: first stretch, then carry the one basis to the other.
+++
Let $v_1, \dots, v_n$ and $u_1, \dots, u_n$ be orthonormal bases with $Av_i = \sigma_iu_i$. As $A$ is invertible, all $\sigma_i > 0$. Let $P$ be the matrix with $Pv_i = \sigma_iv_i$, and $U$ the one with $Uv_i = u_i$. $P$ is symmetric, because it is diagonal in an orthonormal basis, and its eigenvalues are the $\sigma_i$. $U$ carries an orthonormal basis to an orthonormal basis, so it is orthogonal. And $UPv_i = \sigma_iu_i = Av_i$ for all $i$, so $A = UP$.

If $A = UP$ is any such pair, then $A^{\mathsf T}A = PU^{\mathsf T}UP = P^2$. So $P$ is the only positive root of $A^{\mathsf T}A$, and $U = AP^{-1}$.
:::

:::recall guess
This was your idea about the angle:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Every square matrix over $\mathbb{R}$ or $\mathbb{C}$ is a stretch along perpendicular axes, followed by a map that keeps lengths, as $z = e^{i\varphi}r$ for numbers.
- The stretch is the positive root of $A^*A$. If $A$ is invertible, both factors are determined.
- If $U$ is a turn of the plane, one reads its angle from a vector on a preferred axis that is not pressed to $0$. For other vectors a part of the change of direction can come from the stretch.
- For a real matrix $A$, measured by the sum of the squares of the differences of the entries, the factor that keeps lengths is a nearest one to $A$ among all real matrices that keep lengths. If $A$ is invertible, it is the only nearest one.
:::

## Problems

:::write order proof | Does the order matter?
Let $A = UP$ be an invertible real or complex matrix, with $P$ positive and $U^*U = I$.

(a) Show that one can also apply $U$ first and stretch afterwards: $A = P^\prime U$ with the same $U$ and a positive matrix $P^\prime$.

(b) Show that $P^\prime$ is the positive root of $AA^*$.

(c) Show that $UP = PU$ if and only if $AA^* = A^*A$.
+++ hint
(a) $UP = (UPU^{-1})U$.
+++
(a) $A = UP = (UPU^{-1})U$. Let $P^\prime = UPU^{-1} = UPU^*$. Then $P^{\prime*} = P^\prime$, and $P^\prime$ has the same eigenvalues as $P$. So it is positive.

(b) $AA^* = P^\prime UU^*P^\prime = P^{\prime2}$.

(c) $UP = PU$ means $P^\prime = P$. If $P^\prime = P$, then their squares $AA^*$ and $A^*A$ are equal. Conversely, if $AA^* = A^*A$, then $P$ and $P^\prime$ are positive roots of the same matrix, so they are equal. *The matrices for which the order does not matter are the normal ones, and these are the complex matrices with [an orthonormal basis of eigenvectors](/read/dev.lin.spectral.normal.row-and-column).*
:::

:::write paths proof | A way through the invertible matrices
A *path* of matrices is a family $A_t$ for $0 \le t \le 1$ whose entries are continuous functions of $t$. Consider only paths of invertible real matrices of size two.

(a) Let $A = UP$ be invertible. Show that $A_t = U((1 - t)P + tI)$ is such a path. Where does it begin and where does it end?

(b) Show that every $A$ with $\det A > 0$ can be joined to $I$ by such a path.

(c) Show that $I$ cannot be joined to a matrix with negative determinant.

(d) How many pieces has the set of invertible real matrices of size two, if two matrices belong to one piece when a path joins them?
+++ hint
(a) What are the eigenvalues of $(1 - t)P + tI$? (b) What does an orthogonal matrix with determinant $1$ look like?
+++
(a) $P$ is diagonal in an orthonormal basis, with entries $\sigma_i > 0$. In the same basis $(1 - t)P + tI$ is diagonal with the entries $(1 - t)\sigma_i + t > 0$. So it is invertible, and $A_t$ too. It begins at $A$ and ends at $U$.

(b) $\det P > 0$, so $\det U > 0$, and $U$ is orthogonal with determinant $1$. So $U$ is a rotation by some angle $\varphi$. The rotations by $(1 - t)\varphi$ are a path from $U$ to $I$. Go along the first path and then along this one.

(c) The determinant is a continuous function of the entries. Along a path of invertible matrices it is never $0$. So it cannot change its sign.

(d) Two. Let $F$ be a fixed matrix with $\det F < 0$. If $\det A < 0$, join $AF$ to $I$ by (b), and multiply the path by $F^{-1}$. So $A$ is joined to $F^{-1}$. By (c) the two pieces are different. *The stretching part of a matrix can always be taken away on a path. So questions about paths in the invertible matrices become questions about turns and reflections.*
:::
