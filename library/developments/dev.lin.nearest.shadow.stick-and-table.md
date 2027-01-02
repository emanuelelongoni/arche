---
id: dev.lin.nearest.shadow.stick-and-table
title: How is the shadow of a vector computed?
status: draft
commission: the reading "how-shadow-vector-computed" of the inquiry "nearest" in docs/proposals/levels (issue 1297)
checks: dev.lin.nearest.shadow.stick-and-table/checks/
mathematics: dev.lin.nearest.shadow.stick-and-table/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Light falls straight down on a table. A stick stands on it, one end at the point $0$ and the other end at $v$ in the air. The end of its shadow is the point of the table that is nearest to $v$.

If the table is the plane of the first two coordinates, this is easy: the shadow of $(5, 1, 1)$ is $(5, 1, 0)$. Now tilt the table, and let the light fall at a right angle to it again. Let the table be the plane $U$ of all combinations of $(1, 2, 2)$ and $(2, 1, -2)$. Where is the shadow of $(5, 1, 1)$ now?

Somebody says: at $(3, 3, 0)$. This point lies in $U$, for it is the sum of the two vectors. But the plane has infinitely many other points. Could one of them be nearer?

:::write guess line | Write your guess
Is $(3, 3, 0)$ the nearest point? How could one be certain, without comparing infinitely many distances?
:::

## When is a point nearest?

In a space with an [inner product][^inner] the length of the difference is a distance.

[^inner]: A product $\langle x, y \rangle$, linear in $x$, with $\langle y, x \rangle = \overline{\langle x, y \rangle}$ and $\langle x, x \rangle > 0$ for $x \ne 0$. The length is $\|x\| = \sqrt{\langle x, x \rangle}$. See [What does positivity add?](/read/dev.lin.nearest.length.at-most-three)

:::atom lin.rail.distance | Distance and closest points
Let $V$ be an inner product space. The *distance* from $x$ to $q$ is $\|x - q\|$. Let $S$ be a subset of $V$. A point $p \in S$ is a *closest point* of $S$ to $x$ if $\|x - p\| \le \|x - q\|$ for every $q \in S$. A closest point need not exist, and there may be more than one.
:::

We also say *nearest* for closest. Let $U$ be a subspace, $v$ a vector, and $p$ a point of $U$. Suppose that $v - p$ is perpendicular to every vector of $U$.

:::pause
Let $u$ be any other point of $U$. Compare $\|v - u\|$ with $\|v - p\|$. Where is the right angle in the triangle with the corners $v$, $p$ and $u$?
+++
[It is at $p$.][^triangle] For $v - u = (v - p) + (p - u)$, and the second part lies in $U$. So the two parts are perpendicular. By Pythagoras

$$\|v - u\|^2 = \|v - p\|^2 + \|p - u\|^2 .$$

So $u$ is farther away than $p$, as soon as $u \ne p$.
:::

[^triangle]: ![triangle]
  The line stands for $U$. From $v$ to $u$ it is farther than from $v$ to $p$.

*One right angle beats infinitely many comparisons.* And how does one check that $v - p$ is perpendicular to all of $U$? It is enough to test vectors that span $U$, because what is perpendicular to some vectors is perpendicular to all their combinations.

In our example $v - p = (5, 1, 1) - (3, 3, 0) = (2, -2, 1)$. Its products with $(1, 2, 2)$ and $(2, 1, -2)$ are $2 - 4 + 2 = 0$ and $4 - 2 - 2 = 0$. Two products, and we are certain.

::live lin-nearest/own-shadow

::drills test

## How does one find the point?

To check a point is easy. To find it, a good basis of $U$ helps. A list $e_1, \dots, e_k$ is *orthonormal* if each $e_i$ has the length $1$ and any two of them are perpendicular.

:::pause
Let $e_1, \dots, e_k$ be an orthonormal basis of $U$, and look for $p = a_1e_1 + \dots + a_ke_k$ with $v - p$ perpendicular to $U$. Which numbers $a_j$ must one take?
+++
$\langle v - p, e_j \rangle = \langle v, e_j \rangle - a_j$, for all other products of the $e_i$ with $e_j$ are $0$. So $a_j = \langle v, e_j \rangle$. Each number can be calculated alone, without the others.
:::

Let $U^\perp$ be the set of all vectors that are perpendicular to every vector of $U$. As before, $V = U \oplus U^\perp$ means that each vector is in exactly one way the sum of one from $U$ and one from $U^\perp$.

:::atom lin.nearest.projection | The nearest point of a subspace of finite dimension
Let $V$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$, of any dimension. Let $U$ be a subspace of finite dimension with an orthonormal basis $e_1, \dots, e_k$. For $v \in V$ put

$$Pv = \langle v, e_1 \rangle e_1 + \dots + \langle v, e_k \rangle e_k .$$

(a) $Pv$ lies in $U$ and $v - Pv$ lies in $U^\perp$. So $V = U \oplus U^\perp$, and $(U^\perp)^\perp = U$.

(b) For every $u \in U$ we have $\|v - u\|^2 = \|v - Pv\|^2 + \|Pv - u\|^2$. So $Pv$ is the only point of $U$ with the least distance from $v$. In particular $Pv$ does not depend on the chosen basis.

(c) $P$ is linear, $P^2 = P$, and $\langle Pv, w \rangle = \langle v, Pw \rangle$ for all $v, w \in V$.

(d) $\|v\|^2 = |\langle v, e_1 \rangle|^2 + \dots + |\langle v, e_k \rangle|^2 + \|v - Pv\|^2$. So the sum of the squares $|\langle v, e_i \rangle|^2$ is at most $\|v\|^2$.

The map $P$ is called the *orthogonal projection* onto $U$.
:::

In the example $(1, 2, 2)$ and $(2, 1, -2)$ are perpendicular and have the length $3$. So divide both by $3$. The products of $(5, 1, 1)$ with the two unit vectors are $3$ and $3$, and $p = (1, 2, 2) + (2, 1, -2) = (3, 3, 0)$.

For a line there is a shorter way. If $U$ consists of the multiples of $w \ne 0$, one need not divide by the length first: $Pv = \dfrac{\langle v, w \rangle}{\langle w, w \rangle}\,w$.

The main parts of the statement grow from one fact: what is left is perpendicular to $U$. So $v$ and its shadow have the same product with each vector of $U$.

::proofs one-right-angle

The rest is short. $P$ is linear by its formula. If $v = u + w$ with $u \in U$ and $w \in U^\perp$, then $v - u$ is perpendicular to $U$, so $u$ is the nearest point $Pv$. So there is only one such sum. For $v \in U$ it is $v + 0$, so $Pv = v$, and therefore $P^2 = P$. Each vector of $U$ is perpendicular to all of $U^\perp$, so it lies in $(U^\perp)^\perp$. Conversely, if $x$ lies in $(U^\perp)^\perp$, then $x - Px$ is perpendicular to $U^\perp$ and lies in $U^\perp$, so it is $0$, and $x$ lies in $U$. And (d) is (b) for $u = 0$, with Pythagoras for the parts of $Pv$.

::drills compute

## Which operators are shadows?

If one takes the shadow of a shadow, nothing changes: $P^2 = P$. [This equation][^idempotent] says that $P$ is a projection onto its image, along its kernel. But the light may fall at a slant.

[^idempotent]: If $P^2 = P$, then $v = Pv + (v - Pv)$, and the second part is in the kernel. See [What does one equation tell about an operator?](/read/dev.lin.annihilate.equation.one-more-than-itself)

:::pause
Let $P(x, y) = (x + y, 0)$ on the real plane. Show that $P^2 = P$. Onto which line does $P$ project, and along which direction? Is $Pv$ the nearest point of this line?
+++
$P(x + y, 0) = (x + y, 0)$. The image is the first axis, and the kernel is the line of $(1, -1)$. The light falls along $(1, -1)$, at a slant. The point $(0, 1)$ goes to $(1, 0)$, but $(0, 0)$ is nearer.
:::

The second equation in (c) is what makes the light fall at a right angle. Let $P$ be any operator with $P^2 = P$ and $\langle Pv, w \rangle = \langle v, Pw \rangle$ for all $v, w$. Then

$$\langle v - Pv, Pw \rangle = \langle Pv - P^2v, w \rangle = 0 .$$

So $v - Pv$ is perpendicular to the whole image of $P$, and $Pv$ is the nearest point of this image. For images of finite dimension the converse is (c). *Two equations describe the shadows*, and no basis occurs in them.

::drills operators

::live lin-nearest/own-shadow show=slant

## Where the shadow is missing

The formula needs an orthonormal basis of $U$ with finitely many vectors. (Every subspace of finite dimension has one. That is the subject of the next reading.) The space $V$ around it may be as large as one likes. What if $U$ itself is not of finite dimension?

:::atom lin.nearest.false-nearest | Does every subspace have a nearest point?
Let $V$ be an inner product space over $\mathbb{R}$, $U$ a subspace and $v \in V$. Then there is a point $p \in U$ with $\|v - p\| \le \|v - u\|$ for all $u \in U$, and $V = U \oplus U^\perp$.
:::

This is false. Let $U$ consist of the infinite lists of real numbers with only finitely many entries other than $0$. Let $v = (1, \tfrac12, \tfrac14, \tfrac18, \dots)$, and let $V$ consist of all $u + cv$ with $u \in U$ and $c \in \mathbb{R}$. On $V$ take the product $\sum x_iy_i$. These sums converge.

:::pause
Cut $v$ off after $m$ places, and call the result $u_m$. How far is $u_m$ from $v$? Is there a nearest point?
+++
$\|v - u_m\|^2$ is the sum of $\tfrac1{4^m}, \tfrac1{4^{m+1}}, \dots$, which is $\tfrac43 \cdot \tfrac1{4^m}$. This becomes as small as one likes. So a nearest point would have the distance $0$ from $v$, and would be $v$. But $v$ has no entry $0$, so it is not in $U$. There is no nearest point.

$V = U \oplus U^\perp$ fails too. A vector that is perpendicular to all of $U$ has only the entries $0$. So $U^\perp = \{0\}$, although $U$ is not all of $V$.
:::

One can come as near as one likes, and never arrive. Such holes are a subject of [analysis](/read/dev.ana.near.completion.the-horizon).

The other half of "exactly one nearest point" can fail too, if one gives up that $\langle x, x \rangle = 0$ only for $x = 0$.

:::atom lin.rail.unique | Is there one closest point as soon as squares are not negative?
Let $B$ be a symmetric bilinear form on $\mathbb{R}^2$ with $B(v, v) \ge 0$ for all $v$. Then for every $x \in \mathbb{R}^2$ and every line through zero there is exactly one $q$ on the line for which $B(x - q, x - q)$ is least.
:::

This is false too. Take $B(v, w) = (v_1 - 2v_2)(w_1 - 2w_2)$. It sees only the number $v_1 - 2v_2$. On the line of $(2, 1)$ this number is always $0$. So along this line nothing changes, and *every* point of it is a closest one.

::drills existence

:::write whole-proof proof | The shadow, and why it is nearest
Let $V$ be an inner product space, and $U$ a subspace with an orthonormal basis $e_1, \dots, e_k$. Put $Pv = \langle v, e_1 \rangle e_1 + \dots + \langle v, e_k \rangle e_k$. Prove without looking back:

(a) $v - Pv$ is perpendicular to every vector of $U$.

(b) $Pv$ is the only point of $U$ with the least distance from $v$.

(c) $P^2 = P$, and $\langle Pv, w \rangle = \langle v, Pw \rangle$ for all $v, w \in V$.
+++ hint
(c) Show that both products are equal to $\langle Pv, Pw \rangle$.
+++
(a) $\langle Pv, e_j \rangle = \langle v, e_j \rangle$, because $\langle e_i, e_j \rangle$ is $1$ for $i = j$ and $0$ otherwise. So $\langle v - Pv, e_j \rangle = 0$ for each $j$. As the $e_j$ span $U$, the vector $v - Pv$ is perpendicular to all of $U$.

(b) Let $u \in U$. Then $v - u = (v - Pv) + (Pv - u)$. The second part lies in $U$. By (a) the parts are perpendicular, and by Pythagoras $\|v - u\|^2 = \|v - Pv\|^2 + \|Pv - u\|^2$. This is least exactly for $u = Pv$.

(c) If $u \in U$, then $u$ itself is the nearest point, so $Pu = u$ by (b). For $u = Pv$ this says $P^2v = Pv$. By (a) $w - Pw$ is perpendicular to $Pv$, so $\langle Pv, w \rangle = \langle Pv, Pw \rangle$. And $v - Pv$ is perpendicular to $Pw$, so $\langle v, Pw \rangle = \langle Pv, Pw \rangle$.
:::

:::recall guess
This was your idea at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A point $p$ of a subspace $U$ is nearest to $v$ if $v - p$ is perpendicular to $U$. It is enough to test vectors that span $U$.
- With an orthonormal basis of $U$ the shadow is the sum of the parts $\langle v, e_i \rangle e_i$, and each of them is calculated alone.
- The shadow satisfies $P^2 = P$ and $\langle Pv, w \rangle = \langle v, Pw \rangle$. Every operator with these two equations takes the shadow on its image.
- If $U$ has finite dimension, there is exactly one nearest point. If not, there may be none.
:::

## Problems

:::write best-guess proof | The best guess
A fair die is thrown, and shows one of the numbers $i = 1, \dots, 6$. You are not told $i$. You are only told whether it is even or odd, and you must name a number $g(i)$. It may depend only on what you were told. You pay the square of $i - g(i)$.

Put $f(i) = i$.

Read $f$ and $g$ as vectors in the space of all functions from $\{1, \dots, 6\}$ to $\mathbb{R}$, with the product $\langle f, g \rangle = \frac16(f(1)g(1) + \dots + f(6)g(6))$, the average of the six products.

(a) Which subspace $U$ do the allowed $g$ form? What is $\|f - g\|^2$ in the game?

(b) Find the best $g$, and what one pays with it on average.

(c) Now let the six cases be split into any groups, and let $f$ be any function. You are told only the group, and you pay the square of $f(i) - g(i)$. Show that the best guess is the average of $f$ on the group.
+++ hint
(c) Which functions span $U$? Test the difference against them.
+++
(a) $g$ may depend only on whether $i$ is even or odd. So $U$ consists of the functions that are constant on $\{1, 3, 5\}$ and constant on $\{2, 4, 6\}$. $\|f - g\|^2$ is the average payment.

(c) We begin with this part, because (b) follows from it. $U$ is spanned by the functions $h_G$ that are $1$ on one group $G$ and $0$ elsewhere. So it is enough that $f - g$ is perpendicular to each $h_G$, that is, that the sum of $f(i) - g(i)$ over $G$ is $0$. As $g$ is constant on $G$, this says that $g$ is the average of $f$ on $G$. By the theorem of Pythagoras this $g$ is the only best one.

(b) So the best guess is $3$ for odd and $4$ for even. The differences are $-2, 0, 2$ in both groups, and one pays $\frac{4 + 0 + 4}{3} = \frac83$ on average. *A best guess is a shadow. This is the beginning of a large part of the theory of chance.*
:::

:::write nearest-symmetric proof | The nearest symmetric matrix
On the real $n$ by $n$ matrices take the product $\langle A, B \rangle$ that adds up all $a_{ij}b_{ij}$.

(a) Show that a symmetric matrix $S$ and a matrix $B$ with $B^{\mathsf T} = -B$ are perpendicular.

(b) Find the symmetric matrix that is nearest to a given matrix $A$. You need no basis.

(c) Which symmetric matrix is nearest to $\begin{pmatrix} 1 & 2 \\ 6 & 5 \end{pmatrix}$, and what is the square of its distance?
+++ hint
(b) Write $A$ as a sum of a symmetric matrix and one with $B^{\mathsf T} = -B$.
+++
(a) The sum of all $s_{ij}b_{ij}$ does not change if one exchanges the names $i$ and $j$. So it is the sum of all $s_{ji}b_{ji} = -s_{ij}b_{ij}$, its own negative. So it is $0$.

(b) $A = \frac12(A + A^{\mathsf T}) + \frac12(A - A^{\mathsf T})$. The first matrix $S$ is symmetric. The second one is $A - S$, and it changes its sign under transposition. By (a) it is perpendicular to all symmetric matrices. So $S = \frac12(A + A^{\mathsf T})$ is the nearest one.

(c) $\begin{pmatrix} 1 & 4 \\ 4 & 5 \end{pmatrix}$. The difference has the entries $-2$ and $2$ off the diagonal, so the square of the distance is $8$.
:::

:::write two-shadows proof | One shadow after another
Let $P$ and $Q$ be orthogonal projections of an inner product space $V$ onto subspaces $U$ and $W$ of finite dimension.

(a) Let $U \subseteq W$. Show that $PQ = P$ and $QP = P$.

(b) Show that $PQ$ is an orthogonal projection exactly if $PQ = QP$. Onto which subspace does it project?

(c) Find two lines in the plane for which $PQ \ne QP$.

(d) Two people guess the same $f$, as in the problem on the die. The first is told more: the groups of the second are unions of the groups of the first. What does $PQ = P$ say about their best guesses?
+++ hint
(b) What is $\langle PQv, w \rangle$, if one moves both operators to the other side?
+++
(a) $Pv$ lies in $U$ and so in $W$, and $Q$ does not change it. So $QP = P$. For the other: $\langle PQv, w \rangle = \langle v, QPw \rangle = \langle v, Pw \rangle = \langle Pv, w \rangle$ for all $w$. So $PQv - Pv$ is perpendicular to everything, and is $0$.

(b) $\langle PQv, w \rangle = \langle Qv, Pw \rangle = \langle v, QPw \rangle$. If $PQ$ is an orthogonal projection, this is also $\langle v, PQw \rangle$ for all $v$, so $QP = PQ$. Conversely let $PQ = QP$. Then $\langle PQv, w \rangle = \langle v, PQw \rangle$, and $PQPQ = PPQQ = PQ$. So $PQ$ is an orthogonal projection. Its image lies in $U$ and, because $PQ = QP$, in $W$. And each vector of $U \cap W$ is kept. So it projects onto $U \cap W$.

(c) Take the first axis and the line of $(1, 1)$. $P(x, y) = (x, 0)$ and $Q(x, y) = \left(\frac{x+y}2, \frac{x+y}2\right)$. Then $PQ(1, 0) = (\frac12, 0)$ and $QP(1, 0) = (\frac12, \frac12)$.

(d) Let $Q$ belong to the first person and $P$ to the second. Then $Qf$ is the best guess of the first, and $PQf = Pf$. So the second person finds the same number, whether they take the averages of $f$ or the averages of the first person's guesses. *One may average in small groups first, and then average the result over the large ones.* (Here each case counts, so a large small group has more weight.)
:::
