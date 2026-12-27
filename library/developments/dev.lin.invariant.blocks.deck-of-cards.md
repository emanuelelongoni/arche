---
id: dev.lin.invariant.blocks.deck-of-cards
title: What does a kept subspace look like in the matrix?
status: draft
commission: the reading "what-kept-subspace-look-like" of the inquiry "invariant" in docs/proposals/levels (issue 1297)
checks: dev.lin.invariant.blocks.deck-of-cards/checks/
mathematics: dev.lin.invariant.blocks.deck-of-cards/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Put a deck of cards on the table and look at it from the side. Now push it, so that each card slides a little further than the one below it. The lowest card stays. Every card [stays at its height][^cards].

In coordinates this is the map $T(x, y) = (x + y,\, y)$ of the plane. It is called a *shear*.

[^cards]: ![cards]
  The deck before the push (pale) and after it. The point $(x, y)$ goes to $(x + y, y)$.

:::write guess line | Write your guess
The horizontal line through $0$ is kept. Is there a second line through $0$ that the shear maps into itself?
:::

## The line and what lies beside it

:::pause
A second line through $0$ is spanned by some $w = (x, y)$ with $y \ne 0$. If the shear maps it into itself, then $Tw = \lambda w$ for some number $\lambda$. What follows?
+++
$(x + y, y) = (\lambda x, \lambda y)$. The second entries give $\lambda = 1$. Then the first ones give $x + y = x$, so $y = 0$. This contradicts $y \ne 0$. So there is no second line.
:::

But something else is kept. The shear maps each horizontal line into itself, also those that do not go through $0$. So look at the plane in two parts:

- *Inside the line* $U = \{(x, 0)\}$ the shear does nothing.
- *On the set of all lines parallel to $U$* the shear does nothing either. Each of these lines goes to itself.

These lines are the elements of the [quotient space][^quotient] $V/U$. So the shear acts as the identity on $U$, and as the identity on $V/U$. And still it is not the identity.

[^quotient]: The elements of $V/U$ are the classes $v + U$. One calculates with them as with vectors, and all vectors of $U$ count as $0$. See [the reading on quotients](/read/dev.lin.spaces.quotient.make-it-zero).

Every linear map from a space $V$ to itself that sends a subspace $U$ into itself acts in this way on two spaces, on $U$ and on $V/U$. In general it is not the identity there.

:::atom lin.invariant.subspace | Invariant subspaces, and what a map does inside and outside them
Let $T$ be an operator on a vector space $V$, that is, a linear map $V \to V$. A subspace $U$ of $V$ is *invariant* under $T$ if $Tu \in U$ for every $u \in U$.

If $U$ is invariant, $T$ gives two more operators. The *restriction* $T|_U : U \to U$ sends $u$ to $Tu$. The *induced operator* $\overline{T}$ on the quotient space $V/U$ sends the class $v + U$ to the class $Tv + U$.
:::

:::aloud
$T|_U$ | T restricted to U
$\overline{T}$ | T bar
:::

:::pause
A class $v + U$ can be written with other vectors $v'$ too. Why does $Tv' + U$ give the same class?
+++
$v - v'$ lies in $U$. So $Tv - Tv' = T(v - v')$ lies in $U$ again, because $U$ is invariant.
:::

## The matrix in a fitting basis

Now take a basis $b_1, \dots, b_n$ of $V$ in which the first $k$ vectors form a basis of $U$.

:::pause
Column $j$ of the matrix of $T$ holds the coordinates of $Tb_j$. What do the first $k$ columns look like if $U$ is invariant?
+++
For $j \le k$ the vector $Tb_j$ lies in $U$, so it needs only $b_1, \dots, b_k$. In the rows below row $k$ there are zeros. And conversely, if there are zeros, then $Tb_j \in U$ for $j \le k$, and so $U$ is invariant.
:::

:::atom lin.invariant.blocks | An invariant subspace seen in the matrix
Let $V$ be a vector space of finite dimension $n$ over a field $K$, let $T$ be an operator on $V$, and let $b_1, \dots, b_n$ be a basis of $V$. For $0 \le k \le n$ let $U$ be the span of $b_1, \dots, b_k$.

(a) $U$ is invariant under $T$ if and only if the matrix of $T$ in this basis has the form

$$\begin{pmatrix} A & C \\ 0 & D \end{pmatrix}$$

with a $k$ by $k$ block $A$. In that case $A$ is the matrix of $T|_U$ in the basis $b_1, \dots, b_k$, and $D$ is the matrix of $\overline{T}$ in the basis of the classes of $b_{k+1}, \dots, b_n$.

(b) If $U$ is invariant, then $\chi_T = \chi_{T|_U} \cdot \chi_{\overline{T}}$. So the determinant of $T$ is the product of the two determinants, and the trace of $T$ is the sum of the two traces.

(c) If $U$ is invariant, a number in $K$ is an eigenvalue of $T$ if and only if it is an eigenvalue of $T|_U$ or of $\overline{T}$.
:::

Why is $D$ the matrix of $\overline{T}$? In $V/U$ the vectors $b_1, \dots, b_k$ count as $0$. So for $j > k$ only the entries below row $k$ remain of the column of $Tb_j$, and [these are the entries of $D$][^blocks].

[^blocks]: ![blocks]
  The first $k$ columns are the images of the basis of $U$. $A$ says what happens inside $U$, and $D$ to which parallel of $U$ a vector goes.

The characteristic polynomial [$\chi_T$][^chi] is a determinant. So statement (b) follows from [the determinant of a matrix with a block of zeros](/read/dev.lin.det.unique.twenty-seven-terms), used for $tI$ minus the matrix. And (c) follows from (b), because the eigenvalues are the roots.

[^chi]: $\chi_T(t) = \det(tI - M)$, where $M$ is the matrix of $T$ in any basis. See [Which lines does a map keep?](/read/dev.lin.invariant.lines.ten-times)

::drills zeros

So one kept subspace splits a large calculation into two smaller ones. For example, the matrix

$$\begin{pmatrix} 4 & 1 & 7 \\ 2 & 3 & 9 \\ 0 & 0 & 6 \end{pmatrix}$$

keeps the plane of the first two coordinates. The block $\begin{pmatrix} 4 & 1 \\ 2 & 3 \end{pmatrix}$ has the eigenvalues $5$ and $2$, and the other block has $6$. So the eigenvalues are $2, 5, 6$. For the eigenvalues the entries $7$ and $9$ play no role.

::drills parts

## What the two parts do not say

If one knows $T|_U$ and $\overline{T}$, one knows the characteristic polynomial. Does one know the operator?

The deck of cards says no. For the shear and for the identity both parts are the identity. The difference is in the block $C$, which tells how far the parallels of $U$ slide along themselves.

One would like to choose the basis so that $C$ becomes $0$. This means that the span $W$ of the other basis vectors is invariant too. We call such a $W$ an invariant *partner* of $U$: it is invariant, and $V = U \oplus W$.

:::atom lin.invariant.false-complement | Has every invariant subspace an invariant partner?
Let $T$ be an operator on a vector space $V$ of finite dimension over a field, and let $U$ be an invariant subspace. Then there is an invariant subspace $W$ with $V = U \oplus W$.
:::

This is false, and the shear shows it, over every field. A partner of the line $U$ in the plane would be a second line that is kept, and we have seen that there is none.

*A kept subspace gives zeros below. It does not always give zeros on the right.* [The same happens with groups][^groups].

[^groups]: The group $\mathbb{Z}/4$ has a subgroup with two elements, and the quotient has two elements as well. The group $\mathbb{Z}/2 \times \mathbb{Z}/2$ has the same two parts. But in $\mathbb{Z}/4$ the subgroup has no partner.

::live lin-invariant/own-partner

::drills partner

## A whole ladder of kept spaces

Let $D$ be the derivative, on the real functions that can be differentiated as often as one likes. This space has infinite dimension, so $D$ has no finite matrix and no characteristic polynomial. But there are many invariant subspaces of finite dimension, and there one can calculate.

:::pause
Let $P_n$ be the space of the polynomials of degree at most $n$. Name some subspaces of $P_n$ that $D$ keeps. What is the matrix of $D$ in the basis $1, x, x^2, x^3$ of $P_3$?
+++
$D$ keeps $P_0 \subset P_1 \subset \dots \subset P_n$. The matrix is

$$\begin{pmatrix} 0 & 1 & 0 & 0 \\ 0 & 0 & 2 & 0 \\ 0 & 0 & 0 & 3 \\ 0 & 0 & 0 & 0 \end{pmatrix}.$$

Every step of the ladder gives zeros below, so the matrix is triangular. All eigenvalues are $0$.
:::

:::atom lin.invariant.eg-derivative | Some invariant subspaces of differentiation
Let $V$ be the real vector space of all functions $f : \mathbb{R} \to \mathbb{R}$ that can be differentiated any number of times, and let $D(f) = f'$.

Every $\lambda \in \mathbb{R}$ is an eigenvalue of $D$ on $V$. Its eigenvectors are the multiples of $e^{\lambda x}$ other than $0$.

The polynomials of degree at most $n$ form an invariant subspace of dimension $n + 1$. The only eigenvalue there is $0$, and its eigenvectors are the constants other than $0$.

The span of $\sin$ and $\cos$ is an invariant plane. On it $D$ has no eigenvalue.
:::

So one operator shows different faces on different kept spaces: on the polynomials of degree at most $n$, with $n \ge 1$, it has a single line of eigenvectors, like the shear. On $\sin$ and $\cos$ it is [a quarter turn](/read/dev.lin.invariant.field.quarter-turn), and on the line of $e^{\lambda x}$ it is multiplication by a number.

::drills ladder

:::write whole-proof proof | Eigenvalues of the two parts
Let $T$ be an operator on a vector space $V$ over a field, and let $U$ be an invariant subspace. Prove without looking back, and without determinants:

(a) If $\lambda$ is an eigenvalue of $T$, it is an eigenvalue of $T|_U$ or of $\overline{T}$. The dimension may be infinite.

(b) If $V$ has finite dimension, the converse holds.

(c) In infinite dimension the converse can fail. Take the polynomials, let $T$ multiply by $t$, and let $U$ consist of all multiples of $t$.
+++ hint
(a) Take an eigenvector $v$ and ask whether it lies in $U$. (b) If $\overline{T} - \lambda$ is not injective, it is not surjective either.
+++
(a) Let $Tv = \lambda v$ with $v \ne 0$. If $v \in U$, it is an eigenvector of $T|_U$. If $v \notin U$, the class $v + U$ is not $0$, and $\overline{T}(v + U) = Tv + U = \lambda(v + U)$. So it is an eigenvector of $\overline{T}$.

(b) An eigenvector of $T|_U$ is an eigenvector of $T$. Now let $\lambda$ be an eigenvalue of $\overline{T}$. Then $\overline{T} - \lambda$ is not injective. As $V/U$ has finite dimension, it is not surjective. So there is a class $v + U$ that it does not reach, and then $T - \lambda$ does not reach $v$: from $(T - \lambda)w = v$ would follow $(\overline{T} - \lambda)(w + U) = v + U$. So $T - \lambda$ is not surjective, and as $V$ has finite dimension, it is not injective. Hence $\lambda$ is an eigenvalue of $T$.

(c) Every polynomial is a multiple of $t$ plus a constant. So $V/U$ is a line, spanned by the class of $1$, and $\overline{T}$ sends this class to the class of $t$, which is $0$. So $0$ is an eigenvalue of $\overline{T}$. But $tf = 0$ only for $f = 0$, so $0$ is not an eigenvalue of $T$.
:::

:::recall guess
This was your guess about a second line:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An invariant subspace $U$ gives two operators, one on $U$ and one on the quotient $V/U$.
- In finite dimension take a basis that begins with a basis of $U$. Then $U$ is invariant exactly if the matrix has a block of zeros in the lower left corner.
- In finite dimension determinants and characteristic polynomials of the two parts are multiplied, and traces are added.
- The two parts do not determine the operator. A shear and the identity have the same parts.
- An invariant subspace need not have an invariant partner.
:::

## Problems

:::write fixed-point proof | A partner is a fixed point
Let $A$ be an $n$ by $n$ matrix over a field $K$ and $b$ a column. The map $f(x) = Ax + b$ of $K^n$ is not linear if $b \ne 0$. But put every column $x$ on the height $1$ in a space with one more dimension: write $\begin{pmatrix} x \\ 1 \end{pmatrix}$ for it.

(a) Find a matrix $M$ of size $n + 1$ that sends $\begin{pmatrix} x \\ 1 \end{pmatrix}$ to $\begin{pmatrix} f(x) \\ 1 \end{pmatrix}$ for all $x$. Show that it keeps the subspace $U$ of the columns with last entry $0$, whatever $A$ and $b$ are.

(b) Show that the invariant partners of $U$ are exactly the lines through $0$ and a point $\begin{pmatrix} p \\ 1 \end{pmatrix}$ with $f(p) = p$.

(c) What does this say about the shear? And why has $f$ exactly one fixed point if $1$ is not an eigenvalue of $A$?
+++ hint
(b) A partner of $U$ is a line that does not lie in $U$. So it contains exactly one point of height $1$.
+++
(a) $M = \begin{pmatrix} A & b \\ 0 & 1 \end{pmatrix}$. It keeps the subspace $U$ of the columns with last entry $0$, and it acts on $U$ like $A$. On the quotient it is the identity: the height does not change.

(b) A subspace $W$ with $K^{n+1} = U \oplus W$ is a line that does not lie in $U$. It contains exactly one vector $\begin{pmatrix} p \\ 1 \end{pmatrix}$. The image $\begin{pmatrix} f(p) \\ 1 \end{pmatrix}$ has the height $1$ too. So it lies on the line exactly if it is the same vector, that is, if $f(p) = p$.

(c) For $n = 1$, $A = (1)$ and $b = 1$ one gets the shear. It belongs to the translation $x \mapsto x + 1$, which has no fixed point. *So the shear keeps no second line because a translation moves every point.* In general $f(p) = p$ says $(I - A)p = b$. If $1$ is not an eigenvalue of $A$, the matrix $I - A$ is invertible, and there is exactly one such $p$.
:::

:::write average proof | A partner by averaging
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$, with $T^m = 1$ (the identity) for some $m \ge 1$. Suppose that $m \ne 0$ in $K$. Let $U$ be an invariant subspace. Show that it has an invariant partner, in these steps:

(a) Let $P$ be a linear map from $V$ onto $U$ with $Pu = u$ for all $u \in U$. Why is there one? Put

$$Q = \frac1m\sum_{i=0}^{m-1} T^iPT^{-i} .$$

Show that $Q$ also maps $V$ into $U$ and has $Qu = u$ for all $u \in U$.

(b) Show that $TQ = QT$. Conclude that $W = \ker Q$ is an invariant partner of $U$.

(c) Over the field with two elements the shear satisfies $T^2 = 1$, and it has no invariant partner for its line. Which step breaks?
+++ hint
(b) What is $TQT^{-1}$? The sum contains the same terms, in another order.
+++
(a) Choose a basis of $U$ and complete it to a basis of $V$. Let $P$ keep the vectors of the first part and send the others to $0$. The operator $T^{-1} = T^{m-1}$ keeps $U$ too. So $T^iPT^{-i}$ maps $V$ into $U$. For $u \in U$ also $T^{-i}u \in U$, so $T^iPT^{-i}u = T^iT^{-i}u = u$. The average of $m$ copies of $u$ is $u$.

(b) $TQT^{-1} = \frac1m\sum T^{i+1}PT^{-(i+1)}$. The term for $i = m - 1$ is $T^mPT^{-m} = P$, which is the first term of $Q$. So $TQT^{-1} = Q$. If $Qw = 0$, then $Q(Tw) = T(Qw) = 0$. So $W = \ker Q$ is invariant. Each $v$ is $Qv + (v - Qv)$ with $Qv \in U$, and $Q(v - Qv) = Qv - Qv = 0$. And if $v$ lies in $U$ and in $W$, then $v = Qv = 0$. So $V = U \oplus W$.

(c) Already in step (a) $Q$ cannot be defined. Here $m = 2 = 0$ in the field, and one cannot divide by $m$. *The average exists exactly if one may divide by the number of terms.*
:::

:::write two-rooms proof | Two equal blocks
Let $A$ and $B$ be $n$ by $n$ matrices over a field, and let $M = \begin{pmatrix} A & B \\ B & A \end{pmatrix}$.

(a) Show that $M$ keeps the subspace $U$ of the columns $\begin{pmatrix} v \\ v \end{pmatrix}$. How does it act on $U$?

(b) Show that $\chi_M = \chi_{A+B} \cdot \chi_{A-B}$, over every field.

(c) Show that $M$ also keeps the columns $\begin{pmatrix} v \\ -v \end{pmatrix}$. For which fields do they form a partner of $U$? Then find the eigenvalues of

$$\begin{pmatrix} 1 & 2 & 0 & 1 \\ 0 & 3 & 1 & 0 \\ 0 & 1 & 1 & 2 \\ 1 & 0 & 0 & 3 \end{pmatrix}$$

over the real numbers.
+++ hint
(b) Every column is $\begin{pmatrix} 0 \\ w \end{pmatrix}$ plus an element of $U$. Where does $M$ send $\begin{pmatrix} 0 \\ w \end{pmatrix}$, up to elements of $U$?
+++
(a) $M\begin{pmatrix} v \\ v \end{pmatrix} = \begin{pmatrix} (A+B)v \\ (A+B)v \end{pmatrix}$. So $M$ acts on $U$ like $A + B$.

(b) $M\begin{pmatrix} 0 \\ w \end{pmatrix} = \begin{pmatrix} Bw \\ Aw \end{pmatrix}$. Subtract $\begin{pmatrix} Bw \\ Bw \end{pmatrix} \in U$. What remains is $\begin{pmatrix} 0 \\ (A-B)w \end{pmatrix}$. So on the quotient $M$ acts like $A - B$, and the characteristic polynomials of the two parts are multiplied.

(c) $M\begin{pmatrix} v \\ -v \end{pmatrix} = \begin{pmatrix} (A-B)v \\ -(A-B)v \end{pmatrix}$. If $2 \ne 0$ in the field, this subspace has only $0$ in common with $U$, because $v = -v$ gives $v = 0$. The dimensions add up to $2n$, so it is a partner of $U$. If $2 = 0$, it is $U$ itself.

In the example $A + B = \begin{pmatrix} 1 & 3 \\ 1 & 3 \end{pmatrix}$ and $A - B = \begin{pmatrix} 1 & 1 \\ -1 & 3 \end{pmatrix}$. The first has the polynomial $t^2 - 4t$, and the second $t^2 - 4t + 4$. So the eigenvalues are $0$, $4$ and $2$.
:::
