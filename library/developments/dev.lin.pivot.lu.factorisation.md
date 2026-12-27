---
id: dev.lin.pivot.lu.factorisation
title: When is elimination a factorisation?
status: draft
mathematics: dev.lin.pivot.lu.factorisation/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
commission: factorisation in docs/proposals/levels/designs/elimination.yaml
purpose: >-
  For a reader who can eliminate and knows determinants: how the steps of an elimination become a triangular factor,
  when this works without exchanging rows, what exchanges change, and when the factors are unique.
assumes:
  - {atom: ring.sets.elimination, capability: apply}
  - {atom: lin.pivot.product, capability: apply}
  - {atom: lin.pivot.invertible, capability: apply}
  - {atom: lin.pivot.det, capability: apply}
---

You have to solve $Av = b$ for a thousand different right sides $b$, always with the same matrix

$$A = \begin{pmatrix} 2 & 1 & 1 \\ 4 & 3 & 3 \\ 8 & 7 & 9 \end{pmatrix} .$$

Must you eliminate a thousand times? The steps on the left side are always the same. So it should be enough to go through them once and to write them down. Let us do it. We clear downwards only, multiply no row by a factor, and stop when the matrix is triangular.

Subtract $2$ times the first row from the second, and $4$ times the first row from the third. Then subtract $3$ times the new second row from the third.

$$\begin{pmatrix} 2 & 1 & 1 \\ 4 & 3 & 3 \\ 8 & 7 & 9 \end{pmatrix} \to \begin{pmatrix} 2 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 3 & 5 \end{pmatrix} \to \begin{pmatrix} 2 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 2 \end{pmatrix} = U$$

We have written down three numbers, the *multipliers* $2$, $4$ and $3$. Put each of them [in the place where it has made a zero][^places], and ones on the diagonal.

$$L = \begin{pmatrix} 1 & 0 & 0 \\ 2 & 1 & 0 \\ 4 & 3 & 1 \end{pmatrix}$$

[^places]: ![places]
  Below the diagonal stand the multipliers, each where it made a zero. On and above it stands what is left of $A$. So the whole record takes no more space than $A$ did.

:::pause
Compute $LU$. Why does it come out like this?
+++
It is $A$. Look at the rows. The third row of $A$ has lost $4$ times the first and $3$ times the second row of $U$, and what was left is the third row of $U$. So $A_3 = 4U_1 + 3U_2 + U_3$, where $A_i$ and $U_i$ are the $i$-th rows. The coefficients are the third row of $L$.
:::

The point is that one always subtracts rows that are already finished, that is, rows of $U$. So the multipliers can be written into $L$ just as they are.

:::atom lin.pivot.lu | Two triangular factors
An *LU factorisation* of a square matrix $A$ over a field is an equation $A = LU$. Here $L$ and $U$ are square of the same size, $L$ has ones on the diagonal and zeros above it, and $U$ has zeros below the diagonal.
:::

Now to the thousand right sides. Instead of $LUv = b$ solve first $Lw = b$ and then $Uv = w$. For $b = (4, 10, 24)$ the first system gives from top to bottom $w_1 = 4$, $w_2 = 10 - 2 \cdot 4 = 2$ and $w_3 = 24 - 4 \cdot 4 - 3 \cdot 2 = 2$. The second gives from bottom to top $v_3 = 1$, $v_2 = 1$, $v_1 = 1$.

::drills multipliers

With $n$ equations for $n$ unknowns the two triangular systems together take $n^2$ multiplications and divisions. The elimination takes about $\frac13 n^3$. For $n = 1000$ that is more than three hundred times as much, and it is done only once.

## Where it breaks down

:::write guess short | A guess
Can every invertible matrix be written as $LU$ in this way? If not, what could go wrong, and could one see it in the matrix before one begins?
:::

:::atom lin.pivot.blocked | An invertible matrix without factors
The matrix $W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has no LU factorisation, over any field.
:::

:::atom lin.pivot.blocked.proof | Look at the first column
Let $a$ be the top left entry of $U$ and $x$ the lower left entry of $L$. The first column of $LU$ is $\begin{pmatrix} a \\ xa \end{pmatrix}$. It should be $\begin{pmatrix} 0 \\ 1 \end{pmatrix}$. But if $a = 0$, then $xa = 0$.
:::

The diagonal entry with which one clears a column is called the *pivot*. In the elimination the first pivot is $0$, and no multiple of $0$ clears the $1$ below it. The same can happen later, when a zero turns up on the diagonal. Can one see from $A$ whether this will happen?

:::pause
Follow [the blocks in the upper left corner][^blocks] through the elimination. Which steps, if any, change the determinant of the block with $k$ rows and $k$ columns?
+++
None. We only subtract multiples of higher rows from lower rows. If the lower row lies in the block, the higher one does too, and the determinant of the block stays as it is. If the lower row lies outside, the block does not change at all. In the example the determinants are $2$, $2$ and $4$, before and after.
:::

[^blocks]: ![blocks]
  The three upper left blocks of $A$, with one, two and three rows.

At the end the block is triangular, and its determinant is the product of the first $k$ pivots. So, as long as no pivot is $0$, the determinants of the blocks, the *leading principal minors*, determine the pivots in advance.

:::atom lin.pivot.lu-minors | The test
Let $A$ be an invertible $n$ by $n$ matrix over a field, and let $\Delta_k$ be the determinant of the block in its first $k$ rows and columns. Put $\Delta_0 = 1$.

- $A$ has an LU factorisation exactly when $\Delta_1, \ldots, \Delta_n$ are all different from $0$.
- In this case $L$ and $U$ are determined by $A$, and the diagonal entries of $U$ are $\Delta_k / \Delta_{k-1}$.
:::

:::aloud
$\Delta_k$ | delta k
$u_{11}$ | u one one
:::

:::atom lin.pivot.lu-minors.proof | Why the test works
Suppose that $A = LU$. The upper left block of $A$ is the product of the blocks of $L$ and $U$, so $\Delta_k = u_{11} \cdots u_{kk}$. Since $A$ is invertible, $\Delta_n \neq 0$. So no $u_{ii}$ is $0$, and no $\Delta_k$ either.

Conversely, let all $\Delta_k$ be different from $0$, and suppose that the first $k$ columns have been cleared below the diagonal. The next block is now triangular, and its determinant is still $\Delta_{k+1} \neq 0$. So its last diagonal entry, the next pivot, is not $0$, and the elimination can go on. At the end the multipliers give $L$, as in the example.

That there is only one pair $L$, $U$ will follow below, from three factors.
:::

:::recall guess
What did you expect to go wrong? Would your test have noticed a zero that turns up only at the second step?
:::

:::pause
For which $t$ does the matrix with the rows $(1, 2, 1)$, $(2, t, 3)$, $(1, 1, 1)$ have an LU factorisation? Its determinant is $1$ for every $t$.
+++
The minors are $1$, $t - 4$ and $1$. So it has one for all $t$ except $4$.
:::

::live lin-pivot/own-lu

::drills corner-blocks

## Exchange rows

Take $t = 4$, and call this matrix $A$. After the first column we have

$$\begin{pmatrix} 1 & 2 & 1 \\ 0 & 0 & 1 \\ 0 & -1 & 0 \end{pmatrix}, \qquad \text{with the multipliers } 2 \text{ and } 1 .$$

The second pivot is $0$. Exchange the last two rows, and we are done. But what is $L$ now? The multipliers $2$ and $1$ belong to the rows that they changed. So [they must be exchanged too][^along].

$$\begin{pmatrix} 1 & 2 & 1 \\ 1 & 1 & 1 \\ 2 & 4 & 3 \end{pmatrix} = \begin{pmatrix} 1 & 0 & 0 \\ 1 & 1 & 0 \\ 2 & 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 2 & 1 \\ 0 & -1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$$

[^along]: ![along]
  The record before and after the exchange. The multipliers, in the shaded places, move together with their rows.

On the left stands not $A$ but $A$ with its rows in another order. This is $PA$, where $P$ is a *permutation matrix*. It has exactly one $1$ in each row and in each column, and zeros elsewhere. The $1$ in row $i$ of $P$ says which row of $A$ becomes row $i$ of $PA$.

:::atom lin.pivot.permuted-lu | With exchanges it always works
Let $A$ be an invertible matrix over a field. There is a permutation matrix $P$ such that $PA$ has an LU factorisation. There may be several such $P$.
:::

:::atom lin.pivot.permuted-lu.proof | One column after another
The first column of $A$ is not zero, because $A$ is invertible. Bring a nonzero entry to the top and clear the column below it. What remains to be done concerns a matrix $S$ with one row and one column less. Again $S$ is invertible, since $\det A$ is, up to the sign, the pivot times $\det S$. So $S$ can be treated in the same way. If its rows are exchanged on the way, exchange the multipliers in front of them too.
:::

:::pause
There are two orders of the rows $(1, 0)$ and $(1, 1)$. Which of them have an LU factorisation?
+++
Both. The top left entry is $1$ in either case, and the determinant is $1$ or $-1$. So both minors are different from $0$. One is free to choose the pivot, and in numerical work with real numbers one takes, among the entries that are still available in the column, the one with the largest absolute value, because small pivots make rounding errors grow.
:::

::live lin-pivot/own-lu show=orders

## The determinant is a by-product

Adding a multiple of one row to another leaves the determinant as it is. Exchanging two rows changes its sign. And the determinant of a triangular matrix is the product of its diagonal entries. So

$$\det A = \pm \, u_{11} u_{22} \cdots u_{nn} ,$$

with $+$ for an even number of exchanges and $-$ for an odd number. In the example with $t = 4$ there was one exchange, and $-(1 \cdot (-1) \cdot 1) = 1$.

::drills exchanges

## Three factors

The two factors are not treated alike: $L$ has ones on the diagonal, and $U$ has the pivots there. Go back to the first matrix $A$ and take the pivots out.

$$\begin{pmatrix} 2 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 2 \end{pmatrix} = \begin{pmatrix} 2 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 2 \end{pmatrix} \begin{pmatrix} 1 & \frac12 & \frac12 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}$$

So $A$ is a product of three factors: a lower triangular one with ones on the diagonal, a diagonal one with the pivots, and an upper triangular one with ones on the diagonal. From now on $U$ stands for this last factor. These are [the three shapes][^shapes].

[^shapes]: ![shapes]
  The shaded places and the dots may hold any numbers. The empty places hold $0$, and a $1$ stands where it is written.

:::atom lin.pivot.ldu-unique | Only one way
Let $A$ be invertible. Then there is at most one way to write $A = LDU$ with $D$ diagonal, $L$ lower and $U$ upper triangular, and ones on the diagonals of $L$ and $U$.
:::

:::atom lin.pivot.ldu-unique.proof | One matrix, seen from both sides
Let $LDU = L'D'U'$ be two such ways. The inverse of a triangular matrix with ones on the diagonal has the same shape, since one finds it by additions in one direction only, and so has a product of two of them. Bring the lower factors to one side and the upper ones to the other:

$$D \cdot UU'^{-1} = L^{-1}L' \cdot D' .$$

On the left all entries below the diagonal are $0$, on the right all entries above it. So both sides are diagonal. On the diagonal stand the entries of $D$ and those of $D'$, so $D = D'$.

Since $A$ is invertible, no diagonal entry of $D$ is $0$. So $UU'^{-1}$ has only zeros off the diagonal, and it is the identity matrix. In the same way $L^{-1}L'$ is the identity matrix.
:::

This also settles the two factors from before. If $A$ is invertible and $A = LU$, take the pivots out of $U$. None of them is $0$, since their product is $\det A$. Then $L$, the pivots and the rest are determined by $A$.

:::pause
Let $A = LDU$ be invertible and symmetric, so that reflecting it in the diagonal does not change it. What does uniqueness say about $L$ and $U$?
+++
Write $M^t$ for the reflected matrix. Reflection reverses products, so $A = A^t = U^tDL^t$. Here $U^t$ is lower and $L^t$ upper triangular, with ones on the diagonal. There is only one such way to write $A$, so $U = L^t$. For a symmetric matrix it is enough to keep $L$ and $D$.
:::

What if $A$ is not invertible? For $n \ge 2$ the zero matrix is $L \cdot 0 \cdot U$ for many $L$ and $U$. So the factors need not be unique, and there can be factors although all minors are $0$.

:::atom lin.pivot.ldu-unique-iff | Exactly when the factors are unique
Let $A = LDU$ be such a factorisation of an $n$ by $n$ matrix, and let $d_1, \ldots, d_n$ be the diagonal entries of $D$. It is the only one for $A$ exactly when $d_1, \ldots, d_{n-1}$ are all different from $0$. The last entry $d_n$ may be $0$.
:::

If $d_1, \ldots, d_{n-1}$ are not $0$, the proof above still works, because an entry off the diagonal always meets one of these. If $d_k = 0$ for some $k < n$, then row $k$ of $DU$ is zero. So it does not matter how often it is added to row $k + 1$, and $L$ can be changed there. For the last row there is no row below, and so $d_n$ does no harm.

This is about three factors. If a pivot is $0$, one cannot always take the pivots out of $U$. But for two factors the same condition decides: $A = LU$ is the only way exactly when the first $n - 1$ diagonal entries of $U$ are all different from $0$. If $u_{kk} = 0$ for some $k < n$, then row $k$ of $U$ begins with $k$ zeros. So one can add it to row $k + 1$, and $U$ stays upper triangular, while $L$ changes. If none of them is $0$, compare two ways $LU = L'U'$. The matrix $M = L'^{-1}L$ has ones on the diagonal and zeros above it, and $MU = U'$ has zeros below the diagonal. Go through the columns of $U$ from left to right: they show that $M$ has zeros below the diagonal too.

::drills how-many-ways

## With additions alone

So far we have added multiples of higher rows to lower ones, and exchanged rows. Now allow adding a multiple of any row to any other row, and nothing else. How far does one get? The determinant cannot change. For invertible matrices this turns out to be the only limit.

:::atom grp.linear.row-reduction-in-gl | Only the determinant is left
Every invertible matrix $A$ is a product $X \Delta$. Here $\Delta$ is the diagonal matrix with the entries $1, \ldots, 1, \det A$, and $X$ is a product of matrices that add a multiple of one row to another.
:::

How can additions make a pivot $1$? Suppose that there is another row below, and that the first column is not zero. By an addition get a nonzero entry $c$ into the first column of a lower row, if there is none yet. If the pivot is $a$, add $\frac{1 - a}{c}$ times this lower row to the first. Now the pivot is $1$, and it clears its column, above and below. What remains is again invertible, so its first column is not zero either, and one can go on like this until only the last row is left. There no row below can help. But the last diagonal entry must now be the determinant, since all other pivots are $1$. It is not $0$, so it clears the column above it. This turns $A$ into $\Delta$ by additions. Additions can be undone by additions, and so $A = X\Delta$.

Even an exchange can be replaced. Start with two rows $r$ and $s$. Add the second to the first, subtract the first from the second, and add the second to the first:

$$(r, s) \to (r + s, s) \to (r + s, -r) \to (s, -r) .$$

The rows are exchanged, and one of them has got a minus sign. In general one cannot do without it, because an exchange alone changes the sign of the determinant, and additions do not.

:::note
![shears]
The four stages for two rows in the plane. The green arrow is the first row and the red one the second. Each step moves the tip of one arrow parallel to the other arrow, so the area of the parallelogram stays the same.
:::

::drills additions

## What to take with you

- If you do the same computation again and again, separate what is always the same from what changes, and keep a record of the first part.
- Look for a quantity that the steps do not change. Here, for an invertible matrix, the determinants of the corner blocks tell in advance where the elimination will stop.
- To show that factors are unique, bring them to different sides, and use that one matrix then has two shapes.
- When a pivot is $0$, the matrix may still be invertible. Try the rows in another order.

:::write whole-proof proof | Only one way, with nothing in front of you
Let $A$ be an invertible matrix over a field, and let $A = LU = L'U'$. Here $L$ and $L'$ are lower triangular with ones on the diagonal, and $U$ and $U'$ are upper triangular. Prove that $L = L'$ and $U = U'$. You may use that products of triangular matrices of one kind, and inverses if they exist, are again of this kind, and that ones on the diagonal remain ones.
+++ hint
Bring the lower triangular matrices to one side and the upper triangular ones to the other. Why may one do this?
+++
The determinant of a triangular matrix is the product of its diagonal entries, which is $1$ for $L$ and $L'$. So $L$ and $L'$ are invertible. Since $A$ is invertible, so are $U = L^{-1}A$ and $U' = L'^{-1}A$. From $LU = L'U'$ we get

$$L'^{-1}L = U'U^{-1} .$$

The left side is lower triangular with ones on the diagonal. The right side is upper triangular. So this matrix has zeros below and above the diagonal, and ones on it. It is the identity matrix. So $L = L'$ and $U = U'$.
:::

## Problems

::problem x.lin.pivot.last

::problem x.lin.pivot.smaller-index
