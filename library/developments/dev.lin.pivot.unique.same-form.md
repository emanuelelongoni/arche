---
id: dev.lin.pivot.unique.same-form
title: Why does every road lead to the same reduced matrix?
status: draft
mathematics: dev.lin.pivot.unique.same-form/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
commission: same-form in docs/proposals/levels/designs/elimination.yaml
purpose: >-
  For a reader who can bring a matrix into reduced form: why the result does not depend on the steps, because it can be
  read off from the space that the rows span, and how this sorts all matrices of one shape up to row operations.
assumes:
  - {atom: lin.pivot.reduced, capability: apply}
  - {atom: ring.sets.elimination, capability: apply}
  - {atom: lin.pivot.invertible, capability: read}
---

Two people reduce the matrix with the rows $(1, 2, 3)$ and $(3, 4, 5)$. The first subtracts three times the first row from the second. The other subtracts a third of the second row from the first. After one step they have

$$\begin{pmatrix} 1 & 2 & 3 \\ 0 & -2 & -4 \end{pmatrix} \qquad \text{and} \qquad \begin{pmatrix} 0 & \frac23 & \frac43 \\[3pt] 3 & 4 & 5 \end{pmatrix} .$$

These do not look alike. The two go on, each in their own way, and in the end both hold

$$\begin{pmatrix} 1 & 0 & -1 \\ 0 & 1 & 2 \end{pmatrix} .$$

Was that luck? There are infinitely many ways to go on, and nobody can try them all. If the end is always the same, it should be possible to describe it without the road. So let us look for something that no step changes, and then try to recover the reduced matrix from it.

::live lin-pivot/own-road

:::write guess short | A guess
The rows change at each step. What stays the same? Name something that belongs to the matrix at the beginning and also to the matrix at the end.
:::

## What do the steps not change?

A step exchanges two rows, multiplies a row by a number other than $0$, or adds a multiple of one row to another. The rows change. But the new rows are combinations of the old ones, and since each step can be undone, the old rows are also combinations of the new ones.

So one thing that stays is the set of all combinations $c_1R_1 + \cdots + c_mR_m$ of the rows $R_1, \ldots, R_m$ of the matrix. It is called the *row space*. In the example it is [a plane in space][^plane], and all pairs of rows that the two people ever write down lie in this one plane.

[^plane]: ![plane]
  The plane that the rows span. The hollow points are the rows at the beginning, the dark ones the rows at the end. The thin lines are the combinations of the two dark ones in which at least one of the two coefficients is an integer.

:::pause
Can you tell from the row space how many rows the matrix has?
+++
No. One can add a row of zeros, or repeat a row, and the space of combinations is the same. So we must compare matrices of one shape.
:::

::drills what-stays

## Find the pivots in the space

Take a combination of the rows of the reduced matrix above.

$$c_1(1, 0, -1) + c_2(0, 1, 2) = (c_1, \; c_2, \; -c_1 + 2c_2)$$

If $c_1 \neq 0$, the first nonzero entry stands in place $1$. If $c_1 = 0$ and $c_2 \neq 0$, it stands in place $2$. It never stands in place $3$. And $1$ and $2$ are the columns of the pivots.

:::atom lin.pivot.first | Where vectors of the row space begin
Let $R$ be reduced. The places at which nonzero vectors of its row space have their first nonzero entry are exactly the pivot columns of $R$.
:::

:::atom lin.pivot.first.proof | Nothing cancels the first entry
Each nonzero row of $R$ is a vector of the row space, and it begins at its pivot. So every pivot column occurs.

Conversely, take a combination that is not zero. Among the nonzero rows that really occur in it, let $R_i$ be the highest. [All the others begin further to the right][^stairs]. So up to the pivot column of $R_i$ only the multiple of $R_i$ counts, and the combination begins at this pivot.
:::

[^stairs]: ![stairs]
  A reduced matrix with three pivots. Shaded places may hold any numbers, empty ones hold $0$. The dark line is the *staircase*: each row begins further to the right than the row above it. In a combination without the first row, everything before the second pivot is $0$.

So the pivot columns can be seen in the row space alone. Two reduced matrices with the same row space have the same pivot columns.

## Find the rows in the space

Look at the combination $(c_1, c_2, -c_1 + 2c_2)$ once more. The two coefficients can be read off: they stand in the pivot columns. The reason is that each pivot is $1$ and is the only nonzero entry of its column.

:::pause
Let $R$ be reduced, with the pivot columns $p_1 < \cdots < p_r$. Which vectors of the row space have a $1$ in column $p_1$ and a $0$ in the columns $p_2, \ldots, p_r$?
+++
Only the first row $R_1$. The entry of $c_1R_1 + \cdots + c_rR_r$ in column $p_k$ is $c_k$, so $c_1 = 1$ and all other $c_k$ are $0$.
:::

:::aloud
$p_1 < \cdots < p_r$ | p one less than p two, and so on, up to p r
:::

::live lin-pivot/own-road show=combine

This is what we were looking for. For $i \le r$, the $i$-th row of $R$ is the only vector of the row space that has a $1$ in the $i$-th pivot column and a $0$ in the other pivot columns. The other rows are zero. So the space and the shape describe the matrix, and there is no word in this about steps.

:::atom lin.pivot.unique | The row space decides
Two reduced matrices of the same shape with the same row space are equal.
:::

:::atom lin.pivot.unique.proof-by-pivot-columns | Read the matrix off its row space
Let $R$ and $S$ be reduced matrices of the same shape, with the same row space. The pivot columns are the places where vectors of this space begin. So they are the same for $R$ and $S$, say $p_1 < \cdots < p_r$.

The row $S_i$ is a vector of the space, so $S_i = c_1R_1 + \cdots + c_rR_r$. In column $p_k$ this has the entry $c_k$. But $S_i$ has a $1$ in column $p_i$ and a $0$ in the other pivot columns. So $S_i = R_i$.

All further rows are zero in both matrices.
:::

Now go back to the two people. Their matrices have the same row space at every moment, so they must end with the same reduced matrix.

:::recall guess
There are several good answers, for instance the shape, the rank, the solutions of $Av = 0$ or the combinations of the rows. Would the thing that you named also be enough to recover the reduced matrix?
:::

::drills from-the-space

## A second proof

One can also compare the two matrices column by column.

:::atom lin.pivot.unique.proof | Look at the first difference
Suppose that $R$ and $S$ are reduced, have the same shape and the same row space, and are different. Take the first column in which they differ.

If this column has a pivot in both matrices, it consists of a $1$ and zeros. The $1$ stands in the first row that is zero in all earlier columns. In the earlier columns $R$ and $S$ agree, so this is the same row for both. The columns are equal.

If the column has no pivot in $R$, look at a row $S_i$. It is a combination of the rows of $R$. Only those rows of $R$ matter that are not $0$ in this column. Their pivots stand in earlier columns. There the coefficients can be read off, and since $R$ and $S$ agree there, they are $1$ for $R_i$ and $0$ for the others. If $R_i$ is $0$ in this column, they are all $0$. So $S_i$ has the same entry in this column as $R_i$. If the column has no pivot in $S$, exchange the roles of $R$ and $S$.

So there is no first difference.
:::

The first proof answers the question what the reduced matrix *is*. The second does not. But its method, to look at the first place where two things differ, needs no idea of what they are. It is a good tool when you suspect that something is unique and cannot yet describe it.

## One matrix for the whole road

A road may have many steps. Each of them is a multiplication from the left by a matrix, namely the one that the same step makes from the identity matrix. This matrix is invertible, since the step can be undone. And a product of invertible matrices is invertible. So all steps together are one multiplication $B = PA$. Conversely, each multiplication by an invertible matrix can be reached by steps.

:::atom ring.sets.elementary | Steps and invertible matrices
Let $A$ and $B$ be matrices of the same shape over a field, with $m$ rows. Row operations can turn $A$ into $B$ exactly when $B = PA$ for some invertible matrix $P$ with $m$ rows.
:::

For if $B = PA$, the rows of $B$ are combinations of the rows of $A$, and since $A = P^{-1}B$, also the other way round. So $A$ and $B$ have the same row space, and they can be brought to the same reduced matrix. Go down the road from $A$, and then back up the road from $B$.

:::note
![steps]
The six invertible matrices with two rows over the field with two elements. A dark square is a $1$. A solid line adds one row to the other, a dashed line exchanges the rows. The shaded matrix is the reduced one, and a road leads to it from each of the others.
:::

::drills one-road

If row operations can turn $A$ into $B$, the two are called *row equivalent*. This is an equivalence relation, since roads can be joined and can be walked back. So it sorts all matrices of one shape into classes. In each class one matrix stands out.

:::atom ring.sets.row-representatives | One reduced matrix in each class
Every matrix over a field is row equivalent to exactly one reduced matrix.
:::

There is at least one, because elimination comes to an end. There is at most one, because all matrices of a class have the same row space, and this decides the reduced matrix. Over the field with two elements we can [see all classes][^classes] of matrices with two rows and two columns.

[^classes]: ![classes]
  The $16$ matrices with entries $0$ and $1$. A dark square is a $1$. Each line is a class, and its first matrix is the reduced one.

:::pause
Which of these three matrices with rational entries can be turned into one another by row operations?

$$\begin{pmatrix} 1 & 2 & 3 \\ 2 & 4 & 7 \end{pmatrix}, \qquad \begin{pmatrix} 1 & 2 & 0 \\ 1 & 2 & 5 \end{pmatrix}, \qquad \begin{pmatrix} 1 & 2 & 3 \\ 2 & 5 & 7 \end{pmatrix}$$
+++
Reduce them. The first two both end with the rows $(1, 2, 0)$ and $(0, 0, 1)$. The third ends with $(1, 0, 1)$ and $(0, 1, 1)$. So the first two can be turned into one another, and the third into neither of them. To get from the first to the second, reduce the first, and then go backwards along the road on which the second was reduced.
:::

::drills sort-matrices

One might think that *two matrices of the same shape and the same rank are row equivalent*. This is false. The matrices $(1 \;\; 0)$ and $(0 \;\; 1)$ have one row and rank $1$. Each of them is reduced, and they are different. Row operations see more than the rank.

## Which conditions were needed?

Suppose one may stop at any matrix in which the zero rows come last and each other row begins further to the right than the one above it. Then the result can depend on the road. The rows $(1, 2, 3)$ and $(0, -2, -4)$ from the beginning have this shape. The other person can exchange the rows and stop at $(3, 4, 5)$ and $(0, \frac23, \frac43)$. The places where the rows begin are still determined by the row space, because the proof used only the staircase. The rows themselves are not. To fix them we needed two more things: each pivot is $1$, and it is alone in its column.

To make each pivot $1$, we divide by it. In a field this is always possible. Among the integers it is not: the matrix $(2)$ cannot be turned into $(1)$.

::drills stop-early

## What to take with you

- If a result seems not to depend on the way, look for something that no step changes, and describe the result by it.
- A choice of *one* representative in each class turns the question "are these two equivalent?" into a computation, if one can compute the representative: bring both to the chosen form and compare.
- Ask what each condition in a definition is good for. The staircase fixes the pivot columns. That each pivot is $1$ and alone in its column fixes the rows.
- To prove that two things are equal, you may look at the first place where they differ.

:::write whole-proof proof | One reduced matrix, with nothing in front of you
Let $R$ and $S$ be reduced matrices of the same shape over a field, and suppose that the combinations of the rows of $R$ are the same vectors as the combinations of the rows of $S$. Prove that $R = S$.
+++ hint
In which columns can a nonzero vector of this space have its first nonzero entry? What are the entries of a combination of the rows of $R$ in the pivot columns?
+++
Let $R_1, \ldots, R_r$ be the nonzero rows of $R$, with the pivot columns $p_1 < \cdots < p_r$. Take a combination $c_1R_1 + \cdots + c_rR_r$ that is not zero, and let $i$ be the first index with $c_i \neq 0$. The rows below $R_i$ begin further to the right. So the combination begins in column $p_i$. And each row $R_i$ begins there itself. So the pivot columns are the places where nonzero vectors of the space begin. The same holds for $S$, so $R$ and $S$ have the same pivot columns, and the same number $r$ of nonzero rows.

The pivot of $R_k$ is $1$ and is the only nonzero entry in its column. So $c_1R_1 + \cdots + c_rR_r$ has the entry $c_k$ in column $p_k$. Now $S_i$ is such a combination. In column $p_i$ it has a $1$, and in the other pivot columns a $0$. So $c_i = 1$, all other coefficients are $0$, and $S_i = R_i$. The other rows are zero in both matrices.
:::

## Problems

::problem x.lin.pivot.reduced-forms
