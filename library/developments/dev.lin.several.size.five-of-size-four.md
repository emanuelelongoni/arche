---
id: dev.lin.several.size.five-of-size-four
title: How large can a commuting family be?
status: draft
commission: the reading "how-large-can-commuting-family" of the inquiry "several" in docs/proposals/levels (issue 1651)
checks: dev.lin.several.size.five-of-size-four/checks/
mathematics: dev.lin.several.size.five-of-size-four/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Any two diagonal matrices commute. For size four this gives four linearly independent matrices, each two of which commute. Another family are the powers $1, T, T^2, \dots$ of one matrix. By the theorem of Cayley and Hamilton $T^4$ is a combination of the smaller powers, and so there are again at most four independent ones.

Can there be five?

:::write guess line | Write your guess
What is the largest number of independent matrices of size four, any two of which commute? And of size ten?
:::

## Products that are zero

Let $E_{ij}$ be the matrix that has $1$ in the row $i$ and the column $j$ and $0$ elsewhere. The product $E_{ij}E_{kl}$ is $E_{il}$ if $j = k$, and $0$ otherwise.

:::pause
When do $E_{ij}$ and $E_{kl}$ commute, if $(i, j) \ne (k, l)$? Compare the two products.
+++
The products are $E_{il}$ or $0$, and $E_{kj}$ or $0$. If both are $0$, the matrices commute. This is so if $j \ne k$ and $l \ne i$. If at least one of them is not $0$, they are different, since $E_{il} = E_{kj}$ with $j = k$ and $l = i$ would mean that $i = k$ and $j = l$.
:::

So one has to choose places so that no column number of one is the row number of another. Try it. Each chosen place stands for one matrix. The identity commutes with everything, so one may always add it.

::live lin-several/cells

There is room for five. Take [the block in the upper right corner][^corner], with the rows $1, 2$ and the columns $3, 4$. No number is a row number and a column number of the block at the same time, and so *all products of two matrices of this block are zero*. The four $E_{ij}$ of the block and the identity are $4 + 1$ independent matrices.

[^corner]: ![corner]
  Size four and size five. The matrices with entries only in the block, and the multiples of the identity, commute with each other.

:::pause
How many independent matrices does this give for size $n$, with $k$ rows and $n - k$ columns in the block? For which $k$ is it the most?
+++
$k(n - k) + 1$. Since $4k(n - k) = n^2 - (n - 2k)^2$, the product is largest if $k$ and $n - k$ are equal or differ by $1$, that is, for $k = \lfloor \frac n2 \rfloor$ or $k = \lceil \frac n2 \rceil$. So the largest number is

$$\Bigl\lfloor \frac{n^2}4 \Bigr\rfloor + 1 .$$

For $n = 4$ this is $5$, and for $n = 10$ it is $26$.
:::

For large $n$ this is much more than $n$. *The dimension of such a family is about a quarter of the dimension of the space of all matrices.*

:::recall guess
This was your guess:
:::

Is there something still better? Not among the diagonalisable matrices. If they commute, they share a basis of eigenvectors, so in this basis all of them are diagonal, and there are at most $n$ independent ones. So a family with more than $n$ independent matrices must contain some that are not diagonalisable. For such families we need another common form.

::drills count

## A common triangle

An operator that commutes with $T$ [keeps the eigenspaces of $T$](/read/dev.lin.several.shared.four-numbers-of-yours). If the operators are not diagonalisable, this no longer gives a basis of eigenvectors. But over the complex numbers it still gives one common eigenvector.

:::pause
Let $V \ne \{0\}$ have finite dimension over $\mathbb{C}$, and let any two operators of a family commute. Why do they have a common eigenvector?
+++
If each operator of the family multiplies all vectors by a number, every vector other than $0$ will do. If not, take some $T$ that is not a multiple of the identity. Over $\mathbb{C}$ it has an eigenvalue, and the eigenspace $E$ is neither $\{0\}$ nor all of $V$. All the others keep it, and they commute there too. So one can go on in $E$, with a smaller dimension. On a line, at the latest, every vector other than $0$ will do.
:::

Let $v_1$ be this common eigenvector. The operators also act on $V$ modulo the line of $v_1$, where vectors count as equal if they differ by a multiple of $v_1$, and there they commute as well. So there is a common eigenvector there, the class of some $v_2$. This means that each operator sends $v_2$ to a combination of $v_1$ and $v_2$. If one goes on in this way, one gets a basis in which *all* matrices are upper triangular.

:::atom lin.second.flag | A common triangle
Let $V$ be a vector space of finite dimension $n \ge 1$ over a field $K$, and let $\mathcal F$ be a set of operators on $V$ that commute with each other. Suppose that the characteristic polynomial of each of them is a product of factors of degree one over $K$. Then there is a basis of $V$ in which all operators in $\mathcal F$ have upper triangular matrices.
:::

The proof is the same. Here the condition gives the eigenvalues, and it passes to the eigenspaces and to the quotient, because the characteristic polynomials there divide the old ones. Over the complex numbers it is always satisfied. For real matrices we may use the complex numbers too, [without changing the count][^field].

[^field]: Real matrices that are independent over $\mathbb{R}$ remain independent over $\mathbb{C}$: take the real and the imaginary part of a relation. One can pass from any field to a larger one in which all polynomials split, its algebraic closure. Independence says that some determinant formed from the entries is not $0$, and this does not depend on the field.

## Two rooms that are too small

Let $A$ be a space of matrices of size $n$, any two of which commute. We may assume that all of them are upper triangular. A change of the basis alters neither the commuting nor the dimension. We show by induction on $n$ that the dimension of $A$ is at most

$$\begin{gathered} a_n = \Bigl\lfloor \frac{n^2}4 \Bigr\rfloor + 1, \\ a_1, a_2, a_3, \dots = 1,\ 2,\ 3,\ 5,\ 7,\ 10,\ 13,\ \dots \end{gathered}$$

:::pause
By how much does this number grow from $n - 1$ to $n$? What becomes of an upper triangular matrix, and of a product of two, if one removes the first row and the first column?
+++
It grows by $1, 1, 2, 2, 3, 3, \dots$, that is, by $\lfloor \frac n2 \rfloor$. For $n = 2m$ this is $m^2 - m(m - 1) = m$, and for $n = 2m + 1$ it is $m(m + 1) - m^2 = m$.

In the first column of an upper triangular matrix there is only $0$ below the first entry. So in the product the first row has no influence on the others. The smaller matrices are multiplied just as the large ones, and so they commute as well.
:::

For $n = 1$ all matrices together have the dimension $1 = a_1$. Let $n \ge 2$, and let the bound be known for $n - 1$. Suppose that the dimension of $A$ were at least $a_n + 1$. Remove the first row and the first column. What remains is a commuting space of size $n - 1$, with at most the dimension $a_{n - 1}$. The dimension of $A$ is that of what remains plus that of the space $R$ of all matrices in $A$ that become $0$. So the dimension of $R$ is at least

$$a_n + 1 - a_{n - 1} = \Bigl\lfloor \frac n2 \Bigr\rfloor + 1 .$$

A matrix in $R$ has [entries only in its first row][^delete]. In the same way one can remove the last row and the last column. So the space $C$ of the matrices in $A$ that have entries only in the last column has at least this dimension too.

[^delete]: ![delete]
  A matrix in $R$ is $0$ outside its first row, and one in $C$ is $0$ outside its last column.

:::pause
Let $X \in R$ have the first row $x$, and let $Y \in C$ have the last column $y$, with $n \ge 2$. Calculate $XY$ and $YX$. What does it mean that they are equal?
+++
$XY$ has only one entry that can be other than $0$, the number $xy = x_1y_1 + \dots + x_ny_n$ in the upper right corner. For $YX$ one needs the last row of $X$, and this is $0$. So $YX = 0$, and $XY = YX$ says that $xy = 0$.
:::

So every row from $R$ vanishes on every column from $C$. But [a space of rows that vanish on a space of columns](/read/dev.lin.dual.annihilator.equations-of-a-subspace) has at most the complementary dimension: together the two dimensions are at most $n$. On the other hand each is at least $\lfloor \frac n2 \rfloor + 1$, and together this is more than $n$. *There is no room for both.* So $A$ cannot be that large, and the proof is complete.

:::atom lin.further.commuting-bound | The largest commuting families
Let $K$ be a field, $n \ge 1$, and let $A$ be a space of matrices of size $n$ over $K$, any two of which commute. Then

$$\dim A \le \Bigl\lfloor \frac{n^2}4 \Bigr\rfloor + 1 .$$

For every $n$ there is such a space for which equality holds.
:::

Issai Schur proved the theorem over the complex numbers in 1905, and Nathan Jacobson over every field in 1944. The proof given here follows a note by Maryam Mirzakhani from 1998. In a mere set of commuting matrices there are also at most so many independent ones, for the combinations of commuting matrices commute, and one can take the space of all of them.

::drills bound

:::write rows proof | The heart of the proof, from memory
Let $n \ge 2$. Let $R$ be a space of matrices of size $n$ that have entries only in the first row, and $C$ a space of matrices that have entries only in the last column. Suppose that $XY = YX$ for all $X \in R$ and $Y \in C$. Show that $\dim R + \dim C \le n$.
+++ hint
What is $XY$, and what is $YX$? How many conditions do the rows from $R$ put on a column?
+++
Let $x$ be the first row of $X$ and $y$ the last column of $Y$. $XY$ has the number $xy$ in the row $1$ and the column $n$, and $0$ elsewhere. Every entry of $YX$ is an entry of $y$ times an entry of the last row of $X$. Because of $n \ge 2$ this row is not the first one, so it is $0$, and $YX = 0$. So $xy = 0$.

The columns $y$ with $xy = 0$ for all rows $x$ of matrices in $R$ are the solutions of a homogeneous linear system. Take a basis of the rows. This gives $\dim R$ independent equations for $n$ unknowns, and the solutions form a space of the dimension $n - \dim R$. All columns of matrices in $C$ lie in it. So $\dim C \le n - \dim R$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- At most $\lfloor \frac{n^2}4 \rfloor + 1$ matrices of size $n$ can be independent if any two of them commute, over every field. This number is reached by the identity and a block in the corner.
- In the block all products are $0$. That is why so many matrices commute there.
- Diagonalisable matrices of size $n$ that commute give at most $n$ independent ones, and so do the powers of one matrix.
- Commuting operators on a space of finite dimension other than $\{0\}$ have a common eigenvector if their characteristic polynomials split, and even a common triangular form.
- The bound comes from a lack of room: a space of rows and a space of columns whose products are all $0$ have together at most the dimension $n$.
:::

## Problems

:::write full proof | Nothing can be added
A commuting space $A$ of matrices of size $n$ is called *full* if every matrix that commutes with all matrices in $A$ is already in $A$. So one cannot add anything to it.

(a) Show that the space of the diagonal matrices is full.

(b) Let $1 \le k < n$. Show that the multiples of the identity and the matrices with entries only in the rows $1, \dots, k$ and the columns $k + 1, \dots, n$ together span a full space.

(c) Must a full space be one of the largest?
+++ hint
$XE_{ij}$ has only one column that can be other than $0$. Which column of $X$ stands in it? $E_{ij}X$ has only one row. Compare them for all $E_{ij}$ in the space.
+++
$XE_{ij}$ has the $i$-th column of $X$ in the column $j$, and $E_{ij}X$ has the $j$-th row of $X$ in the row $i$. All other entries are $0$. If the two are equal, then $x_{ri} = 0$ for $r \ne i$ and $x_{jc} = 0$ for $c \ne j$, and in the place $(i, j)$ we see $x_{ii} = x_{jj}$.

(a) Let $X$ commute with all $E_{ii}$. Then $x_{ri} = 0$ for all $r \ne i$. So $X$ is diagonal.

(b) All matrices in the space commute with each other. Let $X$ commute with all $E_{ij}$ with $i \le k < j$. Then the columns $1, \dots, k$ of $X$ are $0$ outside the diagonal, and so are the rows $k + 1, \dots, n$. Off the diagonal only the entries $x_{rc}$ with $r \le k < c$ remain. And $x_{ii} = x_{jj}$ for all $i \le k < j$ means that all diagonal entries are equal. So $X$ lies in the space.

(c) No. The diagonal matrices are a full space of the dimension $n$, and for $n \ge 4$ this is less than $\lfloor \frac{n^2}4 \rfloor + 1$. In (b) too the dimension $k(n - k) + 1$ depends on $k$ if $n \ge 4$. *That nothing can be added does not mean that one could not have done better from the beginning.*
:::
