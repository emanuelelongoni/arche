---
id: dev.lin.nearest.form.perpendicular-to-itself
title: What does a form say without lengths?
status: draft
commission: the reading "what-form-say-without-lengths" of the inquiry "nearest" in docs/proposals/levels (issue 1297)
checks: dev.lin.nearest.form.perpendicular-to-itself/checks/
mathematics: dev.lin.nearest.form.perpendicular-to-itself/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Two arrows in the plane, $(x_1, x_2)$ and $(y_1, y_2)$, are perpendicular exactly if $x_1y_1 + x_2y_2 = 0$. No angle has to be measured. One multiplies and adds.

But then one can do it with other numbers too. Take lists of zeros and ones, and calculate with $1 + 1 = 0$. Is $(1, 1)$ perpendicular to $(1, 1)$?

$$1 \cdot 1 + 1 \cdot 1 = 1 + 1 = 0 .$$

It is. This list is perpendicular *to itself*. And which lists of length two are perpendicular to $(1, 1)$? Only $(0, 0)$ and $(1, 1)$. So the line of $(1, 1)$ is its own perpendicular line.

This cannot be drawn. What is left of geometry in such a world? More than one thinks. Lists of this kind find the errors in messages.

:::write guess line | Write your guess
Take lists of zeros and ones of length $5$, and among them a subspace $U$ with $4$ lists. How many of the $32$ lists are perpendicular to all lists in $U$? (Multiply place by place and add, with $1 + 1 = 0$.) Does this depend on $U$?
:::

## A number for two vectors

What did we use? For two vectors there is a number, and it is linear in each of them.

:::atom lin.nearest.form | Bilinear forms
Let $V$ be a vector space over a field $K$. A *bilinear form* on $V$ is a map $b \colon V \times V \to K$ that is linear in each of its two arguments when the other is kept fixed. It is *symmetric* if $b(v, w) = b(w, v)$ for all $v, w$. It is *alternating* if $b(v, v) = 0$ for all $v$.

Let $b$ be symmetric or alternating. Vectors $v, w$ are *perpendicular* for $b$ if $b(v, w) = 0$. Then also $b(w, v) = 0$. For a subspace $U$ of $V$ put

$$U^\perp = \{ v \in V : b(v, u) = 0 \text{ for } u \in U \} .$$

This is a subspace. The form is *nondegenerate* if $V^\perp = \{0\}$, that is, if only the zero vector is perpendicular to everything. It is nondegenerate on a subspace $U$ if $U \cap U^\perp = \{0\}$.
:::

:::aloud
$U^\perp$ | U perp
$V \times V$ | V cross V
$U \cap U^\perp$ | the intersection of U and U perp
:::

(In an alternating form $b(w, v) = -b(v, w)$. This follows from $b(v + w, v + w) = 0$.)

The best known example is $x_1y_1 + \dots + x_ny_n$ on $K^n$, the *standard form*. It is nondegenerate over every field: the product of $x$ with the unit vector $e_i$ is $x_i$, so a list that is perpendicular to everything is $0$. There are other forms. For $x_1y_2 - x_2y_1$ on $K^2$, over the real numbers [the oriented area][^area] of a parallelogram, every vector is perpendicular to itself.

[^area]: See [Why must an area have a sign?](/read/dev.lin.det.sign.two-squares)

:::pause
Take $b(x, y) = x_1y_2 + x_2y_1$ on the real plane. Which vectors are perpendicular to $(3, 1)$? And which to $(1, 0)$? What does "perpendicular" look like for this form?
+++
$3y_2 + y_1 = 0$: these are the multiples of $(3, -1)$. In general the vectors perpendicular to $(x_1, x_2) \ne 0$ are the multiples of $(x_1, -x_2)$. So the perpendicular line is the [mirror image][^mirror] in the first axis. And the line of $(1, 0)$ is its own mirror image: it is perpendicular to itself.
:::

[^mirror]: ![mirror]
  For this form the two dashed lines are perpendicular to each other, and each axis is perpendicular to itself. On the thin curve $b(v, v) = 2$. Where it meets one dashed line, its direction is that of the other.

::drills forms

::live lin-nearest/own-perp

## A form is a table

A linear map is known if one knows it on a basis. A form is linear in two places.

:::pause
Let $b$ be any bilinear form, not necessarily symmetric, on a space $V$ with a basis $e_1, e_2$. How many numbers must you know, so that you know $b(v, w)$ for all $v, w$?
+++
Four: $b(e_1, e_1)$, $b(e_1, e_2)$, $b(e_2, e_1)$, $b(e_2, e_2)$. For $v = x_1e_1 + x_2e_2$ and $w = y_1e_1 + y_2e_2$ expand: $b(v, w)$ is the sum of all $x_iy_j\,b(e_i, e_j)$. And any four numbers are allowed.
:::

:::atom lin.nearest.gram | A bilinear form is a matrix
Let $V$ be a vector space of finite dimension $n$ over a field $K$ with a basis $e_1, \dots, e_n$. The *Gram matrix* of a bilinear form $b$ in this basis is the matrix $G$ with the entries $b(e_i, e_j)$.

(a) If $x$ and $y$ are the columns of coordinates of $v$ and $w$, then $b(v, w) = x^{\mathsf T}Gy$. Every $n$ by $n$ matrix over $K$ is the Gram matrix of exactly one bilinear form.

(b) Let $P$ be the matrix whose columns are the coordinates of a second basis. The Gram matrix of $b$ in the second basis is $P^{\mathsf T}GP$. So the rank of $G$ does not depend on the basis, and its determinant changes by the factor $(\det P)^2$.

(c) $b$ is symmetric if and only if $G^{\mathsf T} = G$. It is alternating if and only if $G^{\mathsf T} = -G$ and all diagonal entries of $G$ are $0$.

(d) The following are equivalent: $G$ is invertible; no $v \ne 0$ has $b(v, w) = 0$ for all $w \in V$; no $w \ne 0$ has $b(v, w) = 0$ for all $v \in V$; for every linear map $f \colon V \to K$ there is exactly one $v \in V$ with $f(w) = b(v, w)$ for all $w$.
:::

Part (a) is the expansion from before. For (b) put $x = Px^\prime$ and $y = Py^\prime$ into $x^{\mathsf T}Gy$. For (d): the map $b(v, \cdot)$ has the row $x^{\mathsf T}G$, and each row arises from exactly one $x$ exactly if $G$ is invertible.

Part (b) tells tables apart. A square matrix can be the table $A$ of an operator $V \to V$ or the table $G$ of a form. In a new basis the operator has the table $P^{-1}AP$, and the form has $P^{\mathsf T}GP$. *One cannot see from a table what it is a table of. The change of basis tells.*

For example take $G = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, the form with the mirror, and the new basis $(1, 1)$, $(1, -1)$ of the real plane. The new table has the entries $2$ and $-2$ on the diagonal, and $0$ elsewhere. So in the new coordinates the form is $2x_1y_1 - 2x_2y_2$. Read as the table of an operator, the same matrix would become the diagonal matrix with $1$ and $-1$.

::drills gram

## How large is the perpendicular space?

In the space $\mathbb{R}^3$ with the standard form, a line has a perpendicular plane, and a plane has a perpendicular line. The dimensions add up to $3$. In the world of zeros and ones a line of the plane was perpendicular to itself. There too the dimensions add up: $1 + 1 = 2$.

:::pause
Let $u_1, \dots, u_k$ be a basis of $U$ and $e_1, \dots, e_n$ a basis of $V$. Write the numbers $b(u_i, e_j)$ into a table $M$ with $k$ rows and $n$ columns. How do you find $U^\perp$ from $M$? And what does it mean if the rows are dependent?
+++
$v = y_1e_1 + \dots + y_ne_n$ lies in $U^\perp$ exactly if $My = 0$. So $\dim U^\perp = n - \operatorname{rank} M$. If $x_1, \dots, x_k$ is a relation between the rows, then $x_1u_1 + \dots + x_ku_k$ is a vector of $U$ that is perpendicular to all $e_j$, and so to everything. If the form is nondegenerate, this must be $0$. Then the rows are independent, and the rank is $k$.
:::

Here [the row rank is the column rank](/read/dev.lin.rank.rows.thousand-rows) does the work: one table, read in two directions.

:::atom lin.nearest.perp | How large a perpendicular space is
Let $b$ be a symmetric or alternating bilinear form on a vector space $V$ of finite dimension over a field, and let $U$ be a subspace of $V$.

(a) $\dim U + \dim U^\perp = \dim V + \dim(U \cap V^\perp)$.

(b) If $b$ is nondegenerate, then $\dim U + \dim U^\perp = \dim V$ and $(U^\perp)^\perp = U$.

(c) $V = U \oplus U^\perp$ if and only if $U \cap U^\perp = \{0\}$, that is, if and only if $b$ is nondegenerate on $U$.
:::

($V = U \oplus W$ means: each vector of $V$ is $u + w$ with $u \in U$ and $w \in W$, in exactly one way.)

:::aloud
$V = U \oplus W$ | V is the direct sum of U and W
:::

::proofs one-table

This settles the question at the beginning. $U$ has $4 = 2^2$ lists, so its dimension is $2$. So $U^\perp$ has the dimension $3$, and $2^3 = 8$ lists, for *every* such $U$.

You have met the second part of (b) before. [From its equations a subspace comes back complete.](/read/dev.lin.dual.annihilator.equations-of-a-subspace) In finite dimension a nondegenerate form turns each vector $v$ into the linear map $b(v, \cdot)$, and by part (d) of "A bilinear form is a matrix" every linear map $V \to K$ arises once. So $U^\perp$ consists of the equations of $U$, written as vectors. *Such a form makes a space its own dual space.*

::drills sizes

## Do the two make up the whole?

If $b$ is nondegenerate, the dimensions are right. So is every vector a sum of a vector of $U$ and one that is perpendicular to $U$?

:::atom lin.nearest.false-complement | Is a space the sum of a subspace and its perpendicular space?
Let $b$ be a nondegenerate symmetric bilinear form on a vector space $V$ of finite dimension over a field. Then $V = U \oplus U^\perp$ for every subspace $U$ of $V$.
:::

This is false, and the first example of this page shows it. For $U$ the line of $(1, 1)$ we have $U + U^\perp = U$. The two spaces have the right sizes, but they lie on top of each other.

By (c) the only thing that can go wrong is a vector $u \ne 0$ of $U$ that is perpendicular to all of $U$. In particular it is perpendicular to itself. For real numbers and the standard form $b(u, u) = u_1^2 + \dots + u_n^2$ is positive for every $u \ne 0$. Then nothing goes wrong, for any $U$. *What the world of zeros and ones lacks is not the perpendicular. It is the length.*

::live lin-nearest/own-perp show=split

::drills complement

:::write whole-proof proof | One table, read twice
Let $b$ be a symmetric or alternating form on a space $V$ of finite dimension $n$, and $U$ a subspace of dimension $k$. You may use that a matrix and its transpose have the same rank. Prove without looking back:

(a) If $b$ is nondegenerate, then $\dim U + \dim U^\perp = n$.

(b) If $b$ is nondegenerate, then $(U^\perp)^\perp = U$.

(c) If $U \cap U^\perp = \{0\}$, then $V = U \oplus U^\perp$, even if $b$ is degenerate.
+++ hint
(c) What does $U \cap U^\perp = \{0\}$ say about the rows of the table $M$?
+++
Let $u_1, \dots, u_k$ be a basis of $U$, let $e_1, \dots, e_n$ be a basis of $V$, and let $M$ have the entries $b(u_i, e_j)$. The coordinates of the vectors in $U^\perp$ are the solutions of $My = 0$. So $\dim U^\perp = n - \operatorname{rank} M$.

(a) A relation $\sum x_i\,b(u_i, e_j) = 0$ for all $j$ says that $u = \sum x_iu_i$ is perpendicular to all of $V$. So $u = 0$, and all $x_i = 0$. So the $k$ rows are independent, the rank is $k$, and $\dim U^\perp = n - k$.

(b) Each $u \in U$ is perpendicular to all of $U^\perp$. So $U \subseteq (U^\perp)^\perp$. By (a), used for $U^\perp$, the larger space has the dimension $n - (n - k) = k$. So the two are equal.

(c) A relation between the rows gives $u \in U$ that is perpendicular to all of $V$, and in particular to $U$. So $u \in U \cap U^\perp = \{0\}$. So the rows are independent again, and $\dim U^\perp = n - k$. The sum $U + U^\perp$ has the dimension $k + (n - k) - 0 = n$, so it is $V$. And if $u + w = u^\prime + w^\prime$, then $u - u^\prime = w^\prime - w$ lies in both spaces, so it is $0$.
:::

:::recall guess
This was your guess about the lists of length five:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A bilinear form gives a number for two vectors. If it is symmetric or alternating, it says which vectors are perpendicular, over any field.
- In a basis a form is a matrix $G$. A new basis changes it into $P^{\mathsf T}GP$, and not into $P^{-1}GP$.
- If $V$ has finite dimension and only $0$ is perpendicular to everything, then $\dim U + \dim U^\perp = \dim V$, and taking the perpendicular space twice gives $U$ back.
- In finite dimension $V = U \oplus U^\perp$ exactly if $U$ and $U^\perp$ have only $0$ in common. A vector of $U$ other than $0$ that is perpendicular to itself can prevent this.
:::

## Problems

::problem x.lin.nearest.self-perpendicular

:::write errors-that-betray proof | Errors that betray themselves
A message is a list of seven zeros and ones. On the way one of the seven places may be changed. Can the receiver see it, and repair it?

Calculate with $1 + 1 = 0$, use the standard form, and let

$$\begin{aligned} h_1 &= (0, 0, 0, 1, 1, 1, 1), \\ h_2 &= (0, 1, 1, 0, 0, 1, 1), \\ h_3 &= (1, 0, 1, 0, 1, 0, 1) . \end{aligned}$$

Only the lists that are perpendicular to $h_1, h_2, h_3$ are sent. Call the space of these lists $C$.

(a) How many lists are there in $C$?

(b) A list $c$ in $C$ is sent, and the place $j$ is changed. The receiver calculates the products of the list that arrives with $h_1$, $h_2$ and $h_3$. What comes out? Look at the columns of the three rows above.

(c) Show that $C^\perp \subseteq C$. What is the dimension of $C^\perp$?
+++ hint
(b) Changing the place $j$ means adding the unit vector $e_j$. Read the three results as a number written with zeros and ones.
+++
(a) The three lists are independent: in the places $4$, $2$, $1$ they have $(1, 0, 0)$, $(0, 1, 0)$, $(0, 0, 1)$. They span a space $H$ of dimension $3$, and $C = H^\perp$ has the dimension $7 - 3 = 4$. So there are $16$ lists.

(b) What arrives is $c + e_j$, and its product with $h_i$ is $0 + b(e_j, h_i)$, the entry of $h_i$ in the place $j$. So the three results are the column $j$ of the table. The columns are $001, 010, 011, 100, 101, 110, 111$: the numbers from $1$ to $7$ in the binary system. *The results spell the number of the place that was changed.* The receiver changes this place back. If nothing was changed, the results are $000$.

(c) $C^\perp = (H^\perp)^\perp = H$ has the dimension $3$. Each $h_i$ has four ones, so $b(h_i, h_i) = 0$. Any two of them have ones in two common places, so $b(h_i, h_j) = 0$. So all of $H$ is perpendicular to $H$, that is, $H \subseteq H^\perp = C$.

This is the code that Richard Hamming found [around 1950](https://archive.org/details/bstj29-2-147). The repair works because the seven columns are different and none of them is $000$. That there are $16$ lists, and that $C^\perp = H$, follows because the form is nondegenerate. Lengths are not needed.
:::

:::write sums-of-squares proof | Where is a vector perpendicular to itself?
Let $p$ be an odd prime, and calculate modulo $p$. Take the standard form on lists of length $n$.

(a) Let $n = 2$. Show that some vector $\ne 0$ is perpendicular to itself exactly if $-1$ is a square modulo $p$. Try $p = 3, 5, 7, 13$.

(b) Let $n = 3$. Show that there is always such a vector. Look for one of the form $(x, y, 1)$.

(c) Is this so for three real numbers? What about three complex numbers?
+++ hint
(b) How many different values has $x^2$? How many has $-1 - y^2$?
+++
(a) If $x^2 + y^2 = 0$ and $(x, y) \ne 0$, then $y \ne 0$, because $y = 0$ would give $x = 0$. So $(x/y)^2 = -1$. Conversely, if $c^2 = -1$, then $(c, 1)$ is perpendicular to itself. Modulo $5$ we have $2^2 = -1$, and modulo $13$ we have $5^2 = 25 = -1$. Modulo $3$ the squares are $0, 1$, and modulo $7$ they are $0, 1, 2, 4$. So $-1$ is not among them.

(b) $x$ and $-x$ have the same square, and otherwise squares are different, for $x^2 = z^2$ gives $(x - z)(x + z) = 0$. So $x^2$ takes $\frac{p + 1}{2}$ values: $0$, and one for each pair. $-1 - y^2$ takes as many. Together these are $p + 1$ values, but there are only $p$ remainders. So some $x^2$ is some $-1 - y^2$, and $x^2 + y^2 + 1 = 0$.

(c) For real numbers only the vector $0$ is, in any length. For complex numbers already $(1, i)$ is perpendicular to itself, and so is $(1, i, 0)$. *This is why, over the complex numbers, one conjugates one of the two vectors if one wants lengths: $1 \cdot 1 + i \cdot \overline{i} = 2$.*
:::
