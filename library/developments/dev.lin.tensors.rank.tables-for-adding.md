---
id: dev.lin.tensors.rank.tables-for-adding
title: How many products does a tensor need?
status: draft
commission: the reading "how-many-products-tensor-need" of the inquiry "tensors" in docs/proposals/levels (issue 1297)
checks: dev.lin.tensors.rank.tables-for-adding/checks/
mathematics: dev.lin.tensors.rank.tables-for-adding/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

The multiplication table that children learn has a hundred numbers. But nobody has to store a hundred numbers. Two lists from $1$ to $10$ are enough, since the number in row $i$ and column $j$ is $i \cdot j$. The table is *one product*, of a column and a row.

Now write a table for adding, with $i + j$ in row $i$ and column $j$. It is not one product. In a product each row is a multiple of the same row, and $2, 3, 4, \dots$ and $3, 4, 5, \dots$ are not. But [two products are enough][^adding], because $i + j = i \cdot 1 + 1 \cdot j$.

[^adding]: ![adding]
  A corner of the table for adding, as a sum of two products of a column and a row.

:::write guess line | The simplest table of all?
Take the table with ten rows and ten columns that has $1$ on the diagonal and $0$ everywhere else. How many products of a column and a row do you need, if their sum is to be this table? Is there a trick that needs fewer than you think at first?
:::

## A tensor is a table

[Tensors](/read/dev.lin.tensors.universal.place-for-pairs) were made for another purpose. But as soon as bases are chosen, each of them is a table.

:::atom lin.multilinear.tensor-basis | Bases of a tensor product
Let $U$ and $V$ be vector spaces over a field $K$ with bases $(u_i)_{i \in I}$ and $(v_j)_{j \in J}$. The vectors $u_i \otimes v_j$ with $(i, j) \in I \times J$ are a basis of $U \otimes V$. So $\dim(U \otimes V) = \dim U \cdot \dim V$ if both dimensions are finite.
:::

[This was shown][^shown] when we asked how large the space is. From now on the dimensions are finite. So in given bases a tensor $t = \sum c_{ij}\,u_i \otimes v_j$ is known from the table of its coefficients $c_{ij}$, with $\dim U$ rows and $\dim V$ columns.

[^shown]: In [What is a tensor?](/read/dev.lin.tensors.universal.place-for-pairs) To read a single coefficient off a tensor, one uses the linear map that belongs to the bilinear map "coefficient of $u$ at $u_i$ times coefficient of $v$ at $v_j$".

:::pause
Let $x = \sum x_iu_i$ and $y = \sum y_jv_j$. What is the table of $x \otimes y$? Now take real numbers. Is the tensor whose table has the rows $3, 6$ and $5, 10$ a product of two vectors? Of which? And the one with the rows $3, 6$ and $5, 11$?
+++
$x \otimes y = \sum x_iy_j\,u_i \otimes v_j$, so the number in row $i$ and column $j$ is $x_iy_j$. The first tensor is $(3u_1 + 5u_2) \otimes (v_1 + 2v_2)$. The second is not a product of two vectors: the rows of its table are not multiples of one row. But it is the first tensor plus $u_2 \otimes v_2$.
:::

So a product of two vectors is a table in which all rows are multiples of one row. Already for two rows and two columns this is an equation: $c_{11}c_{22} = c_{12}c_{21}$.

:::atom lin.bilinear.false-product | Is every tensor a product of two vectors?
Let $U$ and $V$ be vector spaces over a field. Then every element of $U \otimes V$ has the form $u \otimes v$ with $u \in U$ and $v \in V$.
:::

This is false. The tensor $e_1 \otimes e_1 + e_2 \otimes e_2$ in $K^2 \otimes K^2$ has $c_{11}c_{22} = 1$ and $c_{12}c_{21} = 0$. The products span the space, but [they do not fill it][^entangled]. A sum of two products need not be a product.

[^entangled]: In quantum mechanics a state of two different particles together, if it is known as completely as possible, is described by a tensor. If this tensor is not a product, neither particle has a state of its own that is described by a vector. Such a state is called *entangled*.

::drills one

## The least number

How many products does $t$ need? The question does not mention a basis. The products $u \otimes v$ are there before any table is written. But a table answers it.

:::pause
Let $t = a_1 \otimes b_1 + \dots + a_r \otimes b_r$, and let $C$ be the table of $t$. Write the coordinates of $a_1, \dots, a_r$ into the columns of a matrix $P$, and those of $b_1, \dots, b_r$ into the rows of a matrix $Q$. What is $PQ$?
+++
In row $i$ and column $j$ of $PQ$ stands $\sum_k p_{ik}q_{kj}$. Here $p_{ik}q_{kj}$ is the coefficient of $a_k \otimes b_k$ at $u_i \otimes v_j$. So $PQ = C$. Conversely the columns of $P$ and the rows of $Q$ in any factorisation $C = PQ$ give such a sum. *A sum of $r$ products is a factorisation of the table through width $r$.*
:::

And we know [the least width of a factorisation](/read/dev.lin.rank.rows.thousand-rows): it is the rank of $C$.

:::atom lin.bilinear.rank | How many products a tensor needs
Let $U$ and $V$ be vector spaces over a field $K$ with bases $u_1, \dots, u_m$ and $v_1, \dots, v_n$. Let $t = \sum_{i,j} c_{ij}\,u_i \otimes v_j$ with the matrix $C = (c_{ij})$.

(a) The least number $r$ for which $t$ is a sum of $r$ products $a \otimes b$ is the rank of $C$. It is called the *rank* of $t$. In particular the rank of $C$ is the same for all bases.

(b) Let $t = a_1 \otimes b_1 + \dots + a_r \otimes b_r$. Then $r$ is the rank of $t$ if and only if $a_1, \dots, a_r$ are independent and $b_1, \dots, b_r$ are independent.
:::

(The tensor $0$ is the sum of no products, and has rank $0$.) Part (b) tells when one can stop looking. If one of the lists is dependent, the sum can be shortened, and it is worth seeing how.

:::pause
Write $a_1 \otimes b_1 + a_2 \otimes b_2 + (a_1 + a_2) \otimes b_3$ with two products.
+++
Multiply out and collect: $a_1 \otimes (b_1 + b_3) + a_2 \otimes (b_2 + b_3)$. The vector that depends on the others hands its partner over to them.
:::

And if both lists are independent, no other way of writing $t$ is shorter. This one sees from the ranks of $P$ and $Q$. Below you can prove it yourself.

::proofs shortest-sum

So one finds a shortest sum by looking for relations between the rows, for example with elimination. Take the table of real numbers with the rows $\rho_1 = (1, 2, 3)$, $\rho_2 = (4, 5, 6)$ and $\rho_3 = (7, 8, 9)$. From one row to the next one always adds $(3, 3, 3)$. So $\rho_3 - \rho_2 = \rho_2 - \rho_1$, that is, $\rho_3 = 2\rho_2 - \rho_1$. With the usual basis $e_1, e_2, e_3$ of $\mathbb{R}^3$ the tensor is

$$\begin{aligned} & e_1 \otimes \rho_1 + e_2 \otimes \rho_2 + e_3 \otimes (2\rho_2 - \rho_1) \\ & = (e_1 - e_3) \otimes \rho_1 + (e_2 + 2e_3) \otimes \rho_2 . \end{aligned}$$

And $\rho_1$ and $\rho_2$ are independent, as are $e_1 - e_3$ and $e_2 + 2e_3$. So two is the least number.

A shortest sum [need not be the only one][^many]. But all of them have the same length.

[^many]: For example $e_1 \otimes e_1 + e_2 \otimes e_2 = e_1 \otimes (e_1 - e_2) + (e_1 + e_2) \otimes e_2$. In matrices: if $C = PQ$, then also $C = (PG)(G^{-1}Q)$ for each invertible $G$ of size $r$.

::drills least

Now a table of your own, written as a shortest sum.

::live lin-tensors/own-sum

## Three factors

With two factors everything is settled by elimination. With three a new world begins.

To multiply two complex numbers, $(a + bi)(c + di) = (ac - bd) + (ad + bc)i$, one needs four products of real numbers. So it seems.

:::pause
Calculate $ac - bd$ and $ad + bc$ with only *three* multiplications of real numbers. Additions and subtractions are free.
+++
Calculate $ac$, $bd$ and $(a + b)(c + d)$. The third is $ac + ad + bc + bd$. So $ad + bc$ is the third minus the first two.
:::

Behind this stands a tensor. The multiplication is a bilinear map, and we have found that $(a + bi)(c + di)$ is

$$ac\,(1 - i) + bd\,(-1 - i) + (a + b)(c + d)\,i .$$

In general one looks for the form

$$(x, y) \mapsto f_1(x)g_1(y)\,z_1 + \dots + f_r(x)g_r(y)\,z_r$$

with linear functions $f_k$ and $g_k$ and vectors $z_k$. Each term is a product of *three* things, and one writes it as $f_k \otimes g_k \otimes z_k$. In bases a bilinear map is given by numbers with three indices, the $l$-th coordinate of the value at the $i$-th and the $j$-th basis vector. They do not form a table, but a box with rows, columns and layers. One term gives a box in which each number is a product of three. The least $r$ is again called the rank.

In 1969 [Volker Strassen](https://gdz.sub.uni-goettingen.de/download/pdf/PPN362160546_0013/LOG_0038.pdf) did the same with the product of two matrices of size two. The usual rule needs eight multiplications. [He found seven products][^strassen] that are enough. His rule never exchanges the order of two factors. So the entries may be matrices themselves, one can use the rule again inside each product, and very large matrices can be multiplied with far fewer steps than by the usual rule.

[^strassen]: They are $(a_{11} + a_{22})(b_{11} + b_{22})$, $(a_{21} + a_{22})b_{11}$, $a_{11}(b_{12} - b_{22})$, $a_{22}(b_{21} - b_{11})$, $(a_{11} + a_{12})b_{22}$, $(a_{21} - a_{11})(b_{11} + b_{12})$ and $(a_{12} - a_{22})(b_{21} + b_{22})$. For example the entry $a_{11}b_{12} + a_{12}b_{22}$ is the third plus the fifth.

[^three]: The usual rule needs $27$ products. [Laderman](https://doi.org/10.1090/S0002-9904-1976-13988-2) found $23$ in 1976, and [Bläser](https://doi.org/10.1016/S0885-064X%2802%2900007-9) proved in 2003 that fewer than $19$ are never enough. If the entries lie in the field with two elements, the least number is $23$. So says [a preprint of 2026](https://arxiv.org/abs/2610.11823), whose proof was checked by a computer.

Six are not enough, but this is already hard to show. For real matrices of size three [nobody knows the least number][^three]. No method is known that quickly finds the rank of every tensor with three factors.

:::write whole-proof proof | The shortest sum
Let $U$ and $V$ have the bases $u_1, \dots, u_m$ and $v_1, \dots, v_n$ over a field, and let $t = a_1 \otimes b_1 + \dots + a_r \otimes b_r$ in $U \otimes V$. Prove without looking back:

(a) If the $a_k$ are dependent, or the $b_k$ are, then $t$ is a sum of $r - 1$ products.

(b) If the $a_k$ are independent and the $b_k$ are independent, then $t$ is not a sum of fewer than $r$ products.
+++ hint
(b) Factorise the table of $t$. What is the dimension of the image of a product $PQ$ if $P$ is injective and $Q$ surjective? How large can it be if the width of the factorisation is $s$?
+++
(a) Let one of the $a_k$ be a combination of the others, say $a_r = \sum_{k < r} x_ka_k$. (For $r = 1$ this says $a_1 = 0$, so $t = 0$, a sum of no products.) Then $a_r \otimes b_r = \sum_{k < r} a_k \otimes x_kb_r$, and $t = \sum_{k < r} a_k \otimes (b_k + x_kb_r)$. For the $b_k$ it is the same with the two sides exchanged.

(b) Let $C$ be the table of $t$, $P$ the matrix with the coordinates of the $a_k$ in its columns, and $Q$ the one with the coordinates of the $b_k$ in its rows. Then $C = PQ$. The columns of $P$ are independent, so $P$ is injective. The $r$ rows of $Q$ are independent, so $Q$ has rank $r$, and its image is all of $K^r$. So the image of $C$ has dimension $r$. If $t$ were a sum of $s$ products, then $C = P'Q'$ in the same way, where $P'$ has $s$ columns. The image of $C$ would lie in the image of $P'$, which has at most dimension $s$. So $r \le s$.
:::

:::recall guess
This was your guess about the table with $1$ on the diagonal:
:::

The table needs ten products, and there is no trick, for its rank is $10$. The table that looks simplest is among the hardest of its size, since no table with ten rows needs more than ten.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In bases of two spaces of finite dimension a tensor is a table of numbers. The products $u \otimes v$ are the tables in which all rows are multiples of one row.
- If both spaces have dimension at least two, some tensors are not products of two vectors.
- The least number of products is the rank of the table. It does not depend on the bases.
- A sum of products is as short as possible exactly if the vectors on the left are independent and those on the right are independent too.
- With three factors there is also a least number, but no quick method is known that always finds it.
:::

## Problems

:::write two-of-three proof | Two are not enough, or are they?
The multiplication of complex numbers is a bilinear map over $\mathbb{R}$. It sends $a + bi$ and $c + di$ to $(ac - bd) + (ad + bc)i$. Above it was written with three products.

(a) Suppose that two were enough: $xy = f_1(x)g_1(y)\,z_1 + f_2(x)g_2(y)\,z_2$ for all complex numbers $x, y$, with real linear functions $f_k, g_k$ and complex numbers $z_k$. Take an $x \ne 0$ with $f_1(x) = 0$. What goes wrong?

(b) Now let $a, b, c, d$ themselves be complex numbers, and let the $f_k$ and $g_k$ be linear over $\mathbb{C}$. Find *two* products from which $ac - bd$ and $ad + bc$ can be calculated.

(c) Show that this cannot happen with two factors: a real table has the same rank whether one allows real or complex numbers in the products.
+++ hint
(b) Look at $(a + ib)(c + id)$ and change signs. (c) What is the rank, in terms of elimination?
+++
(a) $\mathbb{C}$ has dimension $2$ over $\mathbb{R}$, so $f_1$ is $0$ on some $x \ne 0$. For this $x$ we get $xy = f_2(x)g_2(y)\,z_2$ for all $y$. The right side is always a real multiple of $z_2$. But the products $xy$ run through all complex numbers, as $x \ne 0$. So two are not enough, and the rank over $\mathbb{R}$ is $3$.

(b) Take $p = (a + ib)(c + id)$ and $q = (a - ib)(c - id)$. Then $p = (ac - bd) + i(ad + bc)$ and $q = (ac - bd) - i(ad + bc)$. So $ac - bd = \frac{p + q}2$ and $ad + bc = \frac{p - q}{2i}$. (For real $a, b, c, d$ the first product alone contains everything. But $a, b, c, d$ are complex now, and one cannot take real parts with maps that are linear over $\mathbb{C}$.)

(c) The least number is the rank of the table. Elimination finds the rank, and for a real table it uses only real numbers. So the result is the same over both fields. *With three factors the least number can depend on the numbers that are allowed. With two it cannot.*
:::

:::write addition proof | Why sine needs cosine
A function $h(x, y)$ of two real variables *needs $r$ products* if $r$ is the least number with $h(x, y) = \sum_{k=1}^r f_k(x)g_k(y)$ for all $x, y$, where the $f_k$ and $g_k$ are any real functions of one variable. If there is no such number, $h$ is not a finite sum of products.

(a) Choose numbers $x_1, \dots, x_m$ and $y_1, \dots, y_n$. Show that $h$ needs at least as many products as the rank of the table of the $h(x_i, y_j)$.

(b) How many products do $e^{x+y}$ and $\sin(x + y)$ need? And $(x + y)^n$, for a whole number $n \ge 1$?

(c) Show that $\frac{1}{x + y}$, for $x, y > 0$, is not a finite sum of products.
+++ hint
(b) For $(x + y)^n$ look at the powers of $x$ on one side and of $y$ on the other. (c) If the table with the entries $\frac{1}{x_i + y_j}$ sends a list $c$ to $0$, the function $\sum_j \frac{c_j}{x + y_j}$ is $0$ at $x_1, \dots, x_n$. How many zeros can it have?
+++
(a) If $h = \sum_{k=1}^r f_k(x)g_k(y)$, the table is a product of the matrix of the $f_k(x_i)$, with $r$ columns, and the matrix of the $g_k(y_j)$, with $r$ rows. So its rank is at most $r$.

(b) $e^{x+y} = e^xe^y$ needs one. $\sin(x + y) = \sin x\cos y + \cos x\sin y$, so two are enough. For $x, y \in \{0, \frac\pi2\}$ the table has the rows $0, 1$ and $1, 0$, with rank $2$. So one is not enough. *To move a sine, one needs a second function beside it.*

And $(x + y)^n = \sum_k \binom nk x^ky^{n-k}$ has $n + 1$ products. For different $x_0, \dots, x_n$ and different $y_0, \dots, y_n$ the table is a product $PQ$ of two square matrices, $P$ with the entries $\binom nk x_i^k$ and $Q$ with the entries $y_j^{n-k}$. If $Pc = 0$, a polynomial of degree at most $n$ has $n + 1$ zeros, so all $\binom nk c_k = 0$, and $c = 0$. So $P$ is invertible. In the same way $Q$ is, and the rank is $n + 1$. So fewer products are not enough.

(c) Take different $x_1, \dots, x_n > 0$ and different $y_1, \dots, y_n > 0$, and let $\sum_j \frac{c_j}{x_i + y_j} = 0$ for all $i$. Multiply $\sum_j \frac{c_j}{x + y_j}$ by all the $x + y_j$. This gives a polynomial of degree at most $n - 1$ with the $n$ zeros $x_1, \dots, x_n$. So it is $0$. At $x = -y_j$ only one term is left, $c_j$ times the product of the $y_l - y_j$ with $l \ne j$. So $c_j = 0$. The table has rank $n$, and this holds for each $n$. By (a) no finite number of products is enough.
:::

::problem x.lin.bilinear.products
