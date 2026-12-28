---
id: dev.mod.grid.similar.one-basis-or-two
title: When do two matrices describe the same operator?
status: draft
commission: the reading "one-theorem-two-uses-abelian" of the inquiry "pid-modules" in docs/proposals/levels/designs/pid-modules.yaml
mathematics: dev.mod.grid.similar.one-basis-or-two/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take a matrix and its transpose,

$$A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix} , \qquad A^{\mathsf T} = \begin{pmatrix} 1 & 3 \\ 2 & 4 \end{pmatrix} .$$

The one sends the first basis vector to $(1, 3)$, the other to $(1, 2)$. Nevertheless they describe the same operator, in two different bases. For with the diagonal matrix $S$ with the entries $3$ and $2$

$$SA = \begin{pmatrix} 3 & 6 \\ 6 & 8 \end{pmatrix} = A^{\mathsf T}S ,$$

and so $SAS^{-1} = A^{\mathsf T}$.

:::write guess line
Is every square matrix over a field similar to its transpose, also with $100$ rows? If so, where would $S$ come from?
:::

## One basis or two

Two $n \times n$ matrices $A$ and $B$ are called *similar* if $PAP^{-1} = B$ with an invertible $P$. They describe one operator, and $P$ is the change of the basis.

They are called equivalent if $PAQ = B$ with invertible $P$ and $Q$ that have nothing to do with each other. This is a much easier question. Over a field [only the rank counts](/read/dev.lin.rank.normal.sixteen-matrices), and over a principal ideal domain [the greatest common divisors of the minors decide](/read/dev.mod.grid.diagonal.six-ten-fifteen). In a similarity one matrix $P$ has to do both jobs, and this makes it difficult.

:::pause
The diagonal matrices with the entries $1, 2$ and $1, 3$ are equivalent over the rational numbers. Are they similar?
+++
No. Similar matrices have the same determinant, $\det(PAP^{-1}) = \det A$, and here the determinants are $2$ and $3$.
:::

Now comes an idea that changes the difficult question into the easy one. Its price is a variable. Compare not $A$ and $B$, but

$$tI - A \qquad\text{and}\qquad tI - B .$$

These are matrices over the polynomials. The operations on them may use polynomials as well.

:::pause
Let $PAP^{-1} = B$. Show that $tI - A$ and $tI - B$ are equivalent.
+++
$P(tI - A)P^{-1} = tPP^{-1} - PAP^{-1} = tI - B$.
:::

That is the simple direction. The surprise is that it can be turned around, although one allows two matrices $U$ and $V$ of polynomials, with no connection between them.

:::atom mod.grid.similar | One basis or two
Let $R$ be a commutative ring with $1$, and let $A$ and $B$ be $n \times n$ matrices over $R$ with $n \ge 1$. There is an invertible matrix $P$ over $R$ with $PAP^{-1} = B$ if and only if there are invertible matrices $U$ and $V$ over $R[t]$ with $U(tI - A)V = tI - B$.
:::

## Why the variable forces the two bases together

A matrix can be used in two ways: as an operator, or as a list of relations. The proof changes from one to the other.

Let $M_A$ be the module $R^n$ on which [the variable $t$ acts as $A$](/read/dev.lin.annihilate.module.times-t). Describe it by generators and relations. The generators are the basis vectors $e_1, \dots, e_n$. In $M_A$ we have

$$t\,e_j = A\,e_j \qquad\text{for each } j .$$

So $te_j - Ae_j = 0$, and this is the $j$-th column of $tI - A$. [*The columns of $tI - A$ say that $t$ acts as $A$*][^relations], and nothing else is needed.

[^relations]: ![relations]
  For $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ the first column of $tI - A$ says that $te_1 = e_1 + 3e_2$, and the second that $te_2 = 2e_1 + 4e_2$.

:::pause
Why is nothing else needed? Let $w = v_0 + tv_1 + t^2v_2$ with $v_i$ in $R^n$, and suppose that it becomes $0$ in $M_A$, that is, $v_0 + Av_1 + A^2v_2 = 0$. Show that $w$ is a combination of the columns of $tI - A$, with polynomials as coefficients.
+++
Subtract $0$:
$$w = (tI - A)\,v_1 + (t^2I - A^2)\,v_2 .$$
And $t^2I - A^2 = (tI - A)(tI + A)$. So $w = (tI - A)\bigl(v_1 + (tI + A)v_2\bigr)$. For higher powers use $t^iI - A^i = (tI - A)(t^{i-1}I + t^{i-2}A + \dots + A^{i-1})$.
:::

So $M_A$ is $R[t]^n$ modulo the columns of $tI - A$. Now let $U(tI - A)V = tI - B$. The matrix $V$ replaces the relations by combinations of them, and as it is invertible, no relation is lost. The matrix $U$ chooses other generators for the module. Neither of them changes the module. So

$$M_A \cong M_B .$$

But such an isomorphism is linear over $R$, so it is given by an invertible matrix $P$ over $R$. And it commutes with $t$: first acting by $A$ and then applying $P$ is the same as first applying $P$ and then acting by $B$. This says $PA = BP$.

The matrices $U$ and $V$ were allowed to be strangers. In the end only the module counts, and it holds one operator.

## Compare minors

Let now $R = K$ be a field. Then $K[t]$ is a principal ideal domain, and there minors decide equivalence.

:::atom mod.grid.similar-minors | Similar or not, by minors
Let $K$ be a field, and let $A$ and $B$ be $n \times n$ matrices over $K$ with $n \ge 1$. For $1 \le k \le n$ let $d_k(A)$ be the greatest common divisor of all $k \times k$ minors of $tI - A$, with leading coefficient $1$.

(a) $A$ and $B$ are similar if and only if $d_k(A) = d_k(B)$ for $1 \le k \le n$.

(b) $A$ is similar to its transpose.

(c) If $A$ and $B$ are similar over a larger field, they are similar over $K$.
:::

:::pause
How does (b) follow from (a)?
+++
$tI - A^{\mathsf T}$ is the transpose of $tI - A$. Its $k \times k$ minors are the determinants of the transposed pieces, and a matrix and its transpose have the same determinant. So all $d_k$ agree.
:::

This answers the question of the beginning, for every size and over every field, without any calculation with $A$. And for (c) one has to know only that a greatest common divisor of polynomials does not change if more numbers are admitted: Euclid's algorithm calculates it within $K$. [Can more numbers make two matrices similar?](/read/dev.lin.canonical.fields.a-real-one)

Where is $S$ hidden? If you have $U$ and $V$, you can write it down.

:::pause
Let $U(tI - A)V = tI - B$, and sort $U$ by powers of $t$: $U = U_0 + tU_1 + t^2U_2 + \dots$ with matrices $U_i$ over $K$. Which matrix $P$ is the isomorphism from $M_A$ to $M_B$?
+++
A vector $v$ of $K^n$ is sent to $Uv = U_0v + tU_1v + t^2U_2v + \dots$, and in $M_B$ the variable $t$ acts as $B$. So
$$P = U_0 + BU_1 + B^2U_2 + \dots$$
:::

Other matrices $U$ and $V$ may give another $P$, so there is more than one answer. If one only wants some $S$ for a given matrix, one can also solve $SA = A^{\mathsf T}S$ directly. These are linear equations for the entries of $S$. Try it with three rows.

::live mod-grid/similar

## Are two polynomials enough?

The last of the $d_k$ is $d_n = \det(tI - A)$, the characteristic polynomial $\chi$. Do we need the others? The matrices

$$\begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix} , \qquad N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$$

both have $t^2$, and they are not similar. Then perhaps the characteristic polynomial together with the *minimal* polynomial $\mu$, the polynomial with leading coefficient $1$ of the smallest degree with $\mu(A) = 0$?

Let $a_1, \dots, a_n$ be the diagonal form of $tI - A$, each a divisor of the next and with leading coefficient $1$. So $d_k = a_1 \cdots a_k$. The module $M_A$ is the direct sum of the $K[t]/(a_i)$. A polynomial kills it if and only if it is a multiple of all $a_i$, that is, of the last one. So $a_n = \mu$, and the product of the others is $\chi/\mu$.

:::pause
Show that for $n \le 3$ the two polynomials $\chi$ and $\mu$ determine the whole list.
+++
For $n = 1$ and $n = 2$ there is at most one entry before the last, and it is $\chi/\mu$. Let $n = 3$. Then $a_1a_2 = \chi/\mu$ has a degree of at most $2$, since $\mu$ has at least the degree $1$. If this degree is $0$ or $1$, then $a_1 = 1$, because $a_1$ divides $a_2$. If it is $2$, then $\mu$ has the degree $1$, and $a_2$ divides $\mu$. So $a_1$ and $a_2$ both have the degree $1$ and are equal to $\mu$.
:::

With four rows it goes wrong. Take [the blocks $N, N$ and the blocks $N, 0, 0$][^four], where $0$ stands for a block of size one.

[^four]: ![four]
  Each chain is a block. Two chains of two dots, or one of two and two of one. The longest chain and the number of all dots agree.

| | blocks $N, N$ | blocks $N, 0, 0$ |
|---|---|---|
| $d_4 = \chi$ | $t^4$ | $t^4$ |
| $d_3$ | $t^2$ | $t^2$ |
| $d_2$ | $1$ | $t$ |
| $d_1$ | $1$ | $1$ |

Here $\mu = d_4/d_3 = t^2$ for both. Only the minors of size $2$ see the difference.

:::atom lin.second.false-similar | Two polynomials decide
If two $n \times n$ matrices over $\mathbb{C}$ have the same characteristic polynomial and the same minimal polynomial, they are similar.
:::

This is false for $n = 4$, as the table shows.

::drills similar

## One theorem in two languages

[A finitely generated module over a principal ideal domain](/read/dev.mod.grid.boxes.two-moves) is given by a list in which each entry divides the next. Over the integers it says what a finite commutative group is. Over the polynomials it says what an operator is. One can translate line by line.

| finite commutative group $G$ | space $V$ of finite dimension with an operator $T$ |
|---|---|
| integers | polynomials over $K$ |
| $n$ times an element | $p(T)$ applied to a vector |
| the smallest $e \ge 1$ with $eG = 0$ | the minimal polynomial |
| the number of elements | the characteristic polynomial |
| $\mathbb{Z}/n$ | a space spanned by $v, Tv, T^2v, \dots$ |
| parts for the different prime numbers | parts for the different irreducible polynomials |

:::pause
"The number of elements of $G$ divides a power of $e$." Translate this into a sentence about operators.
+++
The characteristic polynomial divides a power of the minimal polynomial. In both cases the reason is the same: the product of the $a_i$ divides $a_n^n$, since each $a_i$ divides $a_n$.
:::

Nobody has to prove the second column again. This is the reason for speaking of modules at all.

::drills translate

:::recall guess
Yes. The minors of $tI - A$ do not notice that it is transposed. The matrix $S$ is built from the operations that turn one of the matrices $tI - A$, $tI - A^{\mathsf T}$ into the other.
:::

:::write whole-proof proof | From two bases to one
Let $K$ be a field and $A$, $B$ two $n \times n$ matrices over $K$ with $n \ge 1$. Prove without looking back:

(a) If $w = \sum_i t^iv_i$ with $v_i$ in $K^n$ and $\sum_i A^iv_i = 0$, then $w = (tI - A)w'$ with some $w'$ in $K[t]^n$.

(b) If $U(tI - A)V = tI - B$ with matrices $U$ and $V$ that are invertible over $K[t]$, then $A$ and $B$ are similar.
+++ hint
(a) Subtract $\sum_i A^iv_i$. (b) To which module is $K[t]^n$ modulo the columns of $tI - A$ isomorphic?
+++
(a) $w = \sum_i (t^iI - A^i)v_i$. The term for $i = 0$ is $0$. For $i \ge 1$ we have $t^iI - A^i = (tI - A)(t^{i-1}I + t^{i-2}A + \dots + A^{i-1})$. So take $w' = \sum_{i \ge 1} (t^{i-1}I + \dots + A^{i-1})v_i$.

(b) Let $M_A$ be $K^n$ with $t$ acting as $A$. The map $\sum_i t^iv_i \mapsto \sum_i A^iv_i$ from $K[t]^n$ to $M_A$ is linear over $K[t]$ and onto. It sends $(tI - A)w$ to $0$ for each $w$, and by (a) nothing else goes to $0$. So $M_A \cong K[t]^n/(tI - A)K[t]^n$, and the same for $B$. As $V$ is invertible, $(tI - A)VK[t]^n = (tI - A)K[t]^n$. So the bijection $w \mapsto Uw$ of $K[t]^n$ sends $(tI - A)K[t]^n$ onto $(tI - B)K[t]^n$. It gives an isomorphism $M_A \to M_B$. This is linear over $K$, so it is given by an invertible matrix $P$ over $K$, and it commutes with $t$, so $PA = BP$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A question about one basis becomes a question about two independent bases, if one passes from $A$ to $tI - A$.
- The reason: the columns of $tI - A$ are the relations of the module in which $t$ acts as $A$.
- Over a field two matrices are similar exactly if the greatest common divisors of the minors of $tI - A$ and $tI - B$ agree for each size. So a matrix is similar to its transpose, and a larger field changes nothing.
- Up to three rows the characteristic and the minimal polynomial are enough. With four rows they need not be.
- What one knows about finite commutative groups can be translated into statements about operators.
:::

## Problems

:::write rotations proof | Two quarter turns
Let $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, and let $I$ be the identity matrix of size two. Over the rational numbers let
$$A = \begin{pmatrix} J & 0 \\ 0 & J \end{pmatrix} , \qquad B = \begin{pmatrix} J & I \\ 0 & J \end{pmatrix} .$$
Find the greatest common divisors $d_1, \dots, d_4$ for both. Are the matrices similar?
+++ hint
For $B$ it is enough to find two minors of size $3$ without a common divisor.
+++
$tI - J$ has an entry $1$ and the determinant $t^2 + 1$, so its diagonal is $1, t^2 + 1$. So for $A$ the list is $1, 1, t^2 + 1, t^2 + 1$, and $d_1 = d_2 = 1$, $d_3 = t^2 + 1$, $d_4 = (t^2 + 1)^2$. For $B$ we have
$$tI - B = \begin{pmatrix} t & 1 & -1 & 0 \\ -1 & t & 0 & -1 \\ 0 & 0 & t & 1 \\ 0 & 0 & -1 & t \end{pmatrix}$$
with the same $d_4$. In the columns $2, 3, 4$ the rows $1, 2, 4$ give the minor $t^2 - 1$ and the rows $1, 2, 3$ give $2t$. They have no common divisor of positive degree. So $d_3 = 1$, and $d_1 = d_2 = 1$, because each $d_k$ divides the next. The matrices are not similar.
:::

:::write all-smaller-minors proof | When the characteristic polynomial is enough
Let $K$ be a field and $n \ge 2$. Let $A$ be an $n \times n$ matrix over $K$ for which the minors of $tI - A$ of size $n - 1$ have no common divisor of positive degree.

(a) Show that every $B$ with the same characteristic polynomial and the same property is similar to $A$.

(b) A finite commutative group with $n$ elements in which some element has the order $n$ is determined by $n$, up to isomorphism. What does this say about operators?
+++
(a) Each minor of size $k + 1$ is a combination of minors of size $k$, so $d_k$ divides $d_{k+1}$. So for both matrices $d_1 = \dots = d_{n-1} = 1$. And $d_n$ is the characteristic polynomial. So all $d_k$ agree, and the matrices are similar.

(b) Let $T$ be an operator on a space of dimension $n$, and let there be a vector $v$ such that $v, Tv, \dots, T^{n-1}v$ span the space. Two operators of this kind are similar if they have the same characteristic polynomial. The module is $K[t]/(\chi)$, as the group is $\mathbb{Z}/n$.
:::

:::write by-hand proof | A symmetric matrix that does it
Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ be a matrix over a field.

(a) Let $b \ne 0$ and $c \ne 0$. Find a diagonal matrix $S$ with $SA = A^{\mathsf T}S$.

(b) Let $c = 0$ and $b \ne 0$. Find an invertible $S$ with $SA = A^{\mathsf T}S$.
+++ hint
$SA = A^{\mathsf T}S$ with a symmetric $S$ says that $SA$ is symmetric.
+++
(a) For $S$ with the diagonal $s_1, s_2$ the matrix $SA$ has $s_1b$ and $s_2c$ beside the diagonal. So $s_1 = c$ and $s_2 = b$ will do.

(b) Let $S = \begin{pmatrix} x & y \\ y & z \end{pmatrix}$. Then $SA = \begin{pmatrix} xa & xb + yd \\ ya & yb + zd \end{pmatrix}$, and it is symmetric if $xb + yd = ya$. Take $y = b$ and $x = a - d$. With $z = 0$ the determinant is $-b^2 \ne 0$.
:::
