---
id: dev.lin.invariant.flag.point-line-plane
title: Which triangles can be reached?
status: draft
commission: the reading "which-triangles-can-reached" of the inquiry "invariant" in docs/proposals/levels (issue 1297)
checks: dev.lin.invariant.flag.point-line-plane/checks/
mathematics: dev.lin.invariant.flag.point-line-plane/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

The equation $t^3 = t + 1$ has three solutions in the complex numbers. One is real, about $1.3247$. The other two are not real. None of them is a fraction.

Now take the tenth power of each solution, and add the three results. You get exactly $17$.

:::write guess line | Write your guess
Take any other power in place of the tenth. Is the sum always a whole number? How could one see it without finding the solutions?
:::

## Look for a matrix

The three solutions $\lambda_1, \lambda_2, \lambda_3$ are the eigenvalues of a [matrix with whole numbers][^companion]:

$$A = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}, \qquad \chi_A(t) = t^3 - t - 1 .$$

[^companion]: The matrix says: $1$ goes to $t$, $t$ goes to $t^2$, and $t^2$ goes to $t^3 = 1 + t$. It is multiplication by $t$, where $t^3$ counts as $t + 1$.

:::pause
The three solutions are different from each other: one is real, and the other two are not real and conjugate to each other. So $A$ has a diagonal matrix in a suitable basis of $\mathbb{C}^3$. What is the trace of $A^{10}$?
+++
In that basis $A^{10}$ is diagonal with the entries $\lambda_1^{10}, \lambda_2^{10}, \lambda_3^{10}$. So the trace is $\lambda_1^{10} + \lambda_2^{10} + \lambda_3^{10}$. The trace does not depend on the basis. In the old basis $A^{10}$ consists of whole numbers. So the sum is a whole number.
:::

This [explains the surprise][^elsewhere]. But the proof needed a basis of eigenvectors, and [there is not always one](/read/dev.lin.invariant.diagonal.twice-is-nothing). Do we really need zeros on both sides of the diagonal?

[^elsewhere]: One can also count these numbers. Draw an arrow from $i$ to $j$ if $a_{ij} = 1$. The trace of $A^{10}$ is the number of closed walks with ten steps. A walk is the list of its ten points in order, so if one begins the same round at another point, it counts again only if the list is another one. For a prime number of steps one can [turn such walks like a ring of beads](/read/dev.grp.actions.lucas-congruence.rings-of-beads).

For the trace of a power, less than a diagonal is enough. A matrix is *upper triangular* if all entries below the diagonal are $0$. If one multiplies two such matrices, the result is upper triangular again, and [on the diagonal the entries are simply multiplied][^product]. So we can ask for less: a triangle in place of a diagonal.

[^product]: In the entry $(i, i)$ of a product stand the terms $a_{ij}b_{ji}$. For $j < i$ the first factor is $0$, and for $j > i$ the second.

## A point, a line, a plane

Let the matrix of an operator $T$ in the basis $v_1, \dots, v_n$ be upper triangular. What does this say about $T$? Look at the columns. The first says that $Tv_1$ is a multiple of $v_1$. The second says that $Tv_2$ needs only $v_1$ and $v_2$, and so on. So $T$ keeps the line of $v_1$, the plane of $v_1$ and $v_2$, [and every further step][^flag]. Conversely, if $T$ keeps all of these, then $Tv_k$ needs only $v_1, \dots, v_k$, and the matrix is upper triangular.

[^flag]: ![flag]
  The point $0$ in a line in a plane in space. The operator maps each of the three into itself. The arrow is the third basis vector, and it may go anywhere.

:::pause
Let $d_k$ be the entry number $k$ on the diagonal, and let $W_k$ be the span of $v_1, \dots, v_k$, with $W_0 = \{0\}$. Where does $T - d_k$ send the vectors of $W_k$? (Here $d_k$ stands for $d_k$ times the identity.)
+++
$Tv_k$ is $d_kv_k$ plus a vector of $W_{k-1}$. So $(T - d_k)v_k \in W_{k-1}$. The other vectors $v_1, \dots, v_{k-1}$ stay in $W_{k-1}$, because it is invariant. So $T - d_k$ sends all of $W_k$ *one step down*, into $W_{k-1}$.
:::

Apply first $T - d_n$, then $T - d_{n-1}$, and so on. Every vector goes down step by step, and after $n$ steps it has arrived at $0$.

:::atom lin.invariant.flag | What a triangular matrix keeps
Let $T$ be an operator on a vector space $V$ over a field $K$, let $v_1, \dots, v_n$ be a basis of $V$, and let $W_k$ be the span of $v_1, \dots, v_k$ for $0 \le k \le n$.

(a) The matrix of $T$ in this basis is upper triangular if and only if every $W_k$ is invariant under $T$.

(b) In that case let $d_1, \dots, d_n$ be the diagonal entries. Then $T - d_k$ maps $W_k$ into $W_{k-1}$ for every $k \ge 1$, and $(T - d_1)(T - d_2)\cdots(T - d_n) = 0$.

(c) In that case $\chi_T(t) = (t - d_1)\cdots(t - d_n)$, and the eigenvalues of $T$ are the numbers $d_1, \dots, d_n$.
:::

Part (c) holds because $tI$ minus the matrix is upper triangular too. So its determinant is the product of the diagonal, $(t - d_1)\cdots(t - d_n)$.

Read (b) and (c) together: put the operator into its own characteristic polynomial, and the result is $0$. We have shown this for operators with a triangular matrix.

::drills ladder

## One step at a time

For which operators is there such a basis? By (c) the characteristic polynomial must then be a product of factors $t - d$ with $d$ in the field. So the quarter turn of the real plane has no triangle, for $t^2 + 1$ is not such a product over $\mathbb{R}$. *This is the only obstacle.*

:::pause
Let $\chi_T$ be a product of such factors. How do you find $v_1$, if $V$ is not $\lbrace 0 \rbrace$? And how do you go on, when you know [what an invariant subspace does](/read/dev.lin.invariant.blocks.deck-of-cards)?
+++
$\chi_T$ has a root $\lambda$, so there is an eigenvector $v_1$. Let $U$ be its line. The operator $\overline{T}$ on $V/U$ has the characteristic polynomial $\chi_T$ divided by $t - \lambda$. This is again a product of such factors, and the dimension has become smaller by $1$. So if $V/U$ is not $\lbrace 0 \rbrace$, take an eigenvector of $\overline{T}$. It is the class of some vector $v_2$. Go on in this way, and stop when the quotient is $\lbrace 0 \rbrace$.
:::

That the class of $v_2$ is an eigenvector with an eigenvalue $\mu$ says that $Tv_2$ is $\mu v_2$ *plus a multiple of $v_1$*. This is what a triangle allows.

For example, $B = \begin{pmatrix} 3 & 1 \\ -1 & 1 \end{pmatrix}$ has the polynomial $t^2 - 4t + 4 = (t - 2)^2$. An eigenvector is $v_1 = (1, -1)$. As the second vector take any that is not a multiple of $v_1$, for example $v_2 = (0, 1)$. Then $Bv_2 = (1, 1) = v_1 + 2v_2$. In this basis the matrix is $\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$.

:::atom lin.charpoly.triangular | Triangular form over a field where the characteristic polynomial splits
Let $A$ be an $n$ by $n$ matrix over a field $K$ whose characteristic polynomial is a product of linear factors $t - \lambda_i$ over $K$. Then there is an invertible matrix $P$ over $K$ for which $P^{-1}AP$ is upper triangular. Its diagonal entries are the roots $\lambda_1, \dots, \lambda_n$ of $\chi_A$, each as often as it is a root, in some order.
:::

Over the complex numbers every polynomial with highest coefficient $1$ is such a product. *So every complex square matrix can be brought to a triangle:* for some invertible complex $P$ the matrix $P^{-1}AP$ is upper triangular. And a real matrix may be read as a complex one.

::drills reach

## Powers without roots

:::atom lin.charpoly.trace-sum | Trace and determinant from the eigenvalues
Let $A$ be an $n$ by $n$ matrix over a field $K$, and suppose that $\chi_A(t) = (t - \lambda_1)\cdots(t - \lambda_n)$ with all $\lambda_i \in K$. Then

$$\begin{aligned} \operatorname{tr} A &= \lambda_1 + \dots + \lambda_n, \\ \det A &= \lambda_1 \cdots \lambda_n . \end{aligned}$$

More generally $\operatorname{tr}(A^k) = \lambda_1^k + \dots + \lambda_n^k$ for every $k \ge 1$.
:::

For a triangle all three statements can be seen on the diagonal. And if $P^{-1}AP = R$, then $P^{-1}A^kP = R^k$, while trace and determinant do not depend on the basis.

Now we can find the number $17$ by hand. Let $s_k = \lambda_1^k + \lambda_2^k + \lambda_3^k$.

:::pause
Each solution satisfies $\lambda^{k+3} = \lambda^{k+1} + \lambda^k$. What does this say about the numbers $s_k$? Begin with $s_0 = 3$, $s_1 = \operatorname{tr} A$ and $s_2 = \operatorname{tr} A^2$.
+++
Add the three equations: $s_{k+3} = s_{k+1} + s_k$. The matrix gives $s_1 = 0$ and $s_2 = 2$. So the sums are

$$3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, \dots$$

and $s_{10} = 17$.
:::

::drills powers

::live lin-invariant/own-sums

:::write whole-proof proof | From roots to a triangle
Let $T$ be an operator on a vector space $V$ of finite dimension $n$ over a field $K$. Prove without looking back:

(a) If $\chi_T$ is a product of factors $t - \lambda$ with $\lambda \in K$, there is a basis of $V$ in which the matrix of $T$ is upper triangular.

(b) Conversely, if there is such a basis, then $\chi_T$ is a product of factors of this kind.
+++ hint
(a) Use induction on $n$. Begin with an eigenvector, and use the operator on the quotient by its line.
+++
(a) For $n = 0$ there is nothing to prove. Let $n \ge 1$. Then $\chi_T$ has a root $\lambda \in K$, and so there is a vector $v_1 \ne 0$ with $Tv_1 = \lambda v_1$. Its line $U$ is invariant. For the operator $\overline{T}$ on $V/U$ we have $\chi_T = (t - \lambda)\,\chi_{\overline{T}}$. As $\lambda$ is a root of $\chi_T$, one of the factors of $\chi_T$ is $t - \lambda$. Cancel it on both sides: $\chi_{\overline{T}}$ is the product of the other factors $t - \mu$. The dimension of $V/U$ is $n - 1$. So by induction $V/U$ has a basis of classes $v_2 + U, \dots, v_n + U$ in which the matrix of $\overline{T}$ is upper triangular. Then $v_1, v_2, \dots, v_n$ is a basis of $V$. For $k \ge 2$ the class of $Tv_k$ is a combination of the classes of $v_2, \dots, v_k$. So $Tv_k$ is a combination of $v_1, v_2, \dots, v_k$. Hence the matrix of $T$ is upper triangular.

(b) If the matrix is upper triangular with the diagonal $d_1, \dots, d_n$, then $tI$ minus the matrix is upper triangular too. Its determinant is the product of the diagonal, $(t - d_1)\cdots(t - d_n)$.
:::

:::recall guess
This was your guess about the sums of powers:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An upper triangular matrix says: the operator keeps a line, a plane that contains it, and so on up to the whole space.
- There is a basis with such a matrix exactly if the characteristic polynomial is a product of factors $t - \lambda$ over the field. Over the complex numbers this is always so.
- One finds the basis step by step: an eigenvector, then an eigenvector in the quotient, and so on.
- On the diagonal stand the eigenvalues, each as often as it is a root. So the trace is their sum, the determinant is their product, and $\operatorname{tr} A^k$ is the sum of their $k$-th powers.
- An operator with a triangular matrix gives $0$ in its own characteristic polynomial.
:::

## Problems

:::write two-elements proof | Triangles with two numbers
There are $16$ matrices of size two over the field with the elements $0$ and $1$.

(a) How many of them cannot be brought to an upper triangle over this field? Find them.

(b) Multiply the three nonzero column vectors of length two by such a matrix. How does it move them?

(c) Find a larger field, as small as possible, over which they can be brought to a triangle, and even to a diagonal.
+++ hint
(a) Which polynomials $t^2 + at + b$ have no root in this field?
+++
(a) A polynomial of degree $2$ is a product of factors of degree $1$ exactly if it has a root. The values of $t^2 + at + b$ at $0$ and $1$ are $b$ and $1 + a + b$. So there is no root exactly if both are $1$, that is, if $a = b = 1$, and the polynomial is $t^2 + t + 1$. The matrix has the trace $1$ and the determinant $1$. Its diagonal is $0, 1$ or $1, 0$. So the product of the diagonal is $0$, and the other two entries must both be $1$. There are two such matrices, $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$. The other $14$ can be brought to a triangle.

(b) Their determinant is $1$, so they permute the three nonzero vectors. They have no eigenvector, so they fix none of them. A permutation of three things that fixes none leads them around in a circle. One matrix does it in one direction, and the other in the opposite one.

(c) One needs a root $\omega$ of $t^2 + t + 1$. It is neither $0$ nor $1$, so $0, 1, \omega, \omega + 1$ are four different elements, and no smaller field is enough. There is such a field with four elements: calculate with polynomials in $t$ with the coefficients $0$ and $1$, modulo $t^2 + t + 1$, which has no root and so is irreducible. Each residue has exactly one representative of degree less than $2$, and $\omega$ is the class of $t$. In this field with the elements $0, 1, \omega, \omega + 1$ the polynomial is $(t - \omega)(t - \omega - 1)$. The two roots are different, so there is even a basis of eigenvectors.
:::

:::write prime-sums proof | The primes in the list
Look at the list $s_1, s_2, s_3, \dots = 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22, 29, 39, \dots$ of this page. For the primes $p = 2, 3, 5, 7, 11, 13$ the number $s_p$ is divisible by $p$. Show that this is so for every prime.

You may use: for every polynomial with coefficients modulo $p$ and highest coefficient $1$ there is a field $L$ that contains the numbers modulo $p$, and in which the polynomial is a product of factors $t - \mu$. In such a field $(x + y)^p = x^p + y^p$.

(a) Take $L$ for $t^3 - t - 1$, and let $\mu_1, \mu_2, \mu_3$ be the roots there, each written as often as it occurs. Why is $s_k$ modulo $p$ the sum of their $k$-th powers?

(b) Finish the proof.

(c) Let $A$ be any square matrix of integers. Compare $\operatorname{tr}(A^p)$ and $\operatorname{tr} A$ modulo $p$.
+++ hint
(b) What is $\mu_1^p + \mu_2^p + \mu_3^p$ in $L$?
+++
(a) Read the matrix $A$ modulo $p$. Its characteristic polynomial is still $t^3 - t - 1$, and in $L$ it is $(t - \mu_1)(t - \mu_2)(t - \mu_3)$. So $\operatorname{tr}(A^k) = \mu_1^k + \mu_2^k + \mu_3^k$ in $L$. The left side is $s_k$ modulo $p$. *Here the triangle helps, and a diagonal would not be enough: modulo $23$ two of the roots are equal, and one cannot count on a basis of eigenvectors.*

(b) $\mu_1^p + \mu_2^p + \mu_3^p = (\mu_1 + \mu_2 + \mu_3)^p = (\operatorname{tr} A)^p = 0$ in $L$. So $s_p$ is $0$ modulo $p$.

(c) Take $L$ for the characteristic polynomial of $A$ modulo $p$. In the same way $\operatorname{tr}(A^p)$ and $(\operatorname{tr} A)^p$ are equal modulo $p$. By Fermat's little theorem $a^p$ and $a$ leave the same remainder for every whole number $a$. So $\operatorname{tr}(A^p)$ and $\operatorname{tr} A$ leave the same remainder. *This is Fermat's theorem for matrices. For size $1$ it is the old one.*
:::

:::write nearly-always proof | Nearly always a basis
(a) Show that each complex $n$ by $n$ matrix can be changed into one with $n$ different eigenvalues by changing its entries by as little as one likes.

(b) So near every complex matrix there is one that has a basis of eigenvectors. Why does this not hold for real matrices and real eigenvectors? Look at the quarter turn.

(c) Suppose that a formula with sums and products of the entries is $0$ for all complex matrices that have a basis of eigenvectors. Why is it $0$ for all complex matrices?
+++ hint
(a) Bring the matrix to a triangle, change only the diagonal, and go back.
+++
(a) Let $P^{-1}AP = R$ be upper triangular. Add to the diagonal of $R$ small numbers, so that the diagonal entries become different. Let $E$ be the diagonal matrix of these small numbers. Then $R + E$ has $n$ different eigenvalues, and so has $P(R + E)P^{-1} = A + PEP^{-1}$. The matrix $P$ is fixed. So the entries of $PEP^{-1}$ are as small as one likes if the entries of $E$ are small enough.

(b) The quarter turn has the characteristic polynomial $t^2 + 1$. Its discriminant is $-4$. If one changes the entries only a little, the discriminant $(\operatorname{tr})^2 - 4\det$ stays negative. So there is still no real eigenvalue.

(c) Such a formula is a continuous function of the entries. By (a) every matrix is a limit of matrices with $n$ different eigenvalues, and these have a basis of eigenvectors. There the function is $0$, so it is $0$ in the limit. *One may prove such a formula for diagonal matrices first, and get the others as a gift, if the formula does not depend on the basis.*
:::
