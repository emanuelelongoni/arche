---
id: dev.lin.svd.random.black-box
title: Can a few products show a whole matrix?
status: draft
commission: the reading "can-few-products-show-matrix" of the inquiry "svd" in docs/proposals/levels (issue 1651)
checks: dev.lin.svd.random.black-box/checks/
mathematics: dev.lin.svd.random.black-box/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A matrix $A$ with a million rows and a million columns is hidden in a box. You may put in a vector $x$, and the box gives back the product $Ax$. Somebody tells you that the rank of $A$ is $10$.

You want to know the image of $A$, a space of dimension $10$ among vectors with a million entries. How many questions do you need?

:::write guess line | Write your guess
How many vectors would you put in, and which ones?
:::

## Which questions?

[Ten products are needed at least.][^at-least] Are ten enough?

[^at-least]: Fewer answers span a space $E$ of dimension less than ten. On the span of the questions the matrix is known. On the many other directions it can still be chosen, so that the image becomes any space of dimension ten that contains $E$. There is more than one such space, and the answers do not tell which one it is. This stays true if each question may depend on the answers before.

The first idea is to put in $e_1, e_2, \dots, e_{10}$, the vectors with a single $1$. Then the box shows the first ten columns of $A$.

:::pause
How can this go wrong? And if you decide on ten other vectors in advance, is there a matrix of rank $10$ for which they are useless?
+++
The first ten columns may all be $0$. For any ten fixed vectors there is a matrix of rank $10$ that sends all of them to $0$, because there is much room in the other dimensions. *Every list of ten questions that is fixed in advance has a matrix of rank $10$ that defeats it.*
:::

So do not fix the plan. Choose the ten vectors at random, for example with entries from a [normal distribution][^normal]. The matrix in the box was there first, and it does not know your choice.

[^normal]: The entries are independent random numbers, and the chance of each to lie between $a$ and $b$ is the area under the curve $\frac1{\sqrt{2\pi}}e^{-t^2/2}$ between $a$ and $b$. We need only one thing here: a subspace that is not the whole space is hit with probability $0$.

:::pause
Let $A$ have rank $k$, and let $x_1, \dots, x_k$ be chosen like this, one after the other. Why are $Ax_1, \dots, Ax_k$ independent with probability $1$?
+++
Suppose that $Ax_1, \dots, Ax_{i-1}$ are independent, with $i \le k$. They span a space $E$ of dimension less than $k$. The vectors $x$ with $Ax \in E$ form a subspace, and it is not the whole space, because the image of $A$ has dimension $k$. So the next $x_i$ lies in it only with probability $0$.
:::

So ten random questions are enough. They can fail for every matrix, but for each matrix they fail with probability $0$.

## Nearly of small rank

Tables of measured numbers rarely have small rank. At best they are near to a matrix of small rank. [We know what is possible][^best]: with a subspace of dimension $k$ the best error comes from the first $k$ axes of $A$. But to calculate these axes one would have to know $A$.

[^best]: The best matrix of rank at most $k$ keeps the first $k$ terms of the singular value decomposition: [How well can a matrix be compressed?](/read/dev.lin.svd.compress.fifty-terms)

Put $\ell$ random vectors into the box, a few more than $k$. Write them as the columns of a matrix $\Omega$. The answers are the columns of $A\Omega$, and they span a space $W$ of dimension at most $\ell$. Now replace every column of $A$ by [its nearest point in $W$][^shadow]. This gives the matrix $PA$, where $P$ is the projection onto $W$. How large is the error $A - PA$? (The products determine $W$. In general they do not determine $PA$, as we shall see in the last proof.)

[^shadow]: The foot of the perpendicular: [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

It seems that one has to understand $P$, and $P$ depends on $\Omega$ in a complicated way. But one need not calculate $P$ at all. *The nearest point is at least as near as any point that we can name.*

:::pause
Let $X$ be any matrix with $\ell$ rows and as many columns as $A$. Why is the sum of the squares of the entries of $A - PA$ at most as large as that of $A - A\Omega X$?
+++
Each column of $A\Omega X$ is a combination of the columns of $A\Omega$, so it lies in $W$. The column of $PA$ in the same place is the point of $W$ that is nearest to the column of $A$. Compare the columns one by one, and add.
:::

So we may choose $X$ as we like. Let $V$ have the columns $v_1, \dots, v_k$, the first axes of $A$. We need not know them. They only have to exist. If $A$ were the matrix $AVV^{\mathsf T}$, which keeps only these axes, we would like to get it back exactly. For this it is enough to have a matrix $R$ with $V^{\mathsf T}\Omega R = I$, and to take $X = RV^{\mathsf T}$.

:::atom ana.sparse.matrix | The range of a few products
For a real matrix $M$ let $\|M\|_F$ be the square root of the sum of the squares of its entries. Let $A$ be a real $m$ by $n$ matrix and $\Omega$ a real $n$ by $\ell$ matrix, and let $P$ be the matrix of the orthogonal projection of $\mathbb{R}^m$ onto the space spanned by the columns of $A\Omega$. Let $V$ be an $n$ by $k$ matrix with orthonormal columns, so $V^{\mathsf T}V = I$, and let $R$ be an $\ell$ by $k$ matrix with $V^{\mathsf T}\Omega R = I$. Put $B = A - AVV^{\mathsf T}$.

(a) We have

$$\|A - PA\|_F^2 \le \|B\|_F^2 + \|B\Omega R\|_F^2 .$$

(b) Let $\sigma_1 \ge \cdots \ge \sigma_p$ be the singular values of $A$, where $p = \min(m, n)$ and $k \le p$, and let the columns of $V$ be the first $k$ vectors $v_1, \dots, v_k$ of a singular value decomposition. Then $\|B\|_F^2 = \sum_{i>k}\sigma_i^2$. If moreover $A$ has rank at most $k$, then $PA = A$.

The matrix $PA$ has rank at most $\ell$. To compute $A\Omega$ one multiplies $A$ with only $\ell$ vectors.
:::

:::pause
Prove (a). Put $X = RV^{\mathsf T}$ and write $A = AVV^{\mathsf T} + B$. What is $A - A\Omega X$?
+++
$A\Omega RV^{\mathsf T} = AV(V^{\mathsf T}\Omega R)V^{\mathsf T} + B\Omega RV^{\mathsf T} = AVV^{\mathsf T} + B\Omega RV^{\mathsf T}$. So

$$A - A\Omega X = B - (B\Omega R)V^{\mathsf T} .$$

Since $BV = AV - AV = 0$, the rows of $B$ are perpendicular to $v_1, \dots, v_k$. The rows of the second term are combinations of these vectors. By Pythagoras the squares add up. And $V^{\mathsf T}$ has orthonormal rows, so it does not change the length of a row that is multiplied by it.
:::

If $V$ has the first $k$ axes as columns, the first term is the smallest possible sum of squares for a matrix of rank at most $k$. The second bounds the price for not knowing the axes. If $\Omega R$ makes no vector more than $c$ times as long, the second term is at most $c^2$ times the first. So this price is high only if $c$ is large. That can happen if $R$ is large, and $R$ must be large if [the rows of $V^{\mathsf T}\Omega$ are nearly dependent][^wide].

[^wide]: The matrix has $k$ rows and $\ell$ columns. If its rows are independent, there is an $R$. For independent entries from the normal distribution this is so with probability $1$, already for $\ell = k$. But $R$ can still be large. The theorem "A random range is almost the best one" tells how much some more columns help on average.

::drills questions

## The price on average

How large is the price for random vectors? With the normal distribution one can calculate the average. We quote the result. Its proof uses that the chances do not change if the axes are turned. So one may think that the axes of $A$ are the axes of the coordinates.

:::atom ana.sparse.matrix-mean | A random range is almost the best one
Let $A$ be a real $m$ by $n$ matrix with the singular values $\sigma_1 \ge \cdots \ge \sigma_p$, where $p = \min(m, n)$. Let $1 \le k \le p$ and $q \ge 2$, and let $\Omega$ be an $n$ by $k + q$ matrix whose entries are independent standard Gaussian variables. Let $P$ be the matrix of the orthogonal projection of $\mathbb{R}^m$ onto the space spanned by the columns of $A\Omega$. Then

$$E\bigl(\|A - PA\|_F^2\bigr) \le \Bigl(1 + \frac k{q - 1}\Bigr)\sum_{i>k}\sigma_i^2 .$$

Here $\|M\|_F^2$ is the sum of the squares of the entries of $M$. For $q = k + 1$ the factor is $2$.
:::

:::aloud
$\|M\|_F$ | the Frobenius norm of M
$E(X)$ | the expected value of X, or: the mean of X
$\Omega$ | capital omega
:::

The size of the matrix does not occur in the factor. *For a table with a million columns one needs no more questions than for a table with a hundred, if the singular values that are left out have the same sum of squares.*

But we have asked $q$ questions more than $k$, and the random space can have up to $k + q$ dimensions. And the theorem speaks about an average. It does not say that every single choice is good.

So try it many times.

::live lin-svd/own-questions

:::write whole-proof proof | Exactly the image
Let $A$ be a real matrix of rank $k$, and let $\Omega$ be a matrix for which $A\Omega$ has rank $k$. Prove without looking back that the columns of $A\Omega$ span the image of $A$. Then show: if $Q$ is a matrix whose columns are an orthonormal basis of this space, then $A = Q(Q^{\mathsf T}A)$. How many numbers does one store, if $A$ has $m$ rows and $n$ columns?
+++ hint
Each column of $A\Omega$ lies in the image of $A$. What does $QQ^{\mathsf T}$ do to a vector of the space?
+++
The columns of $A\Omega$ are combinations of the columns of $A$, so the space $W$ that they span lies in the image of $A$. Both have the dimension $k$. So they are equal.

For $w \in W$ write $w = Qc$. Then $QQ^{\mathsf T}w = QQ^{\mathsf T}Qc = Qc = w$, since $Q^{\mathsf T}Q = I$. The columns of $A$ lie in $W$. So $QQ^{\mathsf T}A = A$. One stores $Q$ and $Q^{\mathsf T}A$, and these are $k(m + n)$ numbers in place of $mn$. The products $A\Omega$ determine the space $W$, and so one can find such a $Q$. In general they do not determine $Q^{\mathsf T}A$: the matrices $\begin{pmatrix} 1 & 0 \end{pmatrix}$ and $\begin{pmatrix} 1 & 1 \end{pmatrix}$ give the same answer to the question $e_1$. It is enough to have also the products of $A^{\mathsf T}$ with the $k$ columns of $Q$.
:::

:::recall guess
This was your plan for the box:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The products of a matrix of rank $k$ with $k$ random vectors span its image with probability $1$, if all entries of all these vectors are chosen independently with the normal distribution.
- Every list of vectors that is fixed in advance and does not span the whole space fails for some matrix that is not $0$.
- For a matrix that is only near to rank $k$, some more random vectors give a space that is on average nearly as good as the best one.
- To bound the error of a nearest point, compare it with one point that you can name.
:::

## Problems

:::write one-question proof | One question
Let $A = \begin{pmatrix} 1 & 0 \\ 0 & s \end{pmatrix}$ with $0 < s < 1$. Put in one vector $x = (\cos\theta, \sin\theta)$, and let $P$ be the projection onto the line of $Ax$, which is not $0$.

(a) Show that the sum of the squares of the entries of $A - PA$ is $\dfrac{s^2}{\cos^2\theta + s^2\sin^2\theta}$.

(b) For which $\theta$ is this smallest, and for which is it largest?

(c) Let $\theta$ be chosen at random, with all directions equally likely. Show that the average of the error is $s$. (You may use that the average of $\frac1{\cos^2\theta + s^2\sin^2\theta}$ over all $\theta$ is $\frac1s$.) Compare it with the best possible error for small $s$. A vector whose two entries are independent and come from the normal distribution has a random direction of this kind. What does this say about the condition $q \ge 2$ in the theorem?
+++ hint
(a) The error is the sum of the squares of the entries of $A$ minus that of $PA$. Or project the columns onto the unit vector that is perpendicular to $Ax$.
+++
(a) $Ax = (\cos\theta, s\sin\theta)$. Let $D = \cos^2\theta + s^2\sin^2\theta$ be the square of its length. The unit vector $z = \frac1{\sqrt D}(-s\sin\theta, \cos\theta)$ is perpendicular to it. The columns of $A - PA$ are the parts of the columns $(1, 0)$ and $(0, s)$ in the direction $z$. The sum of their squares is $\frac{s^2\sin^2\theta + s^2\cos^2\theta}D = \frac{s^2}D$.

(b) $D$ lies between $s^2$ and $1$. The error is smallest, $s^2$, for $\sin\theta = 0$, when $x$ lies on the first axis. It is largest, $1$, for $\cos\theta = 0$.

(c) The average is $s^2 \cdot \frac1s = s$. The best possible error is $s^2$, so on average the error is $\frac1s$ times as large, and for small $s$ this is as large as you like. The length of $x$ does not change the line of $Ax$. So this is the case $k = 1$, $q = 0$ of the theorem, and no fixed number can stand there in place of the factor. *With one question for one axis the bad directions are too likely.* The theorem asks for two questions to spare. This example says nothing about $q = 1$.
:::

:::write test-a-product proof | Testing a product
Somebody has multiplied two matrices $A$ and $B$ of size $n$ and gives you the result $C$. The entries are $0$ and $1$, and all calculations are modulo $2$. You want to test whether $C = AB$, but to multiply again takes too long.

(a) Choose a vector $x$ of zeros and ones at random, all $2^n$ equally likely, and compare $A(Bx)$ with $Cx$. About how many multiplications of numbers does this take?

(b) Show: if $C \ne AB$, then the test finds a difference with a probability of at least $\frac12$.

(c) How do you make the probability of a mistake smaller than one in a thousand?
+++ hint
(b) Let $D = AB - C$. The vectors with $Dx = 0$ form a subspace. How many elements can it have?
+++
(a) A matrix of size $n$ times a vector takes $n^2$ multiplications. There are three such products, so $3n^2$. The usual way to multiply two matrices takes $n^3$.

(b) $D \ne 0$, so the kernel of $D$ is not the whole space. Its dimension is at most $n - 1$. So it has at most $2^{n-1}$ elements, which is half of all vectors. For all the others $Dx \ne 0$, and the test finds the difference.

(c) Repeat the test ten times with independent vectors. If $C \ne AB$, the probability that no test finds a difference is at most $2^{-10} = \frac1{1024}$. *If $C = AB$, the test never complains. This test was found by Rūsiņš Freivalds.*
:::
