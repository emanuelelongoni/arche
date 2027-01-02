---
id: dev.lin.canonical.jordan.one-tiny-entry
title: Which numbers decide whether two matrices are similar?
status: draft
commission: the reading "which-numbers-name-operator" of the inquiry "canonical" in docs/proposals/levels (issue 1651)
checks: dev.lin.canonical.jordan.one-tiny-entry/checks/
mathematics: dev.lin.canonical.jordan.one-tiny-entry/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a matrix for each real number $\varepsilon$:

$$S_\varepsilon = \begin{pmatrix} 1 & \varepsilon \\ 0 & 1 \end{pmatrix}$$

Take $\varepsilon = 1$, then $\varepsilon = \frac{1}{10}$, then $\varepsilon = 10^{-100}$, and at last $\varepsilon = 0$. Two matrices are [similar][^similar] if they describe the same operator in two bases.

[^similar]: $A$ and $B$ are similar if $B = P^{-1}AP$ for an invertible matrix $P$. The columns of $P$ are the new basis: [What does a matrix know about a map?](/read/dev.lin.bases.matrix.two-tables)

:::write guess line | Write your guess
Which of these matrices are similar to each other? Where does something change?
:::

## A number that jumps

The matrix $S_\varepsilon$ fixes $e_1$ and sends $e_2$ to $\varepsilon e_1 + e_2$.

:::pause
Let $\varepsilon \ne 0$. Replace $e_1$ by another vector, so that the matrix becomes $S_1$.
+++
Take $\varepsilon e_1$ and $e_2$. The first is fixed, and the second is sent to itself plus the first. So in this basis the matrix is $S_1$.
:::

So all the matrices with $\varepsilon \ne 0$ are similar, for $\varepsilon = 1$ and for $\varepsilon = 10^{-100}$. As long as the entry is not $0$, its value does not matter for this question. But $S_0$ is the identity, and $P^{-1}IP = I$ for every $P$. *The identity is similar only to itself.*

Which number sees the difference? The determinant is $1$ for all of them. The characteristic polynomial is $(t - 1)^2$ for all of them. But look at the rank of $S_\varepsilon - 1$: it is $1$ for $\varepsilon \ne 0$, and $0$ for $\varepsilon = 0$. [A rank does not become small slowly.][^surface] It is a whole number, and it jumps.

[^surface]: ![cone]
  The matrices with rows $x, y$ and $z, -x$ are points of a space with three coordinates. The square of such a matrix is $c = x^2 + yz$ times the identity. The picture is the section with $z = -y$, where $c = x^2 - y^2$. For each $c \ne 0$ the surface is one class of similar matrices. For $c = 0$ it is a cone, and it consists of two classes: the tip, and all the rest.

## Taking an operator apart

Let $T$ be an operator on a space of finite dimension, and suppose that its characteristic polynomial splits into factors of degree one, as always over the complex numbers. We already have two tools.

First, [the space splits into one piece for each eigenvalue][^pieces]. On the piece of $\lambda$ some power of $T - \lambda$ is $0$. Second, [a nilpotent operator has a basis made of chains][^chains].

[^pieces]: The piece is the kernel of $(T - \lambda)^e$, where $e$ is the exponent of $t - \lambda$ in the minimal polynomial: [How do the factors of a polynomial split a space?](/read/dev.lin.canonical.primary.four-derivatives)

[^chains]: A chain is a list $v, Nv, \dots, N^{m-1}v$ of vectors that are not $0$, with $N^mv = 0$: [What are the chains of a nilpotent operator?](/read/dev.lin.canonical.chains.impossible-ranks)

:::pause
Use the second tool on the piece of $\lambda$, with $N = T - \lambda$. Let $u_1 \to u_2 \to u_3 \to 0$ be a chain of $N$. What does $T$ do with its members, and what is its matrix there?
+++
$T = \lambda + N$. So $Tu_1 = \lambda u_1 + u_2$, then $Tu_2 = \lambda u_2 + u_3$, and $Tu_3 = \lambda u_3$. The matrix is

$$\begin{pmatrix} \lambda & 0 & 0 \\ 1 & \lambda & 0 \\ 0 & 1 & \lambda \end{pmatrix} .$$
:::

Such a matrix is called a *Jordan block*. If one writes the chain in the opposite order, the entries $1$ stand above the diagonal, as in $S_1$. This is only a matter of taste.

How many blocks are there, and how large are they? For a nilpotent operator the ranks of its powers told us. Now there are several eigenvalues. But on the piece of another eigenvalue $\mu$ [the operator $T - \lambda$ is invertible][^invertible]. So this piece adds the same number to the rank of every power, and in a difference it disappears.

[^invertible]: If $(T - \lambda)x = 0$ and $x$ lies in the piece of $\mu$, then $(T - \mu)x = (\lambda - \mu)x$. Some power of $T - \mu$ kills $x$, so $(\lambda - \mu)^ex = 0$ and $x = 0$.

:::atom lin.operator.jordan | The Jordan form
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$, and suppose that $\chi_T$ is a product of linear factors over $K$. Then $V$ is a direct sum of subspaces $U$ that each have a basis

$$v,\ (T - \lambda)v,\ \dots,\ (T - \lambda)^{m-1}v$$

with $(T - \lambda)^mv = 0$, for some $\lambda \in K$ and $m \ge 1$. On such a subspace, called a *Jordan block* of size $m$ for $\lambda$, the matrix of $T$ has $\lambda$ on the diagonal, $1$ just below it, and $0$ elsewhere.

For every $\lambda \in K$ and $k \ge 1$ the number of blocks for $\lambda$ of size at least $k$ is

$$\operatorname{rank}(T - \lambda)^{k-1} - \operatorname{rank}(T - \lambda)^k .$$

So the blocks are determined by $T$ up to their order.
:::

*Now the question is answered, if all eigenvalues lie in the field.* The numbers that decide are the ranks of $(A - \lambda)^k$ for all $\lambda$ in the field and all $k \ge 1$. Similar matrices have the same ones. And let $A$ and $B$ have the same size, let all their eigenvalues lie in the field, and let $(A - \lambda)^k$ and $(B - \lambda)^k$ have the same rank for all these $\lambda$ and $k$. Then they have the same blocks, so both are similar to one block matrix. You need not find a single vector of the basis.

::drills blocks

Take a matrix of your own, and see when its form jumps.

::live lin-canonical/own-form

## Are two polynomials enough?

Ranks of powers are many numbers. Perhaps one can do with less. The characteristic polynomial $\chi$ knows how often each eigenvalue occurs. The minimal polynomial $\mu$ knows the size of the largest block, because $(T - \lambda)^k$ is $0$ on the piece of $\lambda$ exactly if no block there is larger than $k$. The two matrices $S_0$ and $S_1$ have the same $\chi$, but $\mu$ tells them apart.

:::pause
Test this. Take only one eigenvalue. For the sizes $1$, $2$ and $3$ write down all lists of blocks. Does the largest block determine the list?
+++
Size $1$: only $1$. Size $2$: $2$, or $1, 1$. Size $3$: $3$, or $2, 1$, or $1, 1, 1$. In each case the largest number is different. So the largest block determines the list.
:::

This works for several eigenvalues too, since each one occurs at most three times. It looks like a theorem. And up to size three it is one.

:::atom lin.canonical.size-three | Up to size three two polynomials are enough
Let $K$ be a field and $1 \le n \le 3$. Two $n$ by $n$ matrices over $K$ are similar over $K$ if and only if they have the same characteristic polynomial and the same minimal polynomial.
:::

We have proved it for matrices whose eigenvalues lie in $K$. The theorem says it for every field. One way to prove it uses a normal form without eigenvalues, and that is [the next question][^next].

[^next]: If an eigenvalue of a matrix of size two or three is missing in $K$, and the characteristic polynomial is irreducible, then this polynomial alone decides which matrices are similar to it. The remaining case is a factor of degree one times an irreducible one of degree two.

:::pause
And for size four?
+++
The lists $2, 2$ and $2, 1, 1$ have the same largest number. So let $A$ have two blocks of size two for the eigenvalue $0$, and $B$ one block of size two and two of size one. Both have $\chi = t^4$ and $\mu = t^2$. But $A$ has rank $2$ and $B$ has rank $1$. They are not similar.

For every larger size $n$ add $n - 4$ blocks of size one for the eigenvalue $0$ to both. Now both have $\chi = t^n$ and still $\mu = t^2$, and the ranks are still $2$ and $1$.
:::

:::atom lin.second.false-similar | Too much to hope for
If two $n \times n$ matrices over $\mathbb{C}$ have the same characteristic polynomial and the same minimal polynomial, they are similar.
:::

*Three small cases were not a proof.* They were true for a reason that ends at three.

::drills polynomials

## A form that no computer can round

You know the entries of a matrix only up to an error of $10^{-16}$. Can you find its Jordan form?

:::pause
Let $J$ be any complex matrix with $0$ below the diagonal. How can you change it as little as you like, so that all blocks have size one?
+++
The numbers on the diagonal are the eigenvalues. Change them a little so that they become different. A matrix of size $n$ with $n$ different eigenvalues has [a basis of eigenvectors](/read/dev.lin.invariant.diagonal.twice-is-nothing).
:::

[Every complex matrix is similar to one with $0$ below the diagonal.](/read/dev.lin.invariant.flag.point-line-plane) The change of basis stays fixed, and if one goes back with it, a small change remains a small one. So near every matrix there are matrices that have only blocks of size one. A block of size two can disappear when the last digit is rounded. The Jordan form answers an exact question about an exact matrix. It is a tool for proofs more than for calculations with rounded numbers.

Watch how a block of size two arises, and how it disappears.

::live lin-canonical/own-merge

:::write whole-proof proof | Ranks decide
Let $A$ and $B$ be complex matrices of the same size, and suppose that $\operatorname{rank}(A - \lambda)^k = \operatorname{rank}(B - \lambda)^k$ for every complex number $\lambda$ and every $k \ge 1$. Prove without looking back that $A$ and $B$ are similar. You may use that a nilpotent operator has a basis made of chains, and that the space splits into one piece for each eigenvalue.
+++ hint
How many blocks of size at least $k$ does $A$ have for $\lambda$? Why do the other eigenvalues not matter?
+++
On the piece of $\lambda$ the operator $A - \lambda$ is nilpotent. A basis made of its chains gives blocks for $\lambda$. So $A$ is similar to a matrix made of Jordan blocks.

On a block of size $m$ for $\lambda$ the ranks of the powers of $A - \lambda$ are $m, m - 1, \dots, 1, 0, 0, \dots$ So the rank falls by one from the power $k - 1$ to the power $k$ if $m \ge k$, and it does not fall otherwise. On a block for another eigenvalue $A - \lambda$ is invertible, and its powers have the same rank. Add over all blocks: the number of blocks for $\lambda$ of size at least $k$ is $\operatorname{rank}(A - \lambda)^{k-1} - \operatorname{rank}(A - \lambda)^k$.

By assumption these numbers are the same for $B$. So $A$ and $B$ have equally many blocks of each size for each $\lambda$. Both are similar to the same matrix, apart from the order of the blocks, and another order is another order of the basis. So they are similar to each other.
:::

:::recall guess
This was your guess about the matrices $S_\varepsilon$:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If all eigenvalues lie in the field, an operator is a sum of blocks: a number plus a chain.
- The rank of $(T - \lambda)^{k-1}$ minus the rank of $(T - \lambda)^k$ counts the blocks for $\lambda$ of size at least $k$. For two matrices of the same size with all eigenvalues in the field, these numbers, compared for the same $\lambda$ and $k$, decide whether they are similar.
- The characteristic polynomial knows how often an eigenvalue occurs, and, if all eigenvalues lie in the field, the minimal polynomial knows the largest block for each of them. Up to size three this is enough. From size four on it is not.
- An entry can go to $0$ slowly. A rank jumps. So rounded entries alone cannot in general tell the sizes of the blocks.
:::

## Problems

:::write squared-block proof | The square of a block
Let $J$ be a Jordan block of size $m \ge 2$ for the number $\lambda$, over a field $K$.

(a) Let $2\lambda \ne 0$ in $K$. Show that $J^2$ is similar to one Jordan block of size $m$ for $\lambda^2$.

(b) Let $\lambda = 0$. Which blocks does $J^2$ have?

(c) Let $K$ be the field with two elements and $\lambda = 1$. Which blocks does $J^2$ have?

(d) Conclude from (a) that every invertible complex matrix is the square of a complex matrix.
+++ hint
$J^2 - \lambda^2 = (J - \lambda)(J + \lambda)$.
+++
(a) $J + \lambda = 2\lambda + (J - \lambda)$ has $2\lambda \ne 0$ on the diagonal and $0$ above it, so it is invertible. It commutes with $J - \lambda$. So $(J^2 - \lambda^2)^k = (J - \lambda)^k(J + \lambda)^k$ has the same rank as $(J - \lambda)^k$, for every $k$. This rank is $m - k$ for $k \le m$. So $J^2$ has one block for $\lambda^2$, of size $m$.

(b) $J$ pushes $u_1 \to u_2 \to \cdots \to u_m \to 0$. So $J^2$ goes in steps of two: $u_1 \to u_3 \to \cdots$ and $u_2 \to u_4 \to \cdots$ There are two blocks for $0$. Their sizes are equal if $m$ is even, and they differ by one if $m$ is odd.

(c) Now $J + 1 = J - 1$, so $J^2 - 1 = (J - 1)^2$. By (b), used for $J - 1$, there are two blocks for $1$, of the sizes found there.

(d) Let $A$ be invertible, and let $\mu \ne 0$ be the number of one of its blocks. Choose $\lambda$ with $\lambda^2 = \mu$. The block for $\mu$ of size $m$ is similar to $J^2$ with the block $J$ for $\lambda$, by (a) for $m \ge 2$ and clearly for $m = 1$. If $B = P^{-1}J^2P$, then $B = (P^{-1}JP)^2$. So every block is a square, and so is $A$. *For the eigenvalue $0$ this argument fails, and some matrices with this eigenvalue have no square root.* The block $J$ of size two for $0$ has none: if $R^2 = J$, then $R^4 = J^2 = 0$. So $R$ is nilpotent, and in dimension two already $R^2 = 0$.
:::

:::write shuffles proof | What a matrix knows about a shuffle
A permutation $\sigma$ of $\{1, \dots, n\}$ gives the $n$ by $n$ matrix $P_\sigma$ that sends $e_i$ to $e_{\sigma(i)}$. Let $\sigma$ have the cycles of lengths $m_1, \dots, m_s$, where fixed points count as cycles of length one.

(a) Show that the characteristic polynomial of $P_\sigma$ is $(t^{m_1} - 1) \cdots (t^{m_s} - 1)$.

(b) Let $\zeta = e^{2\pi i/d}$ with $d \ge 1$. Show that $\zeta$ is a root of this polynomial as often as there are cycles whose length is divisible by $d$.

(c) Show: if $P_\sigma$ and $P_\tau$ are similar over $\mathbb{C}$, then $\sigma$ and $\tau$ have equally many cycles of each length.
+++ hint
(a) On one cycle there is a vector that carries the operator. (c) Begin with the largest $d$.
+++
(a) The vectors $e_i$ with $i$ in one cycle span a subspace that $P_\sigma$ keeps. On a cycle of length $m$ take one of them, $e$. The vectors $e, P_\sigma e, \dots, P_\sigma^{m-1}e$ are a basis, and $P_\sigma^me = e$. So [the characteristic polynomial there](/read/dev.lin.annihilate.cyclic.move-the-list) is $t^m - 1$. The space is the direct sum of these subspaces, so the polynomials are multiplied.

(b) $\zeta^m = 1$ exactly if $d$ divides $m$. And then $\zeta$ is a simple root of $t^m - 1$, since this polynomial has $m$ different roots.

(c) Similar matrices have the same characteristic polynomial. So by (b), for every $d$ the two permutations have equally many cycles with a length divisible by $d$. For $d = n$ this is the number of cycles of length $n$. Now go down. If the numbers of cycles agree for all lengths greater than $d$, take away those that are proper multiples of $d$. What remains is the number of cycles of length $d$.

*So two permutation matrices are similar exactly if the permutations are [conjugate](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names), that is, equal up to the names of the points. All the invertible complex matrices give no more freedom than the permutations.*
:::
