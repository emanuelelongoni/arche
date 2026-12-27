---
id: dev.lin.invariant.diagonal.twice-is-nothing
title: When is there a basis of eigenvectors?
status: draft
commission: the reading "when-there-basis-eigenvectors" of the inquiry "invariant" in docs/proposals/levels (issue 1297)
checks: dev.lin.invariant.diagonal.twice-is-nothing/checks/
mathematics: dev.lin.invariant.diagonal.twice-is-nothing/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a square table of real numbers and [mirror it on its diagonal][^mirror]. Do it again, and you have the old table. That is nearly nothing. But it is enough to take every table apart:

$$\begin{pmatrix} 1 & 5 \\ 3 & 2 \end{pmatrix} = \begin{pmatrix} 1 & 4 \\ 4 & 2 \end{pmatrix} + \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} .$$

The mirror leaves the first part as it is, and it only changes the sign of the second.

[^mirror]: ![mirror]
  The mirror exchanges the two entries that are joined. The entries on the diagonal (small dots) stay.

:::write guess line | Write your guess
Let $T$ be any operator that changes nothing if one applies it twice. Is every vector the sum of one that $T$ keeps and one whose sign $T$ changes? Does it matter from which field the numbers come?
:::

## Twice is nothing

:::pause
Let $T^2 = 1$, and suppose that $v = x + y$ with $Tx = x$ and $Ty = -y$. Calculate $Tv$, and find $x$ and $y$ from $v$ and $Tv$.
+++
$Tv = x - y$. So $x = \frac12(v + Tv)$ and $y = \frac12(v - Tv)$.
:::

Now go backwards. For every $v$ define $x$ and $y$ by these formulas. Then $x + y = v$. And as $T^2 = 1$, we have $Tx = \frac12(Tv + v) = x$ and $Ty = \frac12(Tv - v) = -y$. So every vector is such a sum, in any dimension.

Only one thing was used about the numbers: one must be able to divide by $2$. Over the field with two elements it can fail. There [the shear][^shear] $T(x, y) = (x + y, y)$ satisfies $T^2 = 1$, because $2y = 0$. But $-1 = 1$ in this field, so both parts would lie in the one line that the shear keeps.

[^shear]: See [What does a kept subspace look like in the matrix?](/read/dev.lin.invariant.blocks.deck-of-cards)

The same trick works for [functions][^functions]. Let $T$ send $f(x)$ to $f(-x)$. Then every function from $\mathbb{R}$ to $\mathbb{R}$ is the sum of an even one and an odd one.

[^functions]: For $e^x$ the two parts are $\frac12(e^x + e^{-x})$ and $\frac12(e^x - e^{-x})$. They are called $\cosh x$ and $\sinh x$.

::live lin-invariant/own-mirror

::drills twice

## Is there room enough?

If a space has a basis of eigenvectors, the operator has [a diagonal matrix][^diagonal] in this basis. Then one can apply it many times, or solve equations with it, coordinate by coordinate. When is there such a basis?

[^diagonal]: Only the entries on the diagonal may be other than $0$. They are the eigenvalues.

For an eigenvalue $\lambda$ the solutions of $Tv = \lambda v$ form a subspace, the *eigenspace* $E_\lambda$. It consists of the eigenvectors for $\lambda$ and $0$. Take a basis of each eigenspace. All these vectors together are independent. For in a relation collect the terms of each eigenspace. Each of these sums is $0$ or an eigenvector, and [eigenvectors for different eigenvalues are independent](/read/dev.lin.invariant.lines.ten-times). So all of the sums are $0$. So the question is whether there are enough of them.

:::aloud
$E_\lambda$ | E lambda
:::

:::pause
Let $V$ have finite dimension, let $\lambda$ be an eigenvalue of $T$, and let its eigenspace have the dimension $d$. Why is the characteristic polynomial $\chi_T$ divisible by $(t - \lambda)^d$?
+++
$T$ keeps $E_\lambda$, and on it $T$ is multiplication by $\lambda$. So the characteristic polynomial of this part is $(t - \lambda)^d$. And [the polynomials of the parts on $E_\lambda$ and on $V/E_\lambda$ are multiplied](/read/dev.lin.invariant.blocks.deck-of-cards).
:::

:::atom lin.invariant.multiplicity | How many independent eigenvectors there are
Let $T$ be an operator on a vector space $V$ of finite dimension $n$ over a field $K$, and let $\lambda_1, \dots, \lambda_k$ be its different eigenvalues in $K$. Let $d_i$ be the dimension of the eigenspace of $\lambda_i$, and let $m_i$ be the number of times that $t - \lambda_i$ divides $\chi_T$.

(a) $1 \le d_i \le m_i$ for every $i$.

(b) Bases of the eigenspaces are independent together. So $d_1 + \dots + d_k \le n$.

(c) The following are equivalent: $V$ has a basis of eigenvectors of $T$; $d_1 + \dots + d_k = n$; $\chi_T$ is a product of factors $t - \lambda$ with $\lambda \in K$, and $d_i = m_i$ for every $i$.

(d) If $T$ has $n$ different eigenvalues in $K$, then $V$ has a basis of eigenvectors.
:::

For (c) note that $d_1 + \dots + d_k \le m_1 + \dots + m_k \le n$. The first sign is an equality exactly if all $d_i = m_i$, and the second exactly if $\chi_T$ is a product of factors $t - \lambda$. For (d) use that every $d_i$ is at least $1$.

So there are exactly two things that can go wrong, and you know an example of each:

- *Roots are missing.* The quarter turn of the real plane has the polynomial $t^2 + 1$. Over $\mathbb{C}$ it has the roots $i$ and $-i$.
- *An eigenspace is too small.* The shear has the polynomial $(t - 1)^2$, but its eigenspace is only a line. Here a larger field does not help.

::live lin-invariant/own-room

::drills counting

## An equation is enough

To use part (c), one has to know the polynomial and the eigenspaces. But for the mirror we needed only the equation $T^2 = 1$. Does this work with other equations too?

Take three different numbers $\lambda, \mu, \nu$ and suppose that $(T - \lambda)(T - \mu)(T - \nu) = 0$. (Here $\lambda$ stands for $\lambda$ times the identity.)

:::pause
Find a polynomial $L_\lambda$ of degree $2$ with $L_\lambda(\lambda) = 1$ and $L_\lambda(\mu) = L_\lambda(\nu) = 0$. What does $T$ do with the vector $L_\lambda(T)v$?
+++
$$L_\lambda(t) = \frac{(t - \mu)(t - \nu)}{(\lambda - \mu)(\lambda - \nu)} .$$

$(T - \lambda)L_\lambda(T)$ is a multiple of $(T - \lambda)(T - \mu)(T - \nu) = 0$. So $T$ multiplies $L_\lambda(T)v$ by $\lambda$.
:::

:::aloud
$L_\lambda(T)v$ | L lambda of T, applied to v
:::

Make $L_\mu$ and $L_\nu$ in the same way. The sum $L_\lambda + L_\mu + L_\nu$ has the value $1$ at three places, and its degree is at most $2$. So [it is the constant $1$][^agree]. Put $T$ for $t$ and apply it to $v$:

$$v = L_\lambda(T)v + L_\mu(T)v + L_\nu(T)v .$$

*Each vector is a sum of three vectors that $T$ multiplies by $\lambda$, $\mu$ and $\nu$.* For $T^2 = 1$ the two numbers are $1$ and $-1$, and the two polynomials are $\frac12(1 + t)$ and $\frac12(1 - t)$. These are the formulas from the beginning.

[^agree]: ![parts]
  The three polynomials for the numbers $0$, $1$ and $2$. At every place their values add up to $1$. For the sum minus $1$ has degree at most $2$ and three roots, so it is $0$.

There is only one such sum. For the difference of two would be a relation between eigenvectors for different eigenvalues. The same holds with $k$ different numbers $\lambda_1, \dots, \lambda_k$ and polynomials $L_1, \dots, L_k$. So the full picture has two halves, as so often: there is one, and there is only one.

::proofs sum-and-only-one

It is useful to look for the shortest equation. The *minimal polynomial* of $T$ is the polynomial $f$ with leading coefficient $1$ and of the smallest degree for which $f(T) = 0$. In finite dimension [there is one][^minimal]. It divides every polynomial that gives $0$ at $T$.

[^minimal]: The operators on a space of dimension $n$ form a space of dimension $n^2$. So $1, T, T^2, \dots$ are not all independent. Division with remainder shows that $f$ divides the others.

:::atom lin.operator.diagonalisable | When an operator is diagonalisable
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$. $T$ is called *diagonalisable* if $V$ has a basis of eigenvectors of $T$. This holds if and only if the minimal polynomial of $T$ is a product $(t - \lambda_1) \cdots (t - \lambda_k)$ with different $\lambda_1, \dots, \lambda_k \in K$.

So $T$ is diagonalisable as soon as $(T - \lambda_1)\cdots(T - \lambda_k) = 0$ for some different $\lambda_1, \dots, \lambda_k \in K$. In that case the restriction of $T$ to an invariant subspace is diagonalisable as well.
:::

For the converse, let there be a basis of eigenvectors, and multiply the factors $T - \lambda$ for all different eigenvalues. The product sends each vector of the basis to $0$. And the last sentence of the box holds because an equation for $T$ holds on every invariant subspace too.

The word "different" is essential. The shear satisfies $(T - 1)(T - 1) = 0$.

::live lin-invariant/own-room show=equation

::drills equation

## After m times nothing

Let now $T^m = 1$ for some $m \ge 1$. Then $T$ satisfies the equation $t^m - 1 = 0$. Over the complex numbers this polynomial has $m$ different roots, the [roots of unity][^unity].

[^unity]: These are the numbers $e^{2\pi ik/m}$ for $k = 0, 1, \dots, m - 1$. They divide the unit circle into $m$ equal arcs.

:::atom lin.operator.finite-order | Complex operators of finite order are diagonalisable
Let $V$ be a complex vector space of finite dimension and let $T$ be an operator on $V$ with $T^m = 1$ for some $m \ge 1$. Then $T$ is diagonalisable, and its eigenvalues are $m$-th roots of unity.
:::

:::pause
Let $P(x, y, z) = (z, x, y)$ on $\mathbb{C}^3$, and let $\omega = e^{2\pi i/3}$. Find a basis of eigenvectors.
+++
$P^3 = 1$, so only $1, \omega, \omega^2$ are possible. If $P$ multiplies $(1, y, z)$ by $\lambda$, then $z = \lambda$, $1 = \lambda y$ and $y = \lambda z$. So $y = \lambda^{-1}$ and $z = \lambda^{-2}$, and this is $\lambda$ because $\lambda^3 = 1$. This gives the eigenvectors $(1, 1, 1)$, $(1, \omega^2, \omega)$ and $(1, \omega, \omega^2)$ for $1$, $\omega$ and $\omega^2$. The eigenvalues are different, so the three vectors form a basis.
:::

Every element $g$ of a finite group satisfies $g^m = 1$ for some $m$. So wherever a finite group acts by linear maps on a complex space of finite dimension, each single element is diagonal in a suitable basis. *But the basis may change with the element:* if the operators of two elements do not commute, the two are never diagonal in the same basis.

::drills finite

:::write whole-proof proof | A sum of eigenvectors
Let $T$ be an operator on a vector space $V$ over a field $K$, of any dimension. Let $\lambda_1, \dots, \lambda_k \in K$ be different, $k \ge 1$, with $(T - \lambda_1)\cdots(T - \lambda_k) = 0$. Prove without looking back:

(a) Each $v \in V$ is a sum $v_1 + \dots + v_k$ with $Tv_i = \lambda_iv_i$.

(b) There is only one such sum.

(c) If $V$ has finite dimension, it has a basis of eigenvectors.
+++ hint
(a) Which polynomial has the value $1$ at $\lambda_i$ and $0$ at the others? (b) Take the difference of two such sums.
+++
(a) Let $L_i$ be the product of the factors $\frac{t - \lambda_j}{\lambda_i - \lambda_j}$ over all $j \ne i$. Then $L_i(\lambda_i) = 1$ and $L_i(\lambda_j) = 0$ for $j \ne i$. The polynomial $L_1 + \dots + L_k - 1$ has a degree less than $k$, and the $k$ roots $\lambda_1, \dots, \lambda_k$. So it is $0$. Put $T$ for $t$, and let $v_i = L_i(T)v$. Then $v = v_1 + \dots + v_k$. And $(t - \lambda_i)L_i$ is a constant multiple of $(t - \lambda_1)\cdots(t - \lambda_k)$. So $(T - \lambda_i)v_i = 0$.

(b) The difference of two such sums is $0 = u_1 + \dots + u_k$ with $Tu_i = \lambda_iu_i$. If some of the $u_i$ were not $0$, they would be eigenvectors for different eigenvalues with a relation. But such eigenvectors are independent. So all $u_i$ are $0$.

(c) By (a) the vectors with $Tw = \lambda_iw$ for some $i$ span $V$. The vector $0$ is not needed. So the eigenvectors span $V$, and one can choose a basis among them.
:::

:::recall guess
This was your guess about operators that change nothing if applied twice:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $T^2 = 1$ and one may divide by $2$, then $v = \frac12(v + Tv) + \frac12(v - Tv)$, where $T$ keeps the first part and changes the sign of the second.
- In finite dimension two things can prevent a basis of eigenvectors: missing roots, and eigenspaces that are too small.
- In finite dimension the dimension of an eigenspace is at most the number of times that the root occurs in the characteristic polynomial.
- If a product of *different* factors $t - \lambda$ gives $0$ at $T$, every vector is a sum of eigenvectors, or $0$. Polynomials in $T$ find the parts.
- Over the complex numbers and in finite dimension, $T^m = 1$ for some $m \ge 1$ is enough for a basis of eigenvectors.
:::

## Problems

::problem x.lin.invariant.transpose

::problem x.lin.invariant.all-ones

:::write whispering proof | Whispering in a circle
Five people sit in a circle. Each has a number. At each stroke of a clock everybody replaces their number by the mean of the numbers of the two neighbours, all at the same time.

(a) Let $P$ move all numbers one place on. Express the step $T$ by $P$. Why has $\mathbb{C}^5$ a basis of eigenvectors of $T$, and what are the eigenvalues?

(b) What happens after many strokes? Does it depend on the numbers at the beginning?

(c) Now let six people sit in the circle. What is different, and for which beginnings does one see it?
+++ hint
(a) An eigenvector of $P$ is one of $P^{-1}$ too. And $\zeta + \zeta^{-1}$ is real if $\zeta$ is a root of unity. (b) Which eigenvalues of $T$ have the absolute value $1$?
+++
(a) $T = \frac12(P + P^{-1})$, and $P^5 = 1$. So there is a basis of eigenvectors of $P$, and its eigenvalues are roots of $t^5 = 1$. If $\zeta = e^{2\pi ik/5}$, then $(1, \zeta^{-1}, \zeta^{-2}, \zeta^{-3}, \zeta^{-4})$ is an eigenvector for $\zeta$, so all five roots occur. On an eigenvector for $\zeta$ the step $T$ is multiplication by $\frac12(\zeta + \zeta^{-1}) = \cos\frac{2\pi k}{5}$. These are the eigenvalues, for $k = 0, 1, 2, 3, 4$. As $k$ and $5 - k$ give the same one, three of them are different.

(b) For $k = 0$ the eigenvalue is $1$, with the eigenvector $(1, 1, 1, 1, 1)$. The others are about $0.31$ and $-0.81$. So all other parts tend to $0$, and only a multiple of $(1, 1, 1, 1, 1)$ remains. The step does not change the sum of the numbers. So everybody comes near to the mean of the five numbers at the beginning. The limit depends on nothing else.

(c) For six people $P^6 = 1$, and there is a basis of eigenvectors again. The eigenvalues are $\cos\frac{2\pi k}{6}$, that is, $1$, $\pm\frac12$ and, for $k = 3$, $-1$. The eigenvector is $(1, -1, 1, -1, 1, -1)$. This part never becomes smaller, it only changes its sign. So after many strokes the numbers swing between two states. One sees it whenever the sum over the places $1, 3, 5$ differs from the sum over the places $2, 4, 6$. *In an even circle there are two groups, and each listens only to the other.*
:::
