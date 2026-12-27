---
id: dev.lin.spectral.symmetric.tilted-ellipse
title: Why has a real symmetric matrix an orthonormal basis of eigenvectors?
status: draft
commission: the reading "why-has-symmetric-matrix-orthonormal" of the inquiry "spectral" in docs/proposals/levels (issue 1297)
checks: dev.lin.spectral.symmetric.tilted-ellipse/checks/
mathematics: dev.lin.spectral.symmetric.tilted-ellipse/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Draw all points of the plane with

$$5x^2 + 8xy + 5y^2 = 9 .$$

The point $(1, -1)$ is not on the curve: it gives $2$, not $9$. The multiples $t(1, -1)$ give $2t^2$, so the curve meets this line at a distance of $3$ from the origin. On the line of $(1, 1)$ it is only $1$ away. The curve is an ellipse, but it is tilted.

An ellipse has two axes, a long one and a short one, and they are perpendicular. Here they are not the coordinate axes. How does one find them from the three numbers $5, 8, 5$? And why should a formula with *any* three numbers know something about right angles?

:::write guess line | Draw the curve
Draw the curve with its two axes. Then change the middle number $8$ to $6$. What do you expect: does the ellipse turn, or does it only change its lengths?
:::

## The longest and the shortest way

Write the left side with a matrix. For $v = (x, y)$ it is

$$\langle Av, v \rangle, \qquad A = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix} .$$

The matrix is symmetric, so $A$ is [its own adjoint][^adjoint]: $\langle Av, w \rangle = \langle v, Aw \rangle$. Look now at the unit vectors $v$ only. The point $tv$ lies on the curve if $t^2\langle Av, v \rangle = 9$. So where $\langle Av, v \rangle$ is large, the curve is near to the origin, and where it is small, the curve is far away.

[^adjoint]: In an orthonormal basis the matrix of the adjoint is the conjugate transpose. An operator with $T^* = T$ is called *self-adjoint*. See [What is the adjoint of an operator?](/read/dev.lin.spectral.adjoint.tests-for-an-equation)

:::pause
Show that $\langle Av, v \rangle = \frac92(x + y)^2 + \frac12(x - y)^2$. What is the largest value for unit vectors, and what is the smallest? What does $A$ do with the vectors at which they are reached?
+++
Expand the squares to check the equation. For a unit vector $(x + y)^2 + (x - y)^2 = 2$. So the value is at most $\frac92 \cdot 2 = 9$, for $x = y$, and at least $\frac12 \cdot 2 = 1$, for $x = -y$. And $A(1, 1) = (9, 9)$, $A(1, -1) = (1, -1)$. [Both are eigenvectors][^ellipse], with the eigenvalues $9$ and $1$.
:::

[^ellipse]: ![ellipse]
  The curve $5x^2 + 8xy + 5y^2 = 9$ with its axes. In the direction of an eigenvector with the eigenvalue $\lambda$ its distance from the origin is $\frac{3}{\sqrt\lambda}$.

So the axes are the lines of eigenvectors. That they are perpendicular is no accident.

:::pause
Let $T$ be self-adjoint, $Tv = \lambda v$ and $Tw = \mu w$ with real numbers $\lambda \ne \mu$. Calculate $\langle Tv, w \rangle$ in two ways.
+++
It is $\lambda\langle v, w \rangle$. It is also $\langle v, Tw \rangle = \mu\langle v, w \rangle$. So $(\lambda - \mu)\langle v, w \rangle = 0$, and $\langle v, w \rangle = 0$.
:::

:::atom lin.spectral.self-adjoint-real | Self-adjoint operators have real eigenvalues
Let $T$ be a self-adjoint operator on an inner product space over $\mathbb{R}$ or $\mathbb{C}$. Every eigenvalue of $T$ is real, and eigenvectors for different eigenvalues are perpendicular. If $T$ maps a subspace $U$ into itself, it also maps $U^\perp$ into itself.
:::

That $\lambda$ is real is seen in the same way: $\lambda\langle v, v \rangle = \langle Tv, v \rangle = \langle v, Tv \rangle = \overline\lambda\langle v, v \rangle$, and $\langle v, v \rangle \ne 0$. And if $v$ is perpendicular to $U$, then $\langle Tv, u \rangle = \langle v, Tu \rangle = 0$ for $u \in U$, because $Tu$ lies in $U$.

No dimension occurs here. This gives right angles between functions, without calculating one integral.

:::pause
Let $n \ge 5$. Let $V$ consist of all combinations of $\sin x, \sin 2x, \dots, \sin nx$, with $\langle f, g \rangle = \int_0^{\pi} f(x)g(x)\,dx$, and let $Tf = -f''$. Why are $\sin 2x$ and $\sin 5x$ perpendicular?
+++
$T\sin kx = k^2\sin kx$. So $T$ maps $V$ into itself, and the two functions are eigenvectors with the eigenvalues $4$ and $25$. And $T$ is self-adjoint: integrate by parts twice. The terms at the ends vanish, because all functions of $V$ are $0$ at $0$ and at $\pi$. So $\langle Tf, g \rangle = \int_0^{\pi} f'g'\,dx = \langle f, Tg \rangle$.
:::

The functions $\sin kx$ are the pure tones of a string that is held at both ends. For a string of length $\pi$ they show its shape at one moment.

::drills eigen

Now look for the axes of a curve of your own.

::live lin-spectral/own-ellipse show=turn

## One is enough

Now let $T$ be any self-adjoint operator on a real space of finite dimension. Suppose that we have found *one* eigenvector $u$. Then $T$ maps the vectors perpendicular to $u$ to such vectors. They form a space with one dimension less, and on it $T$ is again self-adjoint. So one looks for an eigenvector there, and so on. At the end one has a full basis, and all its vectors are perpendicular.

:::atom lin.spectral.real-spectral | The spectral theorem for real self-adjoint operators
Let $V$ be an inner product space of finite dimension over $\mathbb{R}$, and let $T$ be a self-adjoint operator on $V$. Then $V$ has an orthonormal basis of eigenvectors of $T$.

In terms of matrices: for every real symmetric matrix $A$ there is a real matrix $Q$ with $Q^{\mathsf T}Q = I$ for which $Q^{\mathsf T}AQ$ is diagonal.
:::

But is there a first eigenvector, if the space is not $\{0\}$? A quarter turn of the plane has none. For a self-adjoint $T$ there are two ways to find one.

*From analysis.* Take a unit vector $u$ at which $\langle Tv, v \rangle$ is largest, and call the value $\lambda$. [Such a vector exists][^maximum].

[^maximum]: The unit vectors form a closed and bounded set in a space of finite dimension, and it is not empty. On such a set a continuous function has a largest value. This is a theorem of analysis.

:::pause
For all $v$ we have $\langle Tv, v \rangle \le \lambda\langle v, v \rangle$. (For $v \ne 0$ divide $v$ by its length.) Put $v = u + sw$ with a small number $s$. What does this say about $\langle Tu - \lambda u, w \rangle$?
+++
Expand both sides. The terms without $s$ are equal. Because $T$ is self-adjoint, $\langle Tw, u \rangle = \langle w, Tu \rangle = \langle Tu, w \rangle$. So $2s\langle Tu - \lambda u, w \rangle + s^2c \le 0$ for all $s$, with a number $c$ that does not depend on $s$. If the first product were not $0$, a small $s$ with the right sign would make the left side positive. So it is $0$ for every $w$, also for $w = Tu - \lambda u$. So $Tu = \lambda u$.
:::

*At the largest value one can gain nothing by moving a little. This makes $u$ an eigenvector.*

*From algebra.* Let $A$ be the matrix of $T$ in an orthonormal basis. Its characteristic polynomial has a root $\lambda$ [in the complex numbers][^closed]. $A$ is real and symmetric, so it is self-adjoint on $\mathbb{C}^n$ too. So $\lambda$ is real. Then the real matrix $A - \lambda I$ is not invertible, and there is a real eigenvector.

[^closed]: Every complex polynomial of degree at least $1$ has a root. This is quoted here, not proved.

::proofs two-ways-in

The first way also gives a number that one can estimate: the largest eigenvalue is the largest value of $\langle Tv, v \rangle$ on unit vectors. For a unit eigenvector with the eigenvalue $\mu$ gives the value $\mu$. The second one shows where the complex numbers help with a question about real ones.

::drills axes

## A sum of shadows

In a basis of eigenvectors $T$ multiplies each coordinate by a number. One can say this without a basis. For each eigenvalue take the orthogonal projection onto its space of eigenvectors.

:::pause
For $A = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$ let $P$ be the projection onto the line of $(1, 1)$ and $Q$ the one onto the line of $(1, -1)$. Write $A$ with $P$ and $Q$. Then find $A^{10}$.
+++
$P = \frac12\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, $Q = \frac12\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, and $A = 9P + Q$. Because $P^2 = P$, $Q^2 = Q$ and $PQ = QP = 0$, we get $A^{10} = 9^{10}P + Q$.
:::

:::atom lin.spectral.decomposition | An operator as a sum of projections
Let $T$ be a self-adjoint operator on an inner product space $V$ of finite dimension over $K = \mathbb{R}$ or $\mathbb{C}$, or a normal operator over $K = \mathbb{C}$. Let $\lambda_1, \dots, \lambda_r$ be its different eigenvalues, and let $P_i$ be the orthogonal projection onto the space of all $v$ with $Tv = \lambda_iv$.

(a) $P_1 + \dots + P_r = 1$, where $1$ is the identity operator, $P_iP_j = 0$ for $i \ne j$, and

$$T = \lambda_1P_1 + \dots + \lambda_rP_r .$$

(b) For every polynomial $p$ with coefficients in $K$ we have $p(T) = p(\lambda_1)P_1 + \dots + p(\lambda_r)P_r$. Each $P_i$ is a polynomial in $T$.

(c) This is the only way to write $T$ like this. Let $Q_1, \dots, Q_s$ be orthogonal projections different from $0$ with $Q_1 + \dots + Q_s = 1$ and $Q_iQ_j = 0$ for $i \ne j$, and let $T = \mu_1Q_1 + \dots + \mu_sQ_s$ with different numbers $\mu_j \in K$. Then $s = r$, and after renumbering $\mu_i = \lambda_i$ and $Q_i = P_i$ for all $i$.
:::

:::aloud
$T = \lambda_1P_1 + \dots + \lambda_rP_r$ | T is lambda one P one plus and so on, plus lambda r P r
$p(T)$ | p of T
:::

For a real self-adjoint operator (a) can be checked on an orthonormal basis of eigenvectors: each of them is kept by one $P_i$ and sent to $0$ by the others. From this the formula in (b) follows. [Each $P_i$ is a polynomial in $T$][^interpolate]. For (c) look at the image of $Q_j$: there $T$ multiplies by $\mu_j$. (A complex operator with $T^*T = TT^*$ is called *normal*. Why it too has an orthonormal basis of eigenvectors, in finite dimension, is a question of its own.)

[^interpolate]: Take a polynomial with the value $1$ at $\lambda_i$ and $0$ at the other eigenvalues, for example $\prod_{j \ne i} \frac{t - \lambda_j}{\lambda_i - \lambda_j}$.

*To calculate with $T$, calculate with its eigenvalues.* In the example $P = \frac18(A - I)$ and $Q = \frac18(9I - A)$: the polynomial $\frac18(t - 1)$ has the value $1$ at $9$ and $0$ at $1$.

::drills sums

Calculate with your own matrix through its two shadows.

::live lin-spectral/own-ellipse show=sum

## Symmetric matrices over the complex numbers

:::atom lin.spectral.false-symmetric-complex | Can every complex symmetric matrix be made diagonal?
Let $A$ be a complex $n$ by $n$ matrix with $A^{\mathsf T} = A$. Then $\mathbb{C}^n$ has a basis of eigenvectors of $A$.
:::

:::pause
Calculate the square of $\begin{pmatrix} 1 & i \\ i & -1 \end{pmatrix}$. Why is the claim false?
+++
The square is $0$. So $0$ is the only eigenvalue. With a basis of eigenvectors the matrix would be $0$, but it is not.
:::

Over $\mathbb{C}$ the adjoint is the *conjugate* transpose, and this matrix is not equal to it. Its eigenvector $(1, i)$ has $1^2 + i^2 = 0$: for the product without conjugates it is perpendicular to itself, so the space perpendicular to it contains it, and the two together are not the whole plane $\mathbb{C}^2$.

:::write whole-proof proof | From one to all
Let $V$ be a real inner product space of finite dimension, and $T$ a self-adjoint operator on $V$. Prove without looking back:

(a) Eigenvectors for different eigenvalues are perpendicular.

(b) If $T(U) \subseteq U$ for a subspace $U$, then $T(U^\perp) \subseteq U^\perp$.

(c) $V$ has an orthonormal basis of eigenvectors. (You may use that each self-adjoint operator on a real space of finite dimension that is not $\{0\}$ has an eigenvector.)
+++ hint
(c) Use induction on the dimension. Which $U$ do you take in (b)?
+++
(a) Let $Tv = \lambda v$ and $Tw = \mu w$ with $\lambda \ne \mu$. Then $\lambda\langle v, w \rangle = \langle Tv, w \rangle = \langle v, Tw \rangle = \mu\langle v, w \rangle$. So $\langle v, w \rangle = 0$.

(b) Let $v \in U^\perp$ and $u \in U$. Then $\langle Tv, u \rangle = \langle v, Tu \rangle = 0$, because $Tu \in U$. So $Tv \in U^\perp$.

(c) For the dimension $0$ the empty basis will do. Let the dimension be $n \ge 1$, and suppose that the statement holds for the dimension $n - 1$. Take an eigenvector $u$ of length $1$, and let $U$ be its line. By (b) $T$ maps $U^\perp$ into itself. This space has the dimension $n - 1$, and there $T$ is self-adjoint too. So it has an orthonormal basis of eigenvectors. Together with $u$ it is an orthonormal basis of $V$.
:::

:::recall guess
This was your drawing of the curve:
:::

With $6xy$ in the place of $8xy$ the matrix is $\begin{pmatrix} 5 & 3 \\ 3 & 5 \end{pmatrix}$. Its eigenvectors are again $(1, 1)$ and $(1, -1)$, now with $8$ and $2$. So the ellipse does not turn. Only its lengths change.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For a self-adjoint operator eigenvectors with different eigenvalues are perpendicular, and the eigenvalues are real.
- In finite dimension a self-adjoint operator has an eigenvector, if the space is not $\{0\}$, and it keeps the space perpendicular to it. So one can go on there. At the end one has an orthonormal basis of eigenvectors.
- In finite dimension, if the space is not $\{0\}$, $\langle Tv, v \rangle$ has a largest value on the unit vectors. It is the largest eigenvalue, and it is reached at an eigenvector.
- Then $T$ is a sum of perpendicular projections, each multiplied by an eigenvalue. So one calculates $p(T)$ from the numbers $p(\lambda_i)$.
:::

## Problems

:::write walks-home proof | Walks that come home
In a town with $n \ge 2$ squares there is exactly one street between any two of them. A walk of length $k$ goes through $k$ streets, one after the other. It may use the same street again.

(a) Let $A$ be the matrix with $0$ on the diagonal and $1$ elsewhere. Show that the entry of $A^k$ in the row $i$ and the column $j$ is the number of walks of length $k$ from the square $i$ to the square $j$.

(b) Find the eigenvalues of $A$, and write $A$ as a sum of multiples of projections.

(c) How many walks of length $k$ begin at a given square and end there?

(d) You begin at home, in one of the squares, and walk at random: in each square you take each of the $n - 1$ streets with the same probability. With which probability are you at home after $k$ steps? What happens for large $k$?
+++ hint
(b) Let $J$ be the matrix with $1$ everywhere. What is $J^2$?
+++
(a) By induction on $k$. For $k = 1$ a walk is one street, and this is the entry of $A$. A walk of length $k + 1$ from $i$ to $j$ is a walk of length $k$ from $i$ to some square $m$, and then a street from $m$ to $j$. So their number is $\sum_m (A^k)_{im}A_{mj}$.

(b) $J^2 = nJ$, so $P = \frac1nJ$ satisfies $P^2 = P$. It is symmetric, so it is the orthogonal projection onto its image, the line of $(1, \dots, 1)$. And $A = J - I = nP - I = (n - 1)P - (I - P)$. So the eigenvalues are $n - 1$, on this line, and $-1$, on all vectors perpendicular to it.

(c) $A^k = (n-1)^kP + (-1)^k(I - P)$. On the diagonal $P$ has $\frac1n$, and $I - P$ has $\frac{n-1}n$. So the number is $\frac1n\left((n-1)^k + (-1)^k(n-1)\right)$.

(d) There are $(n-1)^k$ walks from home, all with the same probability. So the probability is $\frac1n\left(1 + (n - 1)\left(\frac{-1}{n-1}\right)^k\right)$. For $n \ge 3$ it tends to $\frac1n$: after a long walk all squares are almost equally likely. For $n = 2$ you are at home after each even number of steps, and never after an odd one. *The largest eigenvalue tells how fast the number of walks grows. For $n \ge 3$ the quotient of the two, $\frac{-1}{n-1}$, tells how fast the beginning is forgotten.*
:::

:::write legendre-operator proof | The polynomials that nobody has to calculate
On the space $V$ of all real polynomials of degree at most $n$ take $\langle f, g \rangle = \int_{-1}^{1} f(x)g(x)\,dx$, and let $Tf = -\bigl((1 - x^2)f'\bigr)'$.

(a) Show that $T$ is a self-adjoint operator on $V$.

(b) Calculate $T(x^k)$. Which eigenvalues has $T$?

(c) Show that for each $k \le n$ there is, up to a factor, exactly one eigenvector of degree $k$, and that these polynomials are perpendicular to each other.

(d) Compare them with those from [the procedure of Gram and Schmidt](/read/dev.lin.nearest.steps.parabola-and-lines) for $1, x, x^2, \dots$
+++ hint
(a) Integrate by parts. What is $1 - x^2$ at the ends? (b) In the basis $1, x, x^2, \dots$ the matrix is triangular.
+++
(a) $T$ does not raise the degree, see (b). And $\langle Tf, g \rangle = \int_{-1}^{1} (1 - x^2)f'g'\,dx$, because $(1 - x^2)f'g$ is $0$ at both ends. This does not change if one exchanges $f$ and $g$.

(b) $T(x^k) = k(k+1)x^k - k(k-1)x^{k-2}$, where the second term is $0$ for $k = 0$ and $k = 1$. So the matrix is triangular with $0, 2, 6, \dots, n(n+1)$ on the diagonal, and these numbers are the eigenvalues.

(c) There are $n + 1$ different eigenvalues, so each has a space of eigenvectors of dimension one. Let $f \ne 0$ satisfy $Tf = k(k+1)f$, and let $m$ be its degree. Compare the coefficients of $x^m$: $m(m+1) = k(k+1)$, so $m = k$. Different eigenvalues have perpendicular eigenvectors.

(d) They are the same, up to factors. For the procedure gives in each degree $k$ a polynomial that is perpendicular to all of smaller degree. There is only one such polynomial up to a factor, because the space of the polynomials of smaller degree has only one dimension less than that of degree at most $k$. And the eigenvector of degree $k$ is perpendicular to the eigenvectors of smaller degree, which span all polynomials of smaller degree. *A differential equation and a list of right angles describe the same polynomials.*
:::

:::write from-below proof | The largest eigenvalue, from below
Let $A$ be a real symmetric $n$ by $n$ matrix with $n \ge 1$, and let $\lambda$ be its largest eigenvalue.

(a) Show that $\langle Av, v \rangle \le \lambda\langle v, v \rangle$ for all $v \in \mathbb{R}^n$. When is this an equality?

(b) Show that no entry on the diagonal is larger than $\lambda$.

(c) Let $s$ be the sum of all entries of $A$. Show that $\frac sn \le \lambda$. When is this an equality?

(d) Take away the last row and the last column, for $n \ge 2$. Show that the largest eigenvalue does not grow.
+++ hint
(a) Use an orthonormal basis of eigenvectors. (b), (c) Which $v$ do you put into (a)?
+++
(a) Let $e_1, \dots, e_n$ be an orthonormal basis with $Ae_i = \lambda_ie_i$, and $v = \sum x_ie_i$. Then $\langle Av, v \rangle = \sum \lambda_ix_i^2 \le \lambda\sum x_i^2$. There is equality exactly if $x_i = 0$ whenever $\lambda_i < \lambda$, that is, if $Av = \lambda v$.

(b) For the vector $v$ with $1$ at the place $i$ and $0$ elsewhere $\langle Av, v \rangle = a_{ii}$ and $\langle v, v \rangle = 1$.

(c) For $v = (1, \dots, 1)$ we have $\langle Av, v \rangle = s$ and $\langle v, v \rangle = n$. By (a) there is equality exactly if $Av = \lambda v$, that is, if each row has the sum $\lambda$.

(d) Let $B$ be the smaller matrix, and $w$ a unit vector with $Bw = \mu w$ for its largest eigenvalue $\mu$. Put a $0$ at the end of $w$ and call the result $v$. Then $\mu = \langle Bw, w \rangle = \langle Av, v \rangle \le \lambda$. *Each vector $v \ne 0$ that one tries gives a lower bound for $\lambda$, and one need not solve an equation.*
:::
