---
id: dev.lin.numeric.eigenvalues.where-the-error-points
title: How are all eigenvalues found at once?
status: draft
commission: the reading "how-can-eigenvalues-found-at" of the inquiry "numerics" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.lin.numeric.eigenvalues.where-the-error-points/checks/
mathematics: dev.lin.numeric.eigenvalues.where-the-error-points/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Here is a matrix that ruins the solution of a system, because it can enlarge an error very much:

$$A = \begin{pmatrix} 1 & 0.99 \\ 0.99 & 1 \end{pmatrix}.$$

If the right side of $Av = b$ changes by a hundredth, the answer may change by $1$. Let us look at *what* it does to a vector. Solve $Av = (1, 0)$. The answer is about

$$v = (50.25,\ -49.75) .$$

Solve again, with this $v$ as the right side, and shorten the result. It is nearly $(1, -0.99995)$. Once more: $(1, -0.9999997)$.

The vector $(1, -1)$ is an eigenvector of $A$, for the eigenvalue $0.01$. We did not look for it. [The errors have pointed to it all the time][^point].

[^point]: ![point]
  Vectors in many directions, before and after solving with a matrix of this kind. Nearly all of them are turned towards one line. The picture uses a milder matrix than the text.

:::write guess line
Solving with $A$ is the same as multiplying by $A^{-1}$. Why does it turn nearly every vector towards $(1, -1)$?
:::

## Again and again

Let $v_1, \dots, v_n$ be a basis of eigenvectors of some matrix $A$, with the eigenvalues $\lambda_1, \dots, \lambda_n$, and write $x = c_1v_1 + \dots + c_nv_n$. Then

$$A^kx = c_1\lambda_1^k\,v_1 + \dots + c_n\lambda_n^k\,v_n .$$

Let $\lambda_1 \ne 0$ be larger than all the others in absolute value, and let $c_1 \ne 0$. Then the first term outgrows all the rest. The *line* through $A^kx$ turns into the line of $v_1$.

:::atom ana.approx.power-iteration | Multiplying again and again
Let $\lambda$ be a simple zero of the characteristic polynomial of the complex matrix $A$, and $|\lambda| > |\mu|$ for all other eigenvalues $\mu$. If $A$ has only one row, let $\lambda \ne 0$. Then for every $x$ outside the image of $A - \lambda I$ the lines through $A^kx$ converge to the line of the eigenvectors for $\lambda$.
:::

[A basis of eigenvectors is not needed][^basis]. The condition on $x$ says that $x$ has a part in the right direction, that is, $c_1 \ne 0$ above. The vectors without such a part form a space of one dimension less than the whole. A vector whose coordinates are chosen independently from the normal distribution lies outside it with probability one.

[^basis]: One splits the space into the line of the eigenvector and the image of $A - \lambda I$. On the second part the powers of $\frac1\lambda A$ go to zero.

How fast does it go? In a basis of eigenvectors, each other part, compared with the leading one, is multiplied by the quotient $\left|\frac{\lambda_i}{\lambda_1}\right|$ in each step. If $\left|\frac{\lambda_2}{\lambda_1}\right|$ is nearly $1$ and $c_2 \ne 0$, this is slow.

Now use a trick. If $v$ is an eigenvector of $A$ for $\lambda$, and $\mu$ is not an eigenvalue, then $v$ is an eigenvector of $(A - \mu I)^{-1}$ too, for $\frac{1}{\lambda - \mu}$.

:::pause
You have a rough guess $\mu$ for some eigenvalue. Which matrix would you multiply by, and when is the convergence fast?
+++
By $(A - \mu I)^{-1}$. In each step the part for another eigenvalue $\lambda'$, compared with the part for $\lambda$, is multiplied by $\left|\frac{\lambda - \mu}{\lambda' - \mu}\right|$. So the convergence is fast if $\lambda$ is *much* nearer to $\mu$ than every other eigenvalue. That $\lambda$ is near is not enough: another one may be just as near.
:::

:::atom lin.numeric.inverse-iteration | Solving again and again
Let $\mu$ not be an eigenvalue of $A$. Let $\lambda$ be a simple zero of the characteristic polynomial that is nearer to $\mu$ than every other eigenvalue. Let $x_{k+1}$ be the solution of

$$(A - \mu I)\,x_{k+1} = x_k .$$

If $x_0$ is not in the image of $A - \lambda I$, the lines through $x_k$ converge to the line of the eigenvectors for $\lambda$.
:::

That is what happened at the beginning, with $\mu = 0$. Compared with the right part, the wrong one is multiplied by $\frac{0.01}{1.99} = \frac{1}{199}$ in each step.

::live lin-numeric/own-guess

But is it not foolish to take $\mu$ close to an eigenvalue? The matrix $A - \mu I$ then has nearly no inverse, and solving with it can enlarge errors enormously. And it does. But for a real symmetric matrix it enlarges an error most [in the direction of the eigenvector that we want][^harmless]. We only want to know the line. The longer the part along it is, compared with the others, the nearer our vector comes to this line.

[^harmless]: For a real symmetric matrix and the usual length of vectors the largest stretching of $(A - \mu I)^{-1}$ is $\frac{1}{|\lambda - \mu|}$, and it is reached on the eigenvectors for an eigenvalue nearest to $\mu$.

::drills repeat

## A line, a plane, and all the rest

This gives one eigenvector. How do we get the others? Take *two* vectors and multiply both by $A$ again and again. If both have a part in the leading direction, both turn to the same line, and nothing is won. But the *plane* that they span does something of its own. Let $|\lambda_1| > |\lambda_2| > \dots > |\lambda_n| > 0$. Then it turns, for nearly all pairs of vectors, into [the plane of the first two eigenvectors][^plane].

[^plane]: ![plane]
  A line in a plane, and both turn into place at the same time, for a matrix with $|\lambda_1| > |\lambda_2| > |\lambda_3| > 0$. The line goes to the first eigenvector, and the plane to the one that is spanned by the first two.

So we must keep the plane and forget the two vectors. For this one chooses a good basis of the plane after each step: the first vector on the line, the second perpendicular to it. With $n$ vectors one keeps a line, a plane, a space of dimension three, and so on. The procedure of Gram and Schmidt does this for all of them at once. In matrices, it writes $A = QR$, with [orthonormal columns in $Q$ and an upper triangular $R$][^qr].

[^qr]: See [What does the procedure of Gram and Schmidt give?](/read/dev.lin.nearest.steps.parabola-and-lines) That $R$ is triangular says that the first $j$ columns of $A$ and of $Q$ span the same space, if $A$ is invertible.

Here is the recipe that comes out of this idea. It looks too simple to do anything. Factorise, and multiply in the wrong order:

$$A_1 = A, \quad A_k = Q_kR_k, \quad A_{k+1} = R_kQ_k .$$

Try it with $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, whose eigenvalues are $3$ and $1$, and take $R_k$ with a positive diagonal each time. The next matrices are, rounded,

$$\begin{gathered} \begin{pmatrix} 2.8 & 0.6 \\ 0.6 & 1.2 \end{pmatrix}, \quad \begin{pmatrix} 2.976 & 0.220 \\ 0.220 & 1.024 \end{pmatrix}, \\ \begin{pmatrix} 2.997 & 0.074 \\ 0.074 & 1.003 \end{pmatrix}. \end{gathered}$$

The eigenvalues appear on the diagonal, both of them.

:::pause
Why has $A_{k+1}$ the same eigenvalues as $A_k$?
+++
$A_{k+1} = R_kQ_k = Q_k^{-1}(Q_kR_k)Q_k = Q_k^{-1}A_kQ_k$. It is the same linear map in another basis.
:::

And where are the powers of $A$? Let $\hat{Q}_k = Q_1Q_2 \cdots Q_k$ and $\hat{R}_k = R_k \cdots R_2R_1$. Then

$$A^k = \hat{Q}_k\hat{R}_k .$$

For $k = 1$ this is the first factorisation. If it holds for $k$, use $A_{k+1} = \hat{Q}_k^{-1}A\hat{Q}_k$:

$$\begin{aligned} A^{k+1} &= A\hat{Q}_k\hat{R}_k = \hat{Q}_kA_{k+1}\hat{R}_k \\ &= \hat{Q}_kQ_{k+1}R_{k+1}\hat{R}_k = \hat{Q}_{k+1}\hat{R}_{k+1} . \end{aligned}$$

Now read it column by column. For an invertible $A$ the first $j$ columns of $\hat{Q}_k$ span the space that $A^k$ makes of the first $j$ axes. So the recipe multiplies a line, a plane, and all larger spaces of the chain by $A$ again and again. The matrix of $A$ in the basis $\hat{Q}_k$ is $A_{k+1}$. If $A$ mapped each of these spaces to itself, [this matrix would be triangular][^flag]. As the spaces come nearer to such a chain, the entries below the diagonal come nearer to zero. In the example they never reach it.

[^flag]: A matrix is upper triangular exactly if the map keeps the line of the first basis vector, the plane of the first two, and so on. See [Which triangles can be reached?](/read/dev.lin.invariant.flag.point-line-plane)

:::atom lin.further.qr | The repeated factorisation
Let $A$ be a complex $n$ by $n$ matrix whose eigenvalues satisfy $|\lambda_1| > |\lambda_2| > \dots > |\lambda_n| > 0$. Let $A_{k+1} = R_kQ_k$, where $A_k = Q_kR_k$ with a unitary $Q_k$ and an upper triangular $R_k$ with positive diagonal. Then all entries of $A_k$ below the diagonal tend to $0$, and the diagonal entries tend to the eigenvalues, in some order.
:::

For most matrices the order is $\lambda_1, \lambda_2, \dots, \lambda_n$. It can be another one if [a space of the chain starts in a special position][^order].

[^order]: The simplest example is a diagonal matrix with the entries $1$ and $2$. Every $A_k$ is equal to it, and the smaller eigenvalue stays on top.

:::note
*What programs do in addition.* They first bring the matrix into a form in which most entries below the diagonal are zero, and it keeps this form. In each step they also choose a number $\mu$, factorise $A_k - \mu I = QR$ and go on with $RQ + \mu I$. This is related to the trick of the last section, though no system is solved here. With a good choice of $\mu$ the convergence can become much faster. We do not prove that here.
:::

::drills chain

## Why not solve the equation?

One learns to find eigenvalues as the zeros of the characteristic polynomial. Programs that calculate with rounded numbers usually avoid the polynomial, for two reasons.

*There is no formula.* Every polynomial with leading coefficient $1$ is [the characteristic polynomial of some matrix][^companion]. For the zeros of polynomials of degree five or more there is no general formula with the four operations and roots. So the detour through the polynomial does not lead to a formula either, and such programs come near to the eigenvalues by repetition.

[^companion]: For $t^2 + pt + q$ take $\begin{pmatrix} 0 & -q \\ 1 & -p \end{pmatrix}$, and in the same way for higher degrees. The theorem on formulas is due to Ruffini and Abel. It is about roots of numbers, and it comes from permutations.

*The polynomial forgets.* Take a real symmetric matrix with the eigenvalues $1, 2, \dots, 20$. The program of a numerical library for symmetric matrices found them with an error of about $10^{-14}$. Then we wrote down the coefficients of the polynomial $(t - 1)(t - 2) \cdots (t - 20)$, rounded to double precision, and asked the same library for the zeros. In place of $13, 14, 15$ came

$$13.07, \quad 13.91, \quad 15.08 .$$

Part of this error comes from the rounded coefficients, and most of it from the errors that the program makes on its way. Both do so much damage because the zeros react so strongly to the coefficients. The coefficient of $t^{19}$ is $-210$, for example. If it changes by a tiny $\varepsilon$, the zero $16$ moves a distance of about [$2.4 \cdot 10^9\,|\varepsilon|$][^rate].

[^rate]: If $z$ is a simple zero of $P$ and one adds $\varepsilon t^{19}$ to $P$, the zero moves by about $-\frac{z^{19}}{P'(z)}\,\varepsilon$. For $z = 16$ the denominator is $15! \cdot 4!$, which is small beside $16^{19}$.

The eigenvalues of the matrix were not difficult at all. The detour made them difficult.

## Which eigenvalues can be trusted?

So how much do eigenvalues move if the matrix is changed a little? For systems of equations the condition number of $A$ decided. Here it is another one: that of a *basis of eigenvectors*.

:::atom lin.numeric.bauer-fike | How far eigenvalues can move
Let $A = X\Lambda X^{-1}$ with a diagonal matrix $\Lambda$, and $\kappa(X) = \|X\|\,\|X^{-1}\|$. Here $\|X\|$ is the largest stretching by $X$ of the usual length of vectors. For every matrix $E$ and every eigenvalue $\mu$ of $A + E$ there is an eigenvalue $\lambda$ of $A$ with

$$|\mu - \lambda| \le \kappa(X)\,\|E\| .$$

If $A$ is real symmetric, one can take $\kappa(X) = 1$.
:::

The proof looks at $A - \mu I$ in the basis of eigenvectors. There it multiplies the coordinates by $\lambda_i - \mu$. If $(A + E)y = \mu y$, then $(A - \mu I)y = -Ey$ is at most $\|E\|$ times as long as $y$. So not all of the numbers $|\lambda_i - \mu|$ can be large. The factor $\kappa(X)$ is the price for changing to the basis and back.

For a real symmetric matrix the eigenvectors can be chosen perpendicular, and there is no price. Even our first matrix, so bad for equations, has two perfectly safe eigenvalues. For others one can be badly surprised.

:::atom lin.numeric.false-eigenvalues | Do eigenvalues move only a little if the matrix does?
If two complex square matrices $A$ and $B$ satisfy $\|A - B\| \le \varepsilon$ with $\varepsilon \le 1$, then every eigenvalue of $B$ is at a distance of at most $1000\,\varepsilon$ from an eigenvalue of $A$.
:::

Take the matrix with sixteen rows that has $1$ directly above the diagonal and $0$ elsewhere. Its only eigenvalue is $0$. Now write $10^{-16}$ into the lower left corner. An eigenvalue $\lambda$ of the new matrix satisfies $\lambda^{16} = 10^{-16}$. So [all sixteen of them have the absolute value $\frac{1}{10}$][^ring].

[^ring]: ![ring]
  The sixteen eigenvalues after the change, in the plane of complex numbers. Before, all of them were in the middle.

The first matrix has no basis of eigenvectors, so the theorem says nothing about it. What it loses is not continuity. The eigenvalues do move only a little if the change is small *enough*. But the sixteenth root of a small number can be much larger than the number itself.

::drills trust

:::recall guess
Say it with the two eigenvalues of $A^{-1}$.
:::

:::write whole-proof proof | A test for a calculated eigenvalue
Let $A$ be a real symmetric matrix, $\mu$ a real number and $y \ne 0$ a vector with $\|Ay - \mu y\| \le \varepsilon\|y\|$. Prove that $A$ has an eigenvalue whose distance from $\mu$ is at most $\varepsilon$. Need $y$ be close to an eigenvector?
+++ hint
Write $y$ in an orthonormal basis of eigenvectors.
+++ hint
For the question, try the identity and a tiny change of it.
+++
Let $v_1, \dots, v_n$ be an orthonormal basis of eigenvectors with $Av_i = \lambda_iv_i$, and $y = \sum c_iv_i$. Then $Ay - \mu y = \sum(\lambda_i - \mu)c_iv_i$. Let $\delta$ be the smallest of the numbers $|\lambda_i - \mu|$. By Pythagoras
$$\begin{aligned} \varepsilon^2\|y\|^2 &\ge \|Ay - \mu y\|^2 = \sum(\lambda_i - \mu)^2c_i^2 \\ &\ge \delta^2\sum c_i^2 = \delta^2\|y\|^2 . \end{aligned}$$
As $y \ne 0$, we have $\delta \le \varepsilon$.

It need not. Let $A$ be diagonal with the entries $1$ and $1 + \varepsilon$ for a small $\varepsilon > 0$, and $\mu = 1$, $y = (1, 1)$. Then $\|Ay - \mu y\| = \varepsilon \le \varepsilon\|y\|$. The eigenvectors lie on the two axes, and $y$ lies in the middle between them.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Repeating a linear map brings out its strongest direction, if there is just one and the start has a part in it. To bring out another one, use a function of the map, such as $(A - \mu I)^{-1}$, in which that one is the strongest.
- When vectors all run into the same line, follow the spaces that they span.
- A matrix that is bad for one question can be good for another. Ask for the condition of *this* question.
- Avoid a detour through numbers that are more sensitive than the answer, such as the coefficients of a polynomial of high degree.
:::

## Problems

:::write trace proof | Two eigenvalues from two steps
Let $A$ be a real symmetric matrix with two rows and the eigenvalues $\lambda_1 > \lambda_2 > 0$. In the repeated factorisation let $A_k$ have the entry $c_k$ outside the diagonal.

(a) Why are all $A_k$ symmetric?

(b) Let $a_k \ge d_k$ be the diagonal entries of $A_k$. Show that $\lambda_1 - a_k = d_k - \lambda_2 = \frac{c_k^2}{a_k - \lambda_2}$. How does the error on the diagonal compare with the square of the entry beside it?
+++ hint
Trace and determinant do not change. For the last question, between which bounds does $a_k - \lambda_2$ lie?
+++
(a) $A_{k+1} = Q_k^{\mathsf T}A_kQ_k$, because $Q_k^{-1} = Q_k^{\mathsf T}$. So if $A_k$ is symmetric, $A_{k+1}$ is too.

(b) All $A_k$ have the trace $\lambda_1 + \lambda_2$, so $\lambda_1 - a_k = d_k - \lambda_2$. As $\lambda_2$ is an eigenvalue, $(a_k - \lambda_2)(d_k - \lambda_2) = c_k^2$. Here $a_k - \lambda_2 > 0$, because $a_k \ge \frac{\lambda_1 + \lambda_2}{2} > \lambda_2$. Divide by it.

Let $g = \lambda_1 - \lambda_2$. As $\lambda_1 - a_k = \frac{c_k^2}{a_k - \lambda_2} \ge 0$, we have $\frac g2 \le a_k - \lambda_2 \le g$. So the error lies between $\frac{c_k^2}{g}$ and $\frac{2c_k^2}{g}$. It is of the size of the square, with a factor that is large if the two eigenvalues are close together.
:::

:::write matrix-of-numbers proof | A polynomial as a matrix
Let $p(t) = t^3 + at^2 + bt + c$. Find a matrix with three rows whose characteristic polynomial is $p$. Then explain how the repeated factorisation could be used to find the zeros of a polynomial, and what must hold for the theorem above to apply.
+++ hint
Let the matrix send $e_1$ to $e_2$ and $e_2$ to $e_3$. Where must $e_3$ go, so that $p(A)e_1 = 0$?
+++
Let $Ae_1 = e_2$, $Ae_2 = e_3$ and $Ae_3 = -ce_1 - be_2 - ae_3$, so
$$A = \begin{pmatrix} 0 & 0 & -c \\ 1 & 0 & -b \\ 0 & 1 & -a \end{pmatrix}.$$
Expanding $\det(tI - A)$ gives $t(t(t + a) + b) + c = p(t)$. The eigenvalues of $A$ are the zeros of $p$. The theorem applies if $c \ne 0$ and the zeros have different absolute values. If two zeros have the same absolute value, the theorem promises nothing. For a real polynomial with a pair of zeros that are not real, the diagonal entries cannot tend to the zeros: with real factors all $A_k$ are real, and so are the limits of their entries.
:::
