---
id: dev.lin.svd.axes.cross-on-rubber
title: Which axes does a map prefer?
status: draft
commission: the reading "which-axes-map-prefer" of the inquiry "svd" in docs/proposals/levels (issue 1651)
checks: dev.lin.svd.axes.cross-on-rubber/checks/
mathematics: dev.lin.svd.axes.cross-on-rubber/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Draw a cross of two perpendicular lines on a sheet of rubber. Now pull the sheet, by any invertible linear map $A$ of the plane. In general the two lines are not perpendicular any more.

But you may turn the cross before you pull. *There is always a position in which the angle is a right angle before and after.* Why?

::live lin-svd/own-map

:::pause
Let $v(\theta)$ be the unit vector in the direction $\theta$, and $w(\theta)$ the one that is a quarter turn further. Let $f(\theta)$ be the inner product of $Av(\theta)$ and $Aw(\theta)$. Compare $f(\theta)$ with $f(\theta + 90^\circ)$.
+++
A quarter turn sends $v$ to $w$, and $w$ to $-v$. So $f(\theta + 90^\circ) = \langle Aw, -Av \rangle = -f(\theta)$. Either $f(\theta) = 0$, or $f$ changes its sign on the way. As $f$ is continuous, it is $0$ somewhere, because [a continuous function skips no value](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran).
:::

So for every linear map of the plane there are two perpendicular unit vectors whose images have the inner product $0$. For an invertible map no image is $0$, so the two [image lines make a right angle too][^cross]. For other maps an image may be $0$, and we call it perpendicular to every vector.

[^cross]: ![cross]
  A circle and its image under an invertible linear map. The cross with the two dots stays a cross. The images of its arms are the half axes of the ellipse.

:::write guess line | Write your guess
Which vector of the cross could one describe without speaking of angles? Look at the ellipse.
:::

## The longest image

In dimension three there is no single angle to turn, and the proof breaks down. Look at the ellipse again. One arm of the cross goes to its longest half axis. So let us begin there.

Let $A$ be a real matrix with $n$ columns and $m$ rows, not $0$. Among all vectors of length $1$ choose one, $v_1$, for which $Av_1$ is [as long as possible][^exists]. Let $\sigma_1$ be this greatest length.

:::aloud
$\sigma_1$ | sigma one
$\langle v, w \rangle$ | the inner product of v and w
$\lVert Av \rVert$ | the length of A v, or: the norm of A v
:::

[^exists]: Such a vector exists, because the length of $Av$ is a continuous function on the unit sphere, and the sphere is closed and bounded.

What happens to a vector $w$ that is perpendicular to $v_1$? If $Aw$ had a part in the direction of $Av_1$, one could tilt $v_1$ a little towards $w$ or towards $-w$ and get a longer image.

:::pause
Make this precise. Let $\langle v_1, w \rangle = 0$. For every number $\varepsilon$ we have $\|A(v_1 + \varepsilon w)\| \le \sigma_1\|v_1 + \varepsilon w\|$. Square both sides, and conclude that $\langle Av_1, Aw \rangle = 0$.
+++
The two sides give

$$\begin{aligned} \sigma_1^2 + 2\varepsilon\langle Av_1, Aw \rangle &+ \varepsilon^2\|Aw\|^2 \\ &\le \sigma_1^2(1 + \varepsilon^2\|w\|^2) . \end{aligned}$$

So $2\varepsilon\langle Av_1, Aw \rangle \le \varepsilon^2\sigma_1^2\|w\|^2$ for every $\varepsilon$, positive or negative. Divide by $\varepsilon$ and let $\varepsilon$ go to $0$ from both sides. Then $\langle Av_1, Aw \rangle$ is at most $0$ and at least $0$.
:::

So everything perpendicular to $v_1$ goes to something perpendicular to $Av_1$. *Now the same question stands there again, in one dimension less.* Look at the space perpendicular to $v_1$, find the longest image there, and go on. When only vectors with the image $0$ are left, take any orthonormal basis of them. [For complex matrices][^complex-case] the same proof works.

[^complex-case]: There the inequality holds with the real part of $\langle Av_1, Aw \rangle$, for real $\varepsilon$. So the real part is $0$. Now take $iw$ in place of $w$: the imaginary part is $0$ too.

This gives perpendicular unit vectors $v_1, v_2, \dots$ with perpendicular images. Divide each image that is not $0$ by its length $\sigma_i$, and call the result $u_i$. If there are fewer than $m$ of them, [complete them to an orthonormal basis][^complete].

[^complete]: One can do this by taking further vectors and removing their parts in the directions that one has: [What does the procedure of Gram and Schmidt give?](/read/dev.lin.nearest.steps.parabola-and-lines)

:::atom lin.svd.existence | The singular value decomposition
Let $K$ be $\mathbb{R}$ or $\mathbb{C}$, let $A$ be an $m$ by $n$ matrix over $K$, and let $p = \min(m, n)$. There are an orthonormal basis $v_1, \dots, v_n$ of $K^n$, an orthonormal basis $u_1, \dots, u_m$ of $K^m$ and real numbers $\sigma_1 \ge \sigma_2 \ge \cdots \ge \sigma_p \ge 0$ with

$$\begin{aligned} Av_i &= \sigma_iu_i && (i \le p), \\ Av_i &= 0 && (i > p) . \end{aligned}$$

The number of $\sigma_i$ that are not $0$ is the rank of $A$. In matrix form, $A = U\Sigma V^*$, where $U$ and $V$ have the columns $u_i$ and $v_i$, and $\Sigma$ has the entries $\sigma_i$ on its diagonal and zeros elsewhere.
:::

*So every matrix is a diagonal matrix, if one may choose an orthonormal basis before the map and another one after it.* No matrix is excluded. It need not be square, and it need not have an eigenvector.

A vector $v = c_1v_1 + \cdots + c_nv_n$ goes to $c_1\sigma_1u_1 + \cdots + c_p\sigma_pu_p$, and by Pythagoras

$$\|Av\|^2 = \sigma_1^2|c_1|^2 + \cdots + \sigma_p^2|c_p|^2 .$$

This formula answers every question about lengths.

:::atom lin.svd.norm | The greatest singular value is the greatest stretching
Let $A$ be an $m$ by $n$ matrix over $\mathbb{R}$ or $\mathbb{C}$ with $m, n \ge 1$. Then

$$\max_{\|v\| = 1}\|Av\| = \sigma_1 .$$

This number is called the *operator norm* $\|A\|$. Moreover, for $1 \le k \le p = \min(m, n)$, every unit vector $v$ in the span of $v_1, \dots, v_k$ satisfies $\|Av\| \ge \sigma_k$, where the $v_i$ belong to a singular value decomposition.
:::

::drills lengths

## How to find them

To look for the longest image is a good proof and a poor recipe. How can one calculate the $\sigma_i$?

The inner products $\langle Ax, Ay \rangle$ of the images determine the lengths of the images and, for real vectors, the angle between any two images that are not $0$. Move one $A$ to the other side: $\langle Ax, Ay \rangle = \langle A^*Ax, y \rangle$, where $A^*$ is [the transposed matrix, with conjugate entries][^star]. *So the square matrix $A^*A$ knows all lengths after the map, and for real vectors all angles between images that are not $0$.*

:::aloud
$A^*$ | A star, or: the adjoint of A
$A^{\mathsf T}$ | A transposed
$U\Sigma V^*$ | U sigma V star
:::

[^star]: For real matrices it is the transpose: [What is the adjoint of an operator?](/read/dev.lin.spectral.adjoint.tests-for-an-equation)

:::pause
Let the $v_i$ be as in the theorem. What is $A^*Av_i$?
+++
$\langle A^*Av_i, v_j \rangle = \langle Av_i, Av_j \rangle$. This is $0$ for $i \ne j$, and it is $\sigma_i^2$ for $i = j \le p$. So $A^*Av_i = \sigma_i^2v_i$ for $i \le p$, and $A^*Av_i = 0$ for $i > p$, because then $Av_i = 0$. The $v_i$ are eigenvectors of $A^*A$. The eigenvalues are the squares $\sigma_1^2, \dots, \sigma_p^2$ and $n - p$ more zeros.
:::

:::atom lin.svd.uniqueness | The singular values are determined by the matrix
Let $A$ be an $m$ by $n$ matrix over $\mathbb{R}$ or $\mathbb{C}$, and let $p = \min(m, n)$. In every singular value decomposition of $A$ the list $\sigma_1 \ge \cdots \ge \sigma_p$ is the same: $\sigma_i^2$ is the $i$-th largest eigenvalue of $A^*A$. The numbers $\sigma_i$ are called the *singular values* of $A$. The matrices $A$ and $A^*$ have the same singular values.
:::

For example, let $A = \begin{pmatrix} 3 & 0 \\ 4 & 5 \end{pmatrix}$. Then $A^{\mathsf T}A = \begin{pmatrix} 25 & 20 \\ 20 & 25 \end{pmatrix}$.

:::pause
Find the eigenvectors and eigenvalues of $A^{\mathsf T}A$. Which cross stays a cross under $A$? Check it.
+++
$(1, 1)$ belongs to $45$, and $(1, -1)$ to $5$. So the singular values are $\sqrt{45}$ and $\sqrt5$. The images are $A(1, 1) = (3, 9)$ and $A(1, -1) = (3, -1)$, and $3 \cdot 3 - 9 \cdot 1 = 0$. They are perpendicular.
:::

The map that you pulled at the beginning has its numbers too.

::live lin-svd/own-map show=longest

The last sentence of the theorem has a nice reason. For $i \le p$ it follows from $Av_i = \sigma_iu_i$ that $A^*u_i = \sigma_iv_i$: [the adjoint goes back along the same axes][^back], and it stretches by the same numbers. If $A$ is invertible, the inverse goes back too, but it divides by these numbers. So it is the adjoint exactly if all of them are $1$.

[^back]: $\langle A^*u_i, v_j \rangle = \langle u_i, Av_j \rangle$ is $\sigma_i$ for $j = i$ and $0$ for all other $j$. If $m > p$, the $u_i$ with $i > p$ are perpendicular to all $Av_j$, so $A^*u_i = 0$ for them.

For real $A$ one could also begin with $A^{\mathsf T}A$ and use [the theorem on symmetric matrices](/read/dev.lin.spectral.symmetric.tilted-ellipse) to get the $v_i$ at once. For complex $A$ one needs the same theorem for matrices with $B^* = B$. Our proof did not need that theorem. It has looked for the longest image instead, and this tells what the numbers mean.

## Not the eigenvalues

A square matrix of size at least $1$ has eigenvalues, if one allows complex numbers, and an eigenvalue $\lambda$ also says how much a vector is stretched. So are the singular values just the numbers $|\lambda|$?

:::atom lin.svd.false-absolute-eigenvalues | Too much to hope for
The singular values of a square complex matrix are the absolute values of its eigenvalues, each taken as often as it is a root of the characteristic polynomial.
:::

:::pause
Find the eigenvalues of $\begin{pmatrix} 1 & 100 \\ 0 & 1 \end{pmatrix}$, and a vector of length $1$ that becomes about $100$ times as long.
+++
Both eigenvalues are $1$. But $(0, 1)$ goes to $(100, 1)$. So $\sigma_1 > 100$. The product of the singular values is $1$, since the determinant is $1$. So $\sigma_2 < \frac1{100}$.
:::

An even simpler example is $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. Its eigenvalues are $0$ and $0$, and its singular values are $1$ and $0$.

What is true? An eigenvector of length $1$ is one of the vectors of length $1$, so $|\lambda| \le \sigma_1$. And if $A$ has an orthonormal basis of eigenvectors, as every real symmetric matrix has, then the singular values are the numbers $|\lambda|$. *Eigenvalues speak about one basis on both sides, and they tell what happens when the map is repeated. Singular values speak about one step.*

::live lin-svd/own-map show=eigen

::drills compare

:::write whole-proof proof | Perpendicular stays perpendicular
Let $A$ be a real $m$ by $n$ matrix, and let $v_1$ be a vector of length $1$ such that $\|Av\| \le \|Av_1\|$ for all $v$ of length $1$. Prove without looking back: if $w$ is perpendicular to $v_1$, then $Aw$ is perpendicular to $Av_1$.
+++ hint
Compare $v_1$ with $v_1 + \varepsilon w$ for small $\varepsilon$.
+++
Let $\sigma = \|Av_1\|$. For every vector $x$ we have $\|Ax\| \le \sigma\|x\|$: for $x \ne 0$ divide by the length. Take $x = v_1 + \varepsilon w$. As $w$ is perpendicular to $v_1$, $\|x\|^2 = 1 + \varepsilon^2\|w\|^2$. So

$$\sigma^2 + 2\varepsilon c + \varepsilon^2\|Aw\|^2 \le \sigma^2 + \varepsilon^2\sigma^2\|w\|^2$$

with $c = \langle Av_1, Aw \rangle$.

Hence $2\varepsilon c \le \varepsilon^2\sigma^2\|w\|^2$ for all real $\varepsilon$. For $\varepsilon > 0$ this says $2c \le \varepsilon\sigma^2\|w\|^2$, and so $c \le 0$. The same argument with $-w$ in place of $w$ gives $c \ge 0$. So $c = 0$.
:::

:::recall guess
This was your description of one arm of the cross:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For every real or complex matrix there is an orthonormal basis whose images are perpendicular to each other. One finds it by looking for the longest image again and again.
- The first $p = \min(m, n)$ of the lengths of these images, in decreasing order, are the singular values. They depend only on the matrix, and their squares are the $p$ largest eigenvalues of $A^*A$.
- If the matrix has at least one row and one column, the largest singular value is the greatest stretching.
- Singular values are in general not the absolute values of the eigenvalues. Eigenvalues can be small while the matrix stretches a lot.
:::

## Problems

:::write two-numbers proof | Which numbers can occur together?
Let $A$ be a complex matrix of size two with the eigenvalues $\lambda_1, \lambda_2$ and the singular values $\sigma_1 \ge \sigma_2$.

(a) Show that $|\lambda_1| \cdot |\lambda_2| = \sigma_1\sigma_2$ and that $\sigma_2 \le |\lambda_i| \le \sigma_1$ for $i = 1, 2$.

(b) Let $\sigma_1 \ge \sigma_2 \ge 0$ and $\lambda_1, \lambda_2 \ge 0$ be real numbers with $\sigma_1 \ge \lambda_1 \ge \lambda_2 \ge \sigma_2$ and $\lambda_1\lambda_2 = \sigma_1\sigma_2$. Find a matrix that has these eigenvalues and these singular values.
+++ hint
(b) Try $\begin{pmatrix} \lambda_1 & x \\ 0 & \lambda_2 \end{pmatrix}$. The trace of $A^{\mathsf T}A$ is the sum of the squares of the entries.
+++
(a) $\sigma_1^2\sigma_2^2$ is the product of the eigenvalues of $A^*A$, so it is $\det A^*A = |\det A|^2 = |\lambda_1\lambda_2|^2$. Let $v$ be an eigenvector of length $1$ for $\lambda_i$. Then $|\lambda_i|^2 = \|Av\|^2 = \sigma_1^2|c_1|^2 + \sigma_2^2|c_2|^2$ with $|c_1|^2 + |c_2|^2 = 1$. This lies between $\sigma_2^2$ and $\sigma_1^2$.

(b) For the matrix in the hint the squares of the singular values have the product $\lambda_1^2\lambda_2^2 = \sigma_1^2\sigma_2^2$ and the sum $\lambda_1^2 + \lambda_2^2 + x^2$. Two numbers are determined by their sum and their product. So we need $x^2 = \sigma_1^2 + \sigma_2^2 - \lambda_1^2 - \lambda_2^2$, and it remains to see that the right side is not negative. As the products are equal, it is $(\sigma_1 - \sigma_2)^2 - (\lambda_1 - \lambda_2)^2$. And $\sigma_1 - \sigma_2 \ge \lambda_1 - \lambda_2 \ge 0$. *So for numbers $\lambda_i \ge 0$ in decreasing order the conditions in (a) are not only necessary. They are also enough.*
:::

:::write same-up-to-turning proof | The same up to turning
Let $G$ be the set of all pairs $(Q, R)$ of a real orthogonal $m$ by $m$ matrix $Q$ and a real orthogonal $n$ by $n$ matrix $R$. The pair acts on the real $m$ by $n$ matrices by $A \mapsto QAR^{-1}$.

(a) Show that this is an action of a group. Show that two matrices lie in one orbit if and only if they have the same singular values.

(b) Compare this with the action of all pairs of *invertible* matrices. What are its orbits?

(c) Let $m = n$, and let the singular values of $A$ be different from each other and not $0$. How many pairs $(Q, R)$ fix $A$?
+++ hint
(c) $QA = AR$. Look at $A^{\mathsf T}A$ and its eigenvectors.
+++
(a) The orthogonal matrices of one size form a group, so the pairs do too, with $(Q, R)(Q^\prime, R^\prime) = (QQ^\prime, RR^\prime)$. And $QQ^\prime A(RR^\prime)^{-1} = Q(Q^\prime AR^{\prime-1})R^{-1}$. If $B = QAR^{-1}$, then $B^{\mathsf T}B = RA^{\mathsf T}AR^{-1}$ has the same eigenvalues as $A^{\mathsf T}A$. So the singular values are the same. Conversely, by the decomposition $A = U\Sigma V^{-1}$ lies in the orbit of $\Sigma$, and so does every other matrix with the same singular values.

(b) There one can also change the lengths. So each singular value that is not $0$ can be made $1$, and only their number is left. [The orbits are the sets of all matrices of one rank.](/read/dev.lin.rank.normal.sixteen-matrices)

(c) $QA = AR$ gives $RA^{\mathsf T}A = A^{\mathsf T}AR$, because $A^{\mathsf T}A = (QA)^{\mathsf T}(QA) = R^{\mathsf T}A^{\mathsf T}AR$. So $R$ keeps the eigenspaces of $A^{\mathsf T}A$. These are $n$ perpendicular lines, and so $Rv_i = \pm v_i$. Each choice of the signs gives one $R$, and $Q = ARA^{-1}$ satisfies $Qu_i = \pm u_i$ with the same signs. So there are $2^n$ pairs. *This is the freedom in the decomposition of such a matrix: one sign for each axis.*
:::
