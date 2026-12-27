---
id: dev.lin.nearest.steps.parabola-and-lines
title: What does the procedure of Gram and Schmidt give?
status: draft
commission: the reading "what-gram-schmidt-s-procedure" of the inquiry "nearest" in docs/proposals/levels (issue 1297)
checks: dev.lin.nearest.steps.parabola-and-lines/checks/
mathematics: dev.lin.nearest.steps.parabola-and-lines/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Draw the parabola $y = x^2$ for $x$ between $-1$ and $1$. Now choose a line $y = a + bx$, and at each $x$ measure the difference between the line and the parabola. Square these differences, and take their average over all $x$. Which line makes this average least?

There are infinitely many lines, with two numbers to choose. One could try many of them. But we have learned to look for something else: a right angle. For this, polynomials must be vectors, and there must be a product for which this average is, up to a fixed factor, the square of a distance.

:::write guess line | Draw your line
Draw the parabola and the line that you think is best. How steep is it? At which height does it cross the axis $x = 0$?
:::

## Polynomials with right angles

For real polynomials put

$$\langle f, g \rangle = \int_{-1}^{1} f(x)\,g(x)\,dx .$$

:::aloud
$\int_{-1}^{1} f(x)\,g(x)\,dx$ | the integral from minus one to one of f of x, g of x, d x
:::

This is an [inner product][^inner]. The number $\|f - g\|^2$ is the integral of the square of the difference, and half of it is the average over the interval of length $2$. So the question is: which point of the space of all $a + bx$ is [nearest][^nearest] to $x^2$?

[^inner]: It is linear in both places and symmetric. If $\langle f, f \rangle = 0$, the integral of $f(x)^2$ is $0$. This function is continuous and never negative. So $f$ is $0$ on the whole interval, and a polynomial with infinitely many roots is $0$.

[^nearest]: The point $p$ of a subspace $U$ with $v - p$ perpendicular to $U$. See [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

:::pause
Calculate $\langle 1, x \rangle$, $\langle x^2, 1 \rangle$, $\langle x^2, x \rangle$ and $\langle 1, 1 \rangle$. Find the shadow of $x^2$ on the space of all $a + bx$.
+++
The integral of an odd power from $-1$ to $1$ is $0$. So $1$ and $x$ are perpendicular, and $x^2$ is perpendicular to $x$. Further $\langle x^2, 1 \rangle = \frac23$ and $\langle 1, 1 \rangle = 2$. So the shadow is

$$\frac{\langle x^2, 1 \rangle}{\langle 1, 1 \rangle} \cdot 1 + 0 \cdot x = \frac13 .$$
:::

The best line is [horizontal][^parabola], at the height $\frac13$. And what is left, $x^2 - \frac13$, is perpendicular to $1$ and to $x$. So with no effort we have found *three* polynomials that are perpendicular to each other:

$$1, \qquad x, \qquad x^2 - \tfrac13 .$$

*What is left over is the next member.* This can be done with every list of vectors.

::live lin-nearest/best-line

[^parabola]: ![parabola]
  The parabola and its best line. The thin strokes are the differences. The average of the squares of the differences is $\frac{4}{45}$.

## One step, again and again

Let $v_1, v_2, \dots$ be a list of vectors in an [inner product space](/read/dev.lin.nearest.length.at-most-three). From each new vector take away its shadow on the span of the earlier ones.

:::atom lin.rail.next | One step of the procedure of Gram and Schmidt
Let $V$ be an inner product space over $\mathbb{R}$ or $\mathbb{C}$, let $k \ge 0$ and $v_1, \dots, v_{k+1} \in V$. Suppose that $u_1, \dots, u_k$ are nonzero, that $\langle u_i, u_j \rangle = 0$ for $i \ne j$, and that $u_1, \dots, u_k$ span the same subspace $W$ as $v_1, \dots, v_k$. Put

$$p = \sum_{i=1}^{k} \frac{\langle v_{k+1}, u_i \rangle}{\langle u_i, u_i \rangle}\,u_i, \qquad r = v_{k+1} - p .$$

1. The vector $p$ lies in $W$, and $r$ is orthogonal to every vector of $W$.
2. $r = 0$ if and only if $v_{k+1} \in W$.
3. $u_1, \dots, u_k, r$ span the same subspace as $v_1, \dots, v_{k+1}$.
4. If $v_1, \dots, v_{k+1}$ are linearly independent, then $r \ne 0$. So $u_1, \dots, u_k, r$ are again nonzero and mutually orthogonal, and the step can be repeated with the next vector.
:::

Why is this so? The vector $p$ is the shadow of $v_{k+1}$ on $W$. You will write out the proof below.

If $r = 0$, one leaves this vector out and goes on. At the end one may divide each vector by its length. Then the list is [orthonormal][^orthonormal].

[^orthonormal]: Each vector has the length $1$, and any two of them are perpendicular.

:::pause
Take the usual product on $\mathbb{R}^3$. Do the steps for $v_1 = (1, 1, 0)$ and $v_2 = (1, 0, 1)$. And what happens if somebody gives you $v_3 = (2, 1, 1)$ as the third vector?
+++
$u_1 = (1, 1, 0)$ and $u_2 = v_2 - \frac12u_1 = \left(\frac12, -\frac12, 1\right)$. For $v_3$ the shadow is $\frac32u_1 + \frac{3/2}{3/2}u_2 = \left(\frac32, \frac32, 0\right) + \left(\frac12, -\frac12, 1\right) = (2, 1, 1)$. So $r = 0$: the procedure tells us that $v_3 = v_1 + v_2$ brings nothing new.
:::

::drills steps

## What we may now use

In the reading on shadows we took an orthonormal basis for granted. Now we have one.

:::atom lin.spectral.orthonormal-basis | Orthonormal bases and orthogonal complements
Let $V$ be an inner product space of finite dimension over $\mathbb{R}$ or $\mathbb{C}$.

(a) Every orthonormal list in $V$ can be extended to an orthonormal basis of $V$. In particular $V$ has an orthonormal basis.

(b) For a subspace $U$ let $U^\perp$ be the set of all $v \in V$ with $\langle v, u \rangle = 0$ for every $u \in U$. Then $V = U \oplus U^\perp$, so $\dim U^\perp = \dim V - \dim U$ and $(U^\perp)^\perp = U$.
:::

For (a) extend the list to a basis. This is possible, because an orthonormal list is independent. Then use the procedure from the first new vector on, and divide each new vector by its length. The vectors of the old list do not change.

For (b) take the shadow of $v$ on $U$. What is left lies in $U^\perp$. And a vector that lies in $U$ and in $U^\perp$ is perpendicular to itself, so it is $0$. This gives $V = U \oplus U^\perp$ and the dimensions. Finally $U$ lies in $(U^\perp)^\perp$ and has the same dimension, so the two are equal.

In an orthonormal basis all calculations are as in $\mathbb{R}^n$ or $\mathbb{C}^n$. If $v = \sum x_ie_i$ and $w = \sum y_ie_i$, then $\langle v, w \rangle = \sum x_i\overline{y_i}$. *So over $\mathbb{R}$, and over $\mathbb{C}$, there is in each finite dimension only one inner product, up to the choice of a basis.*

And if there is no finite basis? If the vectors are given as a sequence $v_1, v_2, v_3, \dots$, the procedure goes on for ever, and each step needs only finitely many of the earlier vectors. From $1, x, x^2, x^3, \dots$ one gets one polynomial of each degree, any two of them perpendicular. They are, up to factors, the *Legendre polynomials*.

::drills bases

## The lengths of what is left

How large is a [slanted box][^box] with the edges $a_1, \dots, a_n$ in $\mathbb{R}^n$? One takes away from each edge its shadow on the earlier ones. This does not change the volume, and at the end the box is straight.

[^box]: ![box]
  The second edge loses its shadow on the first one. The green box is straight, and it has the same area as the slanted one. Its edge $b_2$ is shorter than $a_2$.

Let $A$ be the matrix with the columns $a_1, \dots, a_n$. [Adding to a column a combination of the others does not change the determinant.][^det] Let $b_1, \dots, b_n$ be what is left of the columns, and $B$ the matrix with these columns. Change the last column first, then the one before it, and so on. Then the earlier columns are still the old ones, and at the end $\det B = \det A$. All this holds over $\mathbb{C}$ too.

[^det]: See [Why are all volumes multiples of one?](/read/dev.lin.det.unique.twenty-seven-terms)

:::pause
Let $B^*$ be the matrix $B$, transposed and with all entries conjugated. What are the entries of $B^*B$? And what is $|\det B|$?
+++
The entry in the row $i$ and the column $j$ is $\langle b_j, b_i \rangle$. So $B^*B$ is diagonal, with the entries $\|b_i\|^2$. Its determinant is $\overline{\det B} \cdot \det B = |\det B|^2$. So $|\det B| = \|b_1\| \cdots \|b_n\|$.
:::

And $a_j$ is the sum of $b_j$ and its shadow, which is perpendicular to $b_j$. So by Pythagoras $\|b_j\| \le \|a_j\|$. This gives a bound for every determinant.

:::atom lin.svd.hadamard | Hadamard's inequality for determinants
Let $A$ be an $n$ by $n$ matrix over $\mathbb{R}$ or $\mathbb{C}$ with columns $a_1, \dots, a_n$. Then

$$|\det A| \le \|a_1\|\,\|a_2\| \cdots \|a_n\| .$$

If the columns are perpendicular to each other, equality holds.
:::

::live lin-nearest/own-rest show=box

::proofs heights

The table $A^*A$ holds all products of the columns. Such a table is useful for any vectors $v_1, \dots, v_k$ of an inner product space, also if they are fewer than the dimension: put $\langle v_j, v_i \rangle$ in the row $i$ and the column $j$. *They are independent exactly if the determinant of the table of their products is not $0$.* For let $w = \sum x_jv_j$. The combination of the columns with the same numbers $x_j$ has the entries $\langle w, v_i \rangle$. If all of them are $0$, then $w$ is perpendicular to itself, and so $w = 0$. So each relation between the columns is a relation between the vectors, and the other way round.

::drills volumes

:::write whole-proof proof | One step
Let $u_1, \dots, u_k$ be nonzero vectors in an inner product space, any two of them perpendicular, and let $W$ be their span. For a vector $v$ put $r = v - \sum_i \frac{\langle v, u_i \rangle}{\langle u_i, u_i \rangle}u_i$. Prove without looking back:

(a) $r$ is perpendicular to every vector of $W$.

(b) $r = 0$ exactly if $v \in W$.

(c) Every inner product space of finite dimension has an orthonormal basis.
+++ hint
(b) If $v \in W$, then $r \in W$. What follows from (a)?
+++
(a) In $\langle r, u_j \rangle = \langle v, u_j \rangle - \sum_i \frac{\langle v, u_i \rangle}{\langle u_i, u_i \rangle}\langle u_i, u_j \rangle$ only the term $i = j$ is left. It is $\langle v, u_j \rangle$. So $\langle r, u_j \rangle = 0$ for each $j$, and as the $u_j$ span $W$, $r$ is perpendicular to all of $W$.

(b) If $r = 0$, then $v$ is a combination of the $u_i$. Conversely, if $v \in W$, then $r \in W$. By (a) $r$ is perpendicular to itself. So $r = 0$.

(c) Take a basis $v_1, \dots, v_n$. If $n = 0$, the empty list will do. Otherwise begin with $u_1 = v_1$, which is not $0$. Suppose that $u_1, \dots, u_k$ are nonzero, perpendicular to each other, and span the same subspace as $v_1, \dots, v_k$. Then $v_{k+1}$ is not in this subspace, so by (b) the vector $u_{k+1}$ that is left of $v_{k+1}$ is not $0$. By (a) it is perpendicular to the earlier ones. And $u_1, \dots, u_{k+1}$ span the same subspace as $v_1, \dots, v_{k+1}$, because $u_{k+1}$ and $v_{k+1}$ differ by a vector of the earlier subspace. After $n$ steps there are $n$ perpendicular vectors that span the space. Divide each by its length.
:::

:::recall guess
This was the line that you drew:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From each new vector take away its shadow on the span of the earlier ones. What is left is perpendicular to them, and it is $0$ exactly if the vector brings nothing new.
- Every inner product space of finite dimension has an orthonormal basis, and each orthonormal list can be completed to one.
- The volume of a box is the product of the lengths of what is left. So a determinant is, in absolute value, at most the product of the lengths of its columns.
- Vectors are independent exactly if the determinant of the table of their products is not $0$.
:::

## Problems

:::write plus-and-minus proof | Determinants of plus and minus one
Let $A$ be an $n$ by $n$ matrix in which each entry is $1$ or $-1$.

(a) Show that $|\det A| \le n^{n/2}$. When is this an equality?

(b) Find such matrices with equality for $n = 2$ and $n = 4$.

(c) Let $n = 3$. The bound is about $5.196$. Show that $\det A$ is divisible by $4$, and find the largest value.

(d) Let $n \ge 3$. Show that equality is possible only if $n$ is divisible by $4$.
+++ hint
(c) Add the first row to the others. (d) Compare three columns. You may change signs in whole rows, so that the first column consists of ones.
+++
(a) Each column has the length $\sqrt n$. So this is Hadamard's inequality. If the columns are perpendicular, there is equality. Conversely, let there be equality. All lengths are not $0$, and in $|\det A| = \|b_1\| \cdots \|b_n\| \le \|a_1\| \cdots \|a_n\|$ each $\|b_j\|$ must be $\|a_j\|$. So no shadow was taken away, and the columns are perpendicular.

(b) $H = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ has the determinant $-2$. For $n = 4$ take $\begin{pmatrix} H & H \\ H & -H \end{pmatrix}$. Its columns are perpendicular, so the determinant is $16$ or $-16$. (It is $16$.)

(c) If one adds the first row to the second and to the third, these two rows have only the entries $0, 2, -2$. The determinant does not change, and a factor $2$ comes out of each of the two rows. So it is divisible by $4$, and at most $5.196$ in absolute value. So it is $0$, $4$ or $-4$. For example $\begin{pmatrix} -1 & 1 & 1 \\ 1 & -1 & 1 \\ 1 & 1 & -1 \end{pmatrix}$ has the determinant $4$.

(d) Changing the sign of a row changes no product of columns. So let the first column consist of ones. The second column is perpendicular to it, so it has as many $1$ as $-1$. The same holds for the third. Let $s$ be the number of rows in which both the second and the third are $1$. Then there are $\frac n2 - s$ rows with $(1, -1)$, as many with $(-1, 1)$, and $s$ with $(-1, -1)$. The product of the two columns is $2s - 2\left(\frac n2 - s\right) = 4s - n$. It must be $0$, so $n = 4s$.

*Is there such a matrix for every $n$ that is divisible by $4$? This is [an open question](https://arxiv.org/abs/2610.27175).*
:::

:::write roots-inside proof | Where are the roots?
Let $p_n$ be a real polynomial of degree $n \ge 1$ that is perpendicular to all real polynomials of smaller degree, for $\langle f, g \rangle = \int_{-1}^{1} f(x)g(x)\,dx$.

(a) Find $p_3$ with highest coefficient $1$, and its roots.

(b) Show that $p_n$ changes its sign at least once between $-1$ and $1$.

(c) Show that $p_n$ has $n$ different real roots, and that all of them lie between $-1$ and $1$.
+++ hint
(c) Let $c_1, \dots, c_m$ be the places between $-1$ and $1$ where $p_n$ changes its sign, and multiply $p_n$ by $(x - c_1)\cdots(x - c_m)$.
+++
(a) From $x^3$ take away its shadows on $1$, $x$ and $x^2 - \frac13$. Only the one on $x$ is not $0$: $\frac{\langle x^3, x \rangle}{\langle x, x \rangle} = \frac{2/5}{2/3} = \frac35$. So $p_3 = x^3 - \frac35x$, with the roots $0$ and $\pm\sqrt{3/5}$.

(b) $p_n$ is perpendicular to $1$, so its integral is $0$. If it did not change its sign, it would be $0$ on the interval, and so the zero polynomial.

(c) Let $c_1, \dots, c_m$ be as in the hint, and $q = (x - c_1)\cdots(x - c_m)$. Then $p_nq$ does not change its sign between $-1$ and $1$, and it is not the zero polynomial. So $\langle p_n, q \rangle \ne 0$. So $q$ cannot have a degree smaller than $n$, that is, $m \ge n$. A polynomial of degree $n$ has at most $n$ roots. So $m = n$, and these are all of them.

*With these $n$ roots one can calculate the integral of each polynomial of degree smaller than $2n$ from its values at the roots. This is due to Gauss, and we do not prove it here.*
:::

:::write distance-by-determinants proof | A distance made of determinants
For vectors $v_1, \dots, v_k$ of a real or complex inner product space let $G(v_1, \dots, v_k)$ be the determinant of the table of all products $\langle v_j, v_i \rangle$.

(a) Show that $G(v_1, \dots, v_k)$ does not change if one adds to $v_k$ a combination of the others.

(b) Let $v_1, \dots, v_k$ be independent, and let $d$ be the distance of a vector $v$ from their span. Show that
$$d^2 = \frac{G(v_1, \dots, v_k, v)}{G(v_1, \dots, v_k)} .$$

(c) Find the distance of $(1, 0, 0)$ from the plane spanned by $(1, 1, 0)$ and $(0, 1, 1)$.
+++ hint
(a) What happens to the rows and the columns of the table? (b) Replace $v$ by what is left of it after its shadow is taken away.
+++
(a) If one adds $c\,v_1$ to $v_k$, the last column of the table changes by $c$ times the first column, and then the last row by $\overline c$ times the first row. Neither changes the determinant. For the other vectors it is the same.

(b) Let $r$ be what is left of $v$ after its shadow is taken away. By (a) $G(v_1, \dots, v_k, v) = G(v_1, \dots, v_k, r)$. In the table for $v_1, \dots, v_k, r$ the last row and the last column are $0$, except for the corner $\langle r, r \rangle = d^2$. So the determinant is $G(v_1, \dots, v_k) \cdot d^2$. And $G(v_1, \dots, v_k) \ne 0$, because the vectors are independent.

(c) $G$ of the two vectors is $\det\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} = 3$. With $(1, 0, 0)$ it is $\det\begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & 0 \\ 1 & 0 & 1 \end{pmatrix} = 1$. So $d = \frac{1}{\sqrt 3}$. *No basis was made perpendicular, and no shadow was calculated.*
:::
