---
id: dev.lin.canonical.fields.a-real-one
title: Can more numbers make two matrices similar?
status: draft
commission: the reading "can-larger-field-make-similar" of the inquiry "canonical" in docs/proposals/levels (issue 1651)
checks: dev.lin.canonical.fields.a-real-one/checks/
mathematics: dev.lin.canonical.fields.a-real-one/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Let $A$ and $B$ be real matrices, and let $P$ be an invertible matrix with complex entries and $AP = PB$. So $A$ and $B$ describe the same operator, if complex numbers are allowed. Is there also such a $P$ with real entries?

Write $P = X + iY$ with real matrices $X$ and $Y$. Compare the real and the imaginary parts of $AX + iAY = XB + iYB$. You get

$$AX = XB, \qquad AY = YB .$$

So $X$ would do, if it were invertible. Or $Y$. But perhaps neither of them is. For example, with $1$ and $i$ on the diagonal and zeros elsewhere $P$ is invertible, and $X$ and $Y$ are not.

:::write guess line | Write your guess
What else could one try, made from $X$ and $Y$?
:::

## One of infinitely many

Every matrix $X + rY$ with a real number $r$ satisfies $A(X + rY) = (X + rY)B$. So there are infinitely many numbers $r$ to try. We need only one for which $X + rY$ is invertible.

:::pause
Look at $f(z) = \det(X + zY)$. What kind of function is it? What do you know about $f(i)$? Conclude.
+++
The determinant is made from the entries by adding and multiplying. So $f$ is a polynomial in $z$, with real coefficients. And $f(i) = \det P \ne 0$. So $f$ is not the zero polynomial, and it has only finitely many roots. *Some real number $r$ is not a root.* Then $X + rY$ is real and invertible.
:::

So two real matrices that are similar over $\mathbb{C}$ are similar over $\mathbb{R}$. We have not found $r$, but nearly every real number will do.

Choose $X$ and $Y$ yourself, and look for bad numbers $r$.

::live lin-canonical/own-mix

## Not enough numbers

Does this work for every field $K$ and a larger field $L$? The proof needs a number in $K$ that is not one of finitely many roots. If $K$ is finite, there may be none.

Take [the field with four elements][^four] $L = \{0, 1, \omega, \omega + 1\}$ with $\omega^2 = \omega + 1$. It contains the field $K = \{0, 1\}$. Let $P$ have $1, \omega, \omega^2$ on the diagonal and zeros elsewhere. It is invertible.

[^four]: Here $1 + 1 = 0$. So $\omega^3 = \omega^2 + \omega = 1$. The number $\omega$ satisfies $t^2 + t + 1 = 0$, which has no solution in $K$.

:::pause
Write $P = X + \omega Y$ with $X$ and $Y$ over $K$. Is one of the matrices $X$, $Y$, $X + Y$ invertible?
+++
$X$ has the diagonal $1, 0, 1$, and $Y$ has the diagonal $0, 1, 1$. So $X + Y$ has the diagonal $1, 1, 0$. Each of them has a zero there, and none is invertible. The polynomial $\det(X + zY) = z(1 + z)$ is not the zero polynomial, but it is $0$ at both elements of $K$.
:::

So the proof fails for small fields. Is the theorem false there, or do we only need another proof? In the example $P$ connects the identity with the identity, and these are certainly similar over $K$. So this is no counterexample.

*Do not look for $P$. Look for numbers that decide.*

## Ranks do not see the field

We know such numbers. [Over every field an operator on a space of finite dimension is a sum of cyclic pieces][^list] whose polynomials $f_1, \dots, f_k$ divide each other. The list of these polynomials is its name. We want to read this list from ranks. Take an irreducible polynomial $p$, and look at the powers $p(T)^e$.

[^list]: A cyclic piece is spanned by $u, Tu, T^2u, \dots$ Its polynomial $f$ is the monic one of least degree with $f(T)u = 0$, and its dimension is the degree of $f$: [Is there a normal form when the eigenvalues are missing?](/read/dev.lin.canonical.cyclic.six-of-168)

:::pause
Take one cyclic piece with the polynomial $f = p^ag$, where $p$ does not divide $g$. What is the smallest polynomial that kills the vector $p(T)^eu$? How large is the piece that this vector spans?
+++
$h(T)p(T)^eu = 0$ means that $f$ divides $hp^e$. If $e \le a$, this means that $p^{a-e}g$ divides $h$. If $e > a$, it means that $g$ divides $h$. So the image of $p(T)^e$ on the piece has the dimension $\deg f - e\deg p$ for $e \le a$, and from there on it does not change.
:::

So with each step the rank falls by $\deg p$, as long as $p^e$ divides $f$. Add over all pieces.

:::atom lin.canonical.rank-count | Ranks count the pieces
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$. Suppose that $V = U_1 \oplus \cdots \oplus U_k$, where $U_i$ is the cyclic subspace of a vector $u_i$, and let $f_i$ be the monic polynomial of least degree with $f_i(T)u_i = 0$. Let $p \in K[t]$ be irreducible, and let $e \ge 1$. Then the number of indices $i$ for which $p^e$ divides $f_i$ is

$$\frac{\operatorname{rank}p(T)^{e-1} - \operatorname{rank}p(T)^e}{\deg p} .$$
:::

Now take a list in which every piece is different from $0$ and each polynomial divides the next. Then the ones that $p^e$ divides are the last ones in the list. So these numbers determine the exponent of $p$ in $f_k$, in $f_{k-1}$, and so on. This holds for every $p$. *So the ranks determine the list, and the list determines the operator up to the choice of a basis.*

:::atom lin.canonical.same-ranks | Ranks decide whether two matrices are similar
Let $A$ and $B$ be $n$ by $n$ matrices over a field $K$, with $n \ge 1$. The following are equivalent.

(a) $A$ and $B$ are similar over $K$, that is, $B = P^{-1}AP$ for an invertible matrix $P$ over $K$.

(b) $\operatorname{rank}h(A) = \operatorname{rank}h(B)$ for every polynomial $h \in K[t]$.

(c) $\operatorname{rank}p(A)^e = \operatorname{rank}p(B)^e$ for every irreducible factor $p \in K[t]$ of $\chi_A$ and $1 \le e \le n$.
:::

Condition (c) is a test with finitely many ranks. Why are the factors of $\chi_A$ enough? Take one monic polynomial for each of them. The ranks give its exponents in the list of $A$ and in the list of $B$, and these are the same. For $A$ the degrees of all these powers together are $n$. So they are $n$ for $B$ too, and there is no place left for another factor. Condition (b) is better for proofs, because it does not mention factors. A polynomial may be irreducible over $K$ and have factors over $L$. But a polynomial over $K$ is also a polynomial over $L$.

:::pause
Let $A$ and $B$ have entries in $K$, and let them be similar over the larger field $L$. Show that they are similar over $K$. (What do you know about the rank of a matrix with entries in $K$, calculated in $L$?)
+++
Let $h$ be a polynomial over $K$. The matrices $h(A)$ and $h(B)$ are similar over $L$, so they have the same rank over $L$. Their entries lie in $K$, and [the rank is the same in both fields][^same-rank]. So (b) holds over $K$.
:::

[^same-rank]: The rank is the size of the largest square part whose determinant is not $0$. A determinant is calculated from the entries, and it does not matter in which field: [How does the rank show without any choice?](/read/dev.lin.rank.minors.root-in-the-answer)

*More numbers do not make more matrices similar.* This is true for every field, large or small.

::drills ranks

## A gift: the transpose

The same condition (b) gives an answer to another old question. What have a square matrix $A$ and its transpose $A^{\mathsf T}$ in common?

:::pause
Show that every square matrix $A$ over a field is similar to $A^{\mathsf T}$.
+++
$h(A^{\mathsf T}) = h(A)^{\mathsf T}$ for every polynomial $h$, and a matrix has the same rank as its transpose. So all ranks agree.
:::

This proof does not show a matrix $S$ with $SA = A^{\mathsf T}S$. For one cyclic piece there is a beautiful one. Let $A = \begin{pmatrix} 0 & -c \\ 1 & -b \end{pmatrix}$, which belongs to the polynomial $t^2 + bt + c$. Try

$$S = \begin{pmatrix} 0 & 1 \\ 1 & -b \end{pmatrix}, \qquad SA = \begin{pmatrix} 1 & -b \\ -b & b^2 - c \end{pmatrix} .$$

Both $S$ and $SA$ are symmetric. So $SA = (SA)^{\mathsf T} = A^{\mathsf T}S$, and $S$ is invertible. For larger pieces [something similar works][^larger].

[^larger]: Think of the piece as the polynomials modulo $f$, with $T$ as multiplication by $t$. Let $\lambda(g)$ be the coefficient of $t^{d-1}$ in the remainder of $g$, where $d$ is the degree of $f$. The entries of $S$ are the numbers $\lambda(t^it^j)$. It does not matter which factor is multiplied by $t$, and this is the equation $SA = A^{\mathsf T}S$. Moreover, the entry is $0$ for $i + j < d - 1$ and $1$ for $i + j = d - 1$. So $S$ with its columns in reverse order is triangular with $1$ on the diagonal, and $S$ is invertible. If $A = PCP^{-1}$, where $C$ has such pieces on the diagonal and $S_0$ the matrices that belong to them, then $(P^{-1})^{\mathsf T}S_0P^{-1}$ is a matrix $S$ for $A$.

:::atom lin.second.transpose | A matrix as a product of two symmetric ones
(Frobenius) Let $K$ be a field and $A$ an $n \times n$ matrix over $K$ with $n \ge 1$.

(a) There is an invertible symmetric matrix $S$ with $SA = A^{\mathsf T}S$. So $A$ is similar to $A^{\mathsf T}$, and a symmetric matrix provides the similarity.

(b) $A = S_1S_2$ with symmetric matrices $S_1, S_2$ over $K$, of which $S_1$ is invertible.
:::

::proofs transpose

Part (a) says that every operator on a space of finite dimension is [self-adjoint][^self-adjoint] for some symmetric form, although this form may give the value $0$ to a vector that is not $0$.

[^self-adjoint]: For the form $b(x, y) = x^{\mathsf T}Sy$ we have $b(Ax, y) = b(x, Ay)$. On such forms: [What does a form say without lengths?](/read/dev.lin.nearest.form.perpendicular-to-itself)

## Fewer numbers than a field

We went from $L$ down to $K$, and nothing was lost. Can one go down to the integers? Let $A$ and $B$ have integer entries, and let them be similar over $\mathbb{Q}$. Now we ask for a $P$ such that $P$ and $P^{-1}$ have integer entries. The integers are not a field, and one cannot divide.

:::atom lin.canonical.false-integers | Too much to hope for
Let $A$ and $B$ be square matrices with integer entries, and let $B = P^{-1}AP$ for an invertible matrix $P$ with rational entries. Then there is such a matrix $P$ for which $P$ and $P^{-1}$ have integer entries.
:::

Take

$$A = \begin{pmatrix} 0 & -5 \\ 1 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} -1 & -3 \\ 2 & 1 \end{pmatrix} .$$

Both have the characteristic polynomial $t^2 + 5$, which is irreducible over $\mathbb{Q}$. So over $\mathbb{Q}$ they are similar. How can one see a difference over the integers? Take an integer vector $v = (x, y)$, and [the area][^area] of the parallelogram with the sides $v$ and $Av$:

$$\begin{aligned} \det(v, Av) &= x^2 + 5y^2, \\ \det(v, Bv) &= 2x^2 + 2xy + 3y^2 . \end{aligned}$$

[^area]: ![lattices]
  The areas as squares of lengths. On the left the integer vectors $(x, y)$ are drawn so that the square of the length is $x^2 + 5y^2$, on the right $2x^2 + 2xy + 3y^2$. The circle has radius $1$. On the left it goes through two of the points, and on the right through none.

:::pause
Suppose that $QA = BQ$, where $Q$ and $Q^{-1}$ have integer entries. Compare the area for $v$ and $A$ with the area for $Qv$ and $B$. Then find a contradiction.
+++
$\det Q$ and $\det Q^{-1}$ are integers with the product $1$, so $\det Q = \pm 1$. And $\det(Qv, BQv) = \det(Qv, QAv) = \det Q \cdot \det(v, Av)$. So up to sign both matrices give the same areas.

With $A$ the vector $(1, 0)$ gives the area $1$. But $2x^2 + 2xy + 3y^2 = x^2 + (x + y)^2 + 2y^2$ is never $1$ and never $-1$ for integers: for $y \ne 0$ it is at least $2$, and for $y = 0$ it is $2x^2$.
:::

*If a change of basis over a larger field makes two matrices the same, there is also one over the smaller field. From the rational numbers to the integers this is false.*

::drills integers

Test whole matrices of your own.

::live lin-canonical/own-areas

:::write whole-proof proof | A real one
Let $A$ and $B$ be real $n$ by $n$ matrices, and let $AP = PB$ with an invertible complex matrix $P$. Prove without looking back that $AR = RB$ for an invertible real matrix $R$.
+++ hint
$P = X + iY$, and the polynomial $\det(X + zY)$.
+++
Write $P = X + iY$ with real $X$ and $Y$. The real and the imaginary part of $AP = PB$ are $AX = XB$ and $AY = YB$. So $A(X + rY) = (X + rY)B$ for every real $r$.

The function $f(z) = \det(X + zY)$ is a polynomial, and $f(i) = \det P \ne 0$. So $f$ is not the zero polynomial and has at most $n$ roots. Choose a real number $r$ that is not a root, and put $R = X + rY$. Then $\det R = f(r) \ne 0$.
:::

:::recall guess
This was your idea:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From a complex change of basis one gets a real one. A polynomial that is not zero misses $0$ at nearly every real number. Over a finite field this argument can fail.
- Two matrices over a field are similar exactly if every polynomial has the same rank at both.
- A rank is the same in a larger field. So a larger field does not make more matrices similar.
- For the same reason every square matrix over a field is similar to its transpose.
- Over the integers this is different. Two integer matrices can be similar over the rational numbers and not over the integers.
:::

## Problems

::problem x.lin.canonical.real-similar

:::write square-lattice proof | Only one quarter turn
Let $A$ be a $2$ by $2$ matrix with integer entries and $A^2 = -I$. We want to show that $A$ is similar over the integers to $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. For $v \in \mathbb{R}^2$ let $q(v) = \det(v, Av)$.

(a) Show that $q(xv + yAv) = (x^2 + y^2)q(v)$ for real numbers $x, y$, and that $q(v) \ne 0$ for $v \ne 0$. Why does $q$ have the same sign for all $v \ne 0$?

(b) Among the integer vectors $v \ne 0$ choose one with the smallest $|q(v)|$. Show that every integer vector is $xv + yAv$ with integers $x$ and $y$.

(c) Conclude. Where does the argument break for $A^2 = -5I$?
+++ hint
(b) Write an integer vector as $xv + yAv$ with real $x, y$, and take the nearest integers away. What is left is small.
+++
(a) $A(xv + yAv) = xAv - yv$. So $q(xv + yAv) = \det(xv + yAv, xAv - yv) = x^2\det(v, Av) - y^2\det(Av, v) = (x^2 + y^2)q(v)$. If $q(v) = 0$ with $v \ne 0$, then $Av = cv$ and $-v = A^2v = c^2v$, so $c^2 = -1$. No real number $c$ does this. So for $v \ne 0$ the vectors $v$ and $Av$ are a basis, and each $w \ne 0$ is $xv + yAv$. So $q(w)$ has the sign of $q(v)$.

(b) Let $w = xv + yAv$ be an integer vector. Let $x^\prime$ and $y^\prime$ be integers with $|x - x^\prime| \le \frac12$ and $|y - y^\prime| \le \frac12$. Then $w - x^\prime v - y^\prime Av$ is an integer vector, and by (a) its $|q|$ is at most $(\frac14 + \frac14)|q(v)| < |q(v)|$. As $|q(v)|$ was the smallest, this vector is $0$. So $w = x^\prime v + y^\prime Av$.

(c) So the matrix $P$ with the columns $v$ and $Av$ reaches all integer vectors, and $P^{-1}$ has integer entries. In this basis $v$ goes to $Av$, and $Av$ goes to $-v$. So $P^{-1}AP = J$.

For $A^2 = -5I$ we get $q(xv + yAv) = (x^2 + 5y^2)q(v)$. What is left can now have the size $\frac14 + \frac54 = \frac32$, and this is not smaller than $1$. *The square has no point far from all its corners. The long rectangle has one, and there is room for another lattice.* The same difference shows when one divides. Let $a$ and $b$ be integers. In the numbers $a + bi$ one can always divide so that the remainder has a smaller absolute value than the divisor. In the numbers $a + b\sqrt{-5}$ one cannot: the square of the distance of $\frac{1 + \sqrt{-5}}2$ from each of them is at least $\frac32$, so $1 + \sqrt{-5}$ cannot be divided by $2$ in this way.
:::
