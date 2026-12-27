---
id: dev.lin.det.maps.same-factor
title: What does a linear map do to every volume?
status: draft
commission: the reading "what-map-do-to-volume" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.maps.same-factor/checks/
mathematics: dev.lin.det.maps.same-factor/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Let $T$ send the vector $(x, y)$ of the plane to $(3x + 2y,\; x + 3y)$. We apply it to the sides of some parallelograms, and look at [their areas with a sign](/read/dev.lin.det.sign.two-squares), before and after.

| sides | area | sides after $T$ | area |
|---|---|---|---|
| $(1, 0)$, $(0, 1)$ | $1$ | $(3, 1)$, $(2, 3)$ | $7$ |
| $(1, 1)$, $(0, 2)$ | $2$ | $(5, 4)$, $(4, 6)$ | $14$ |
| $(2, 1)$, $(1, -1)$ | $-3$ | $(8, 5)$, $(1, -2)$ | $-21$ |

[The parallelograms change their shape][^three], each in its own way. The areas are more orderly.

[^three]: ![three]
  The three parallelograms, above before $T$ and below after $T$, in the same scale. The arrow is the first side.

:::write guess line
What is the rule, and will it hold for every parallelogram? Say in one line why it should, or how it could fail.
:::

## One factor for all

Let $R$ be a commutative ring and $V$ an $R$-module with a basis of $n$ elements, as [in the reading before](/read/dev.lin.det.unique.twenty-seven-terms). (If you like, think of a real vector space.) Let $T : V \to V$ be linear, and let $f$ be [a volume][^volume] on $V$.

[^volume]: A function of $n$ vectors of $V$ with values in $R$ that is linear in each and $0$ if two of them are equal. [All volumes on $V$ are multiples of one](/read/dev.lin.det.unique.twenty-seven-terms), and there is one that is $1$ at a given basis.

:::pause
Apply $T$ first, and then $f$: look at the function $f_T(v_1, \dots, v_n) = f(Tv_1, \dots, Tv_n)$. What kind of function is it?
+++
It is a volume again. It is linear in each vector, because $T$ and $f$ are. And if $v_i = v_j$ with $i \ne j$, then $Tv_i = Tv_j$, so the value is $0$.
:::

This is the whole idea. All volumes are multiples of one. So nothing can happen but a multiplication by a number.

:::atom lin.volume.scaling | What a linear map does to every volume
(a) There is exactly one $\delta \in R$ such that for every volume $f$ on $V$ and all $v_1, \dots, v_n \in V$

$$f(Tv_1, \dots, Tv_n) = \delta\, f(v_1, \dots, v_n) .$$

(b) For every basis of $V$ with $n$ elements, $\delta$ is the determinant of the matrix of $T$ in this basis. It is called the *determinant* of $T$ and written $\det T$.

(c) If $S : V \to V$ is linear too, then $\det(ST) = \det S \cdot \det T$. The identity map has the determinant $1$.
:::

For (a) take the volume $\omega$ that is $1$ at a basis $b_1, \dots, b_n$. Then $\omega_T = \delta\,\omega$ for some $\delta$. Every other volume is a multiple $c\,\omega$, and in $c\,\omega_T = \delta\,c\,\omega$ the same $\delta$ stands. And $\delta$ can be read off: it is $\omega(Tb_1, \dots, Tb_n)$.

:::aloud
$\delta$ | delta
$\omega_T$ | omega sub T
$\det(ST)$ | the determinant of S T
:::

:::pause
Now (b). Why is this number the determinant of the matrix of $T$? And why does one get the same number with *every* basis, although the matrices are different?
+++
The columns of the matrix hold the coordinates of $Tb_1, \dots, Tb_n$, and $\omega$ is the determinant of the coordinates. So $\omega(Tb_1, \dots, Tb_n)$ is the determinant of the matrix.

By (a) there is only one number that does this, and (a) mentions no basis. The number $\delta$ is described by what $T$ does to volumes. So whichever basis one uses to calculate it, one calculates the same number.
:::

*A quantity that is described without a basis does not depend on the basis.* There is nothing to calculate, and one needs no formula for a change of basis.

::live lin-det/own-factor show=all

::drills factor

## The map was a multiplication

Look again at $T(x, y) = (3x + 2y,\; x + 3y)$. Where does it come from? Take the numbers $x + y\sqrt2$ with rational $x$ and $y$. They form a vector space $V$ over the rational numbers with the basis $1, \sqrt2$. Multiply by $3 + \sqrt2$:

$$\begin{aligned} & (3 + \sqrt2)(x + y\sqrt2) \\ & = (3x + 2y) + (x + 3y)\sqrt2 . \end{aligned}$$

This is our map, for rational $x$ and $y$. *To multiply by a number is a linear map*, and it has a determinant.

:::atom lin.volume.eg-norm | Multiplication as a linear map
Let $z = a + b\sqrt2$ with rational $a$ and $b$, and let $m_z(v) = zv$ on $V$. In the basis $1, \sqrt2$

$$\det m_z = \det\begin{pmatrix} a & 2b \\ b & a \end{pmatrix} = a^2 - 2b^2 .$$

In the basis $1, 1 + \sqrt2$ the matrix has other entries, if $b \ne 0$, but

$$\det\begin{pmatrix} a - b & b \\ b & a + b \end{pmatrix} = a^2 - 2b^2 .$$
:::

Now use (c). To multiply by $z$ and then by $w$ is to multiply by $wz$. So the determinants are multiplied too. With $z = a + b\sqrt2$ and $w = c + d\sqrt2$ we have $wz = (ac + 2bd) + (ad + bc)\sqrt2$, and without multiplying out

$$\begin{aligned} & (a^2 - 2b^2)(c^2 - 2d^2) \\ & = (ac + 2bd)^2 - 2(ad + bc)^2 . \end{aligned}$$

If you find such an identity in an old book, it looks like a trick. Here it is a sentence about volumes. In number theory $a^2 - 2b^2$ is called the *norm* of $a + b\sqrt2$, and [it tells much about those numbers for which $a$ and $b$ are integers](/read/dev.nt.whole.norm.what-ordinary-integers-know).

## Two maps in a row

:::pause
Prove (c): $\det(ST) = \det S \cdot \det T$. Use only what $S$ and $T$ do to a volume.
+++
For every volume $f$ and all vectors

$$\begin{aligned} & f(STv_1, \dots, STv_n) \\ & = \det S \cdot f(Tv_1, \dots, Tv_n) \\ & = \det S \cdot \det T \cdot f(v_1, \dots, v_n) . \end{aligned}$$

So the number $\det S \cdot \det T$ does for $ST$ what is asked in (a). And there is only one such number.
:::

For matrices $A$ and $B$ this says $\det(AB) = \det A \cdot \det B$, because the matrix $AB$ belongs to the map "first $B$, then $A$". Try to prove this from the sum over permutations, and compare.

And if $T$ is invertible, then $\det T \cdot \det T^{-1}$ is the determinant of the identity map, which is $1$. So $\det T$ is an invertible element of $R$. Is the converse true, that $T$ is invertible if $\det T$ is? We leave this open here.

::drills product

## One vector at a time

Now we apply $T$ to one of the vectors only, to each in its turn, and add up:

$$\begin{aligned} & f'(v_1, \dots, v_n) \\ & = f(Tv_1, v_2, \dots, v_n) \\ & \quad + f(v_1, Tv_2, \dots, v_n) \\ & \quad + \dots + f(v_1, v_2, \dots, Tv_n) . \end{aligned}$$

Why should one do this? Think of a real vector space, let $t$ be a small number, and move each vector a little, from $v_i$ to $v_i + t\,Tv_i$. Multiply out the new volume. The terms without $t$ give $f(v_1, \dots, v_n)$. The terms with exactly one factor $t$ give $t\,f'(v_1, \dots, v_n)$. The rest contains $t^2$ or higher powers. So [$f'$ says how fast the volume begins to grow][^growth].

[^growth]: ![growth]
  A square with the sides $v$ and $w$, and here $T$ stretches both. For small $t$ the two strips count, and the piece in the corner hardly does.

:::pause
Show that $f'$ is again a volume. What happens if $v_1 = v_2$?
+++
Each summand is linear in each vector. Let $v_1 = v_2 = v$. If $T$ is applied at another place, two equal vectors remain, and the summand is $0$. Two summands are left: $f(Tv, v, \dots) + f(v, Tv, \dots)$. They differ by an exchange, so they cancel. The same holds for two equal vectors at any other two places.
:::

And again all volumes are multiples of one.

:::atom lin.volume.trace | The trace, one vector at a time
(a) There is exactly one $\tau \in R$ such that for every volume $f$ on $V$ and all $v_1, \dots, v_n \in V$

$$\begin{aligned} & \sum_{i=1}^n f(v_1, \dots, Tv_i, \dots, v_n) \\ & = \tau\, f(v_1, \dots, v_n) . \end{aligned}$$

(b) For every basis of $V$ with $n$ elements, $\tau$ is the sum of the diagonal entries of the matrix of $T$. It is called the *trace* of $T$ and written $\operatorname{tr} T$.

(c) The trace is linear in $T$, and $\operatorname{tr}(ST) = \operatorname{tr}(TS)$ for all linear $S, T : V \to V$.
:::

For (b) put in the basis. In $\omega(b_1, \dots, Tb_j, \dots, b_n)$ only the part of $Tb_j$ at $b_j$ counts, since the other parts give a repeated basis vector. It is the $j$th diagonal entry. For (c), the diagonal entries depend linearly on $T$, and the rest is a small calculation: with the entries $s_{ij}$ and $t_{ij}$ both sides are the sum of all $s_{ij}t_{ji}$.

:::aloud
$\tau$ | tau
$\operatorname{tr} T$ | the trace of T
:::

::live lin-det/own-factor show=one

So the determinant and the trace are two answers to one question. *Apply $T$ to all vectors at once, and volumes are multiplied by the determinant. Apply it to one at a time and add up, and they are multiplied by the trace.* The first respects products, and the second respects sums.

:::pause
Are there square matrices $S$ and $T$ with real entries for which $ST - TS$ is the identity matrix?
+++
No. The trace of the left side is $\operatorname{tr}(ST) - \operatorname{tr}(TS) = 0$. The trace of the identity matrix with $n \ge 1$ rows is $n \ne 0$.

In a space of infinite dimension there are such maps. On polynomials let $S$ be the derivative, and let $T$ be the multiplication by $X$. Then $STp - TSp = (Xp)' - Xp' = p$.
:::

::drills trace

## Two different spaces

What if $T$ goes from $V$ to *another* space $W$ of the same dimension? One can still write down a matrix and its determinant.

:::atom lin.volume.false-two-spaces | Has a map between two spaces a determinant?
Let $V$ and $W$ be vector spaces of the same finite dimension over a field, and let $T : V \to W$ be linear. Then the determinant of the matrix of $T$ is the same for all choices of a basis of $V$ and a basis of $W$.
:::

:::pause
This is false. Find an example in dimension $1$. And what can one still say about the determinant?
+++
Let $V = W = \mathbb{Q}$ and $T(x) = x$. With the basis $1$ on both sides the matrix is $(1)$. With the basis $1$ of $V$ and the basis $2$ of $W$ we have $T(1) = \frac12 \cdot 2$, so the matrix is $(\frac12)$.

It is as if one measured a road in kilometres at one end and in miles at the other. Other bases multiply the determinant by a number that is not $0$. So one can still ask *whether* it is $0$. But if it is not $0$, its value in general depends on the bases. It becomes one definite number when a volume other than $0$ is chosen on $V$, and another volume other than $0$ on $W$.
:::

If $V$ and $W$ are the same space, one uses the same unit before and after. Then the choice cancels, and this is why the determinant of a map from $V$ to itself is a number.

::drills spaces

:::write whole-proof proof | The same factor
Let $V$ be a module over a commutative ring $R$ with a basis $b_1, \dots, b_n$, where $n \ge 1$. Take for granted that all volumes on $V$ are multiples of one volume $\omega$, which is $1$ at this basis. Let $S, T : V \to V$ be linear. Prove without looking back:

(a) There is exactly one $\delta \in R$ with $f(Tv_1, \dots, Tv_n) = \delta f(v_1, \dots, v_n)$ for all volumes $f$ and all $v_i$.

(b) If $\delta$ is written $\det T$, then $\det(ST) = \det S \cdot \det T$.
+++ hint
Is $f(Tv_1, \dots, Tv_n)$, as a function of the $v_i$, a volume?
+++
(a) The function $\omega_T(v_1, \dots, v_n) = \omega(Tv_1, \dots, Tv_n)$ is linear in each $v_i$, because $T$ is linear. If $v_i = v_j$ with $i \ne j$, then $Tv_i = Tv_j$, and the value is $0$. So $\omega_T$ is a volume, and $\omega_T = \delta\,\omega$ for some $\delta \in R$. Every volume is $f = c\,\omega$ with $c \in R$, and so $f(Tv_1, \dots, Tv_n) = c\,\delta\,\omega(v_1, \dots, v_n) = \delta f(v_1, \dots, v_n)$. If $\delta'$ has the same property, put $f = \omega$ and the basis for the $v_i$. Then $\delta' = \omega(Tb_1, \dots, Tb_n) = \delta$.

(b) For every volume $f$ we have $f(STv_1, \dots, STv_n) = \det S\, f(Tv_1, \dots, Tv_n) = \det S \det T\, f(v_1, \dots, v_n)$. By (a) there is only one such factor for $ST$. So it is $\det S \det T$.
:::

:::recall guess
This was your guess about the three parallelograms:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear map from a space to itself multiplies all volumes by one number, its determinant. It can do nothing else, because all volumes are multiples of one.
- The description mentions no basis. So the matrices of $T$ in all bases have the same determinant.
- For two maps in a row the determinants are multiplied.
- If $T$ is applied to one vector at a time and the results are added, the factor is the trace.
- Between two different spaces the value of the determinant in general depends on the units. Whether it is $0$ never does.
:::

## Problems

:::write near-root-two proof | Near the root of two
For $z = a + b\sqrt2$ with integers $a$ and $b$ let $N(z) = a^2 - 2b^2$.

(a) Find $N(1 + \sqrt2)$. Show that there are infinitely many pairs of integers $a, b > 0$ with $a^2 - 2b^2 = 1$ or $-1$.

(b) Write down the first five pairs that come from the powers of $1 + \sqrt2$. How does one get the next pair from one pair?

(c) How near is $\frac ab$ to $\sqrt2$ for such a pair?
+++ hint
$N$ is a determinant. For (c): $a^2 - 2b^2 = (a - b\sqrt2)(a + b\sqrt2)$.
+++
(a) $N(1 + \sqrt2) = 1 - 2 = -1$. Since $N(z)$ is the determinant of the multiplication by $z$, we have $N(wz) = N(w)N(z)$. So $N\big((1 + \sqrt2)^k\big) = (-1)^k$ for $k \ge 1$. One more factor $1 + \sqrt2$ sends $(a, b)$ to $(a + 2b,\; a + b)$. So, beginning with $(1, 1)$, both numbers stay positive integers and grow in each step. These are infinitely many pairs.

(b) $(1, 1), (3, 2), (7, 5), (17, 12), (41, 29)$. The next pair after $(a, b)$ is $(a + 2b,\; a + b)$.

(c) From $(a - b\sqrt2)(a + b\sqrt2) = \pm1$ we get $\left|\frac ab - \sqrt2\right| = \frac1{b\,(a + b\sqrt2)} < \frac1{b^2}$, since $a + b\sqrt2 > b$. So for $\frac{41}{29}$ the error is less than $\frac1{841}$. It is really about $0.0004$.
:::

:::write matrices-as-vectors proof | When matrices are the vectors
Let $V$ be the space of all $n$ by $n$ matrices over a field $K$. Its dimension is $n^2$. Let $A \in V$ be fixed. Find the determinant and the trace of these linear maps from $V$ to $V$.

(a) $L(X) = AX$.

(b) $C(X) = PXP^{-1}$, for an invertible matrix $P$. Only the determinant.

(c) $\Theta(X) = X^{\mathsf T}$.
+++ hint
(a) $A$ acts on each column of $X$ for itself. (b) $C$ is made of two maps. (c) Choose a basis that $\Theta$ only permutes.
+++
(a) The first column of $AX$ depends only on the first column of $X$, and so on. Take as a basis of $V$ the matrices with one entry $1$ and all others $0$, ordered column by column. Then the matrix of $L$ consists of $n$ blocks $A$ along the diagonal, and of zeros. [For such blocks the determinants are multiplied](/read/dev.lin.det.unique.twenty-seven-terms). So $\det L = (\det A)^n$ and $\operatorname{tr} L = n \operatorname{tr} A$.

(b) $C$ is $X \mapsto PX$ after $X \mapsto XP^{-1}$. By (a) $X \mapsto PX$ has the determinant $(\det P)^n$. For $X \mapsto XP^{-1}$ order the basis row by row. The blocks are now the transposes of $P^{-1}$, and a transposed matrix has the same determinant. So this map has the determinant $(\det P^{-1})^n$. The product is $1$. *So $X \mapsto PXP^{-1}$ leaves every volume on the space of matrices as it is.*

(c) $\Theta$ leaves the $n$ basis matrices with the $1$ on the diagonal as they are, and it exchanges the others in $\frac{n(n - 1)}2$ pairs. So the trace is $n$. Each exchange gives a factor $-1$, so $\det \Theta = (-1)^{n(n-1)/2}$. For $n = 1, 2, 3, 4, 5$ these are $1, -1, -1, 1, 1$.
:::
