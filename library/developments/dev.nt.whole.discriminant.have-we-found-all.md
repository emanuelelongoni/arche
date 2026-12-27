---
id: dev.nt.whole.discriminant.have-we-found-all
title: How does one know that no whole number is missing?
status: draft
commission: the reading "have-we-found-all" of the inquiry "whole-numbers" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.whole.discriminant.have-we-found-all/checks/
mathematics: dev.nt.whole.discriminant.have-we-found-all/mathematics.yaml
raised: 2026-12-27
assumes:
  - {atom: nt.whole.norm-integral, capability: apply}
  - {atom: nt.whole.conjugates, capability: apply}
---

Let $\theta = 1.3247\dots$ be the real number with $\theta^3 = \theta + 1$. It is [whole][^whole], and so are all numbers

$$a + b\theta + c\theta^2 \qquad \text{with integers } a, b, c .$$

Are these all whole numbers of the field $\mathbb Q(\theta)$? One should be careful. Beside the numbers $a + b\sqrt5$ there was one that did not look whole, namely $\frac{1 + \sqrt5}2$. And with $\sqrt[3]{10}$ even a third was whole: $\frac{1 + \sqrt[3]{10} + \sqrt[3]{100}}3$.

[^whole]: *From the pages before.* A number is *whole*, or an *algebraic integer*, if it is a root of a polynomial with integer coefficients and leading coefficient $1$. The whole numbers of a number field $K$ form a ring $\mathcal O_K$. [Which numbers deserve to be called whole?](/read/dev.nt.whole.powers.which-numbers-are-whole)

So try some fractions: $\frac{1 + \theta}2$, $\frac{1 + \theta + \theta^2}2$, $\frac{\theta + 2\theta^2}3$, ... None of them is whole. But there are infinitely many, and one cannot try them all.

It is not necessary to try a single one. There is an integer that belongs to $1, \theta, \theta^2$. It is $-23$. *No square of a prime number divides it, and so nothing is missing.*

:::write guess line
How can one integer say that infinitely many fractions are not whole? What could it measure?
:::

## The size of a cell

Look at $\mathbb Q(\sqrt5)$ first. Each number $x + y\sqrt5$ has [two images][^images] in the real numbers, itself and $x - y\sqrt5$. Take them as the two coordinates of a point in the plane. Then the numbers $a + b\sqrt5$ with integers $a$ and $b$ form [a grid][^cells].

[^images]: *From the page before.* A number field of degree $n$ has $n$ *embeddings* $\sigma_1, \dots, \sigma_n$ in $\mathbb C$. The *trace* $\operatorname{Tr}(\alpha)$ is the sum of all $\sigma_k(\alpha)$. It is a rational number, and an integer if $\alpha$ is whole. [What do ordinary integers know about a larger number?](/read/dev.nt.whole.norm.what-ordinary-integers-know)

[^cells]: ![cells]
  Across: the number. Upwards: its other image. The dark points are the $a + b\sqrt5$, and the large cell belongs to them. With the light points one has all $a + b\varphi$, where $\varphi = \frac{1 + \sqrt5}2$. Their cell is half as large.

The cell of this grid is spanned by $1$, which is the point $(1, 1)$, and $\sqrt5$, which is $(\sqrt5, -\sqrt5)$. If we add the missing numbers, the points lie closer together, and the cell becomes smaller. Its area is the absolute value of a determinant:

$$\det \begin{pmatrix} 1 & \sqrt5\\ 1 & -\sqrt5 \end{pmatrix} = -2\sqrt5, \qquad \det \begin{pmatrix} 1 & \frac{1 + \sqrt5}2\\ 1 & \frac{1 - \sqrt5}2 \end{pmatrix} = -\sqrt5 .$$

:::pause
The areas are $2\sqrt5$ and $\sqrt5$, and their squares are the integers $20$ and $5$. Suppose for a moment that this is always so: the square of the area of a cell is an integer, if the cell belongs to whole numbers. Suppose also that all whole numbers form a grid, and that a finer grid divides the area by an integer. Can there be more whole numbers than $a + b\varphi$?
+++
No. If the grid of all whole numbers were finer, its cell would have the area $\frac{\sqrt5}f$ with an integer $f \ge 2$. The square of this is $\frac5{f^2}$, and it would have to be an integer. But no square greater than $1$ divides $5$.
:::

This is the whole idea. Now we make it work in every field. Three questions are open. The images may be complex numbers, and then this picture does not work as it stands. Why is the square an integer? And do the whole numbers always form a grid?

## A determinant of traces

Let $b_1, \dots, b_n$ be numbers in a field $K$ of degree $n$, and let $S$ be the matrix with $\sigma_k(b_j)$ in the row $k$ and the column $j$. We have just seen two examples. What we want is $\det(S)^2$. A matrix and its transpose have the same determinant, so this is $\det(S^{\mathsf T}S)$. And in $S^{\mathsf T}S$ the entry in the place $(i, j)$ is

$$\sigma_1(b_i)\sigma_1(b_j) + \dots + \sigma_n(b_i)\sigma_n(b_j) = \operatorname{Tr}(b_ib_j) .$$

So we need no complex numbers at all. We take the traces of all products.

:::atom nt.whole.discriminant | The discriminant of a list of numbers
Let $K$ be a number field of degree $n$, and let $b_1, \dots, b_n$ be in $K$. The *discriminant* of the list is the rational number

$$\operatorname{disc}(b_1, \dots, b_n) = \det\big(\operatorname{Tr}(b_ib_j)\big)_{1 \le i, j \le n} .$$
:::

For $1, \sqrt5$ the products are $1, \sqrt5, \sqrt5, 5$. As $\operatorname{Tr}(x + y\sqrt5) = 2x$, the discriminant is $\det\begin{pmatrix} 2 & 0\\ 0 & 10 \end{pmatrix} = 20$. This is the square of the first area.

:::aloud
$\operatorname{disc}(b_1, \dots, b_n)$ | the discriminant of b one, and so on up to b n
$\det(S)^2$ | the determinant of S, squared
$S^{\mathsf T}$ | S transpose
:::

:::atom nt.whole.trace-form | What the discriminant shows
Let $K$ be a number field of degree $n$ with the embeddings $\sigma_1, \dots, \sigma_n$, and let $b_1, \dots, b_n$ be in $K$.

(a) $\operatorname{disc}(b_1, \dots, b_n) \ne 0$ if and only if $b_1, \dots, b_n$ is a basis of $K$ over $\mathbb Q$.

(b) If $b_j' = \sum_i c_{ij}b_i$ with a rational $n$ by $n$ matrix $C = (c_{ij})$, then $\operatorname{disc}(b_1', \dots, b_n') = \det(C)^2 \operatorname{disc}(b_1, \dots, b_n)$.

(c) $\operatorname{disc}(b_1, \dots, b_n) = \det(\sigma_k(b_j))^2$. If all $b_j$ are algebraic integers, the discriminant is an integer.
:::

We have just seen the formula in (c). If the $b_j$ are whole, so are their products. The trace of a whole number is an integer, and a determinant of integers is an integer.

*Why (b).* Each new number is a combination of the old ones. So the new matrix of images is $S' = SC$, and $\det(S')^2 = \det(S)^2\det(C)^2$.

*Why (a).* If the $b_j$ are dependent, then the columns of $S$ are dependent too, because every $\sigma_k$ respects sums and rational factors, and the determinant is $0$. Now let them be a basis, and suppose that the determinant of the traces is $0$. Then there are rational numbers $x_1, \dots, x_n$, not all $0$, such that $\beta = \sum_j x_jb_j$ satisfies $\operatorname{Tr}(b_i\beta) = 0$ for all $i$. As the $b_i$ are a basis, $\operatorname{Tr}(\gamma\beta) = 0$ for *all* $\gamma$ in $K$. But $\beta \ne 0$. Take $\gamma = \frac1\beta$. Then $\operatorname{Tr}(1) = 0$. This is false, for $\operatorname{Tr}(1) = n$.

::drills traces

## There is a finest grid

Do the whole numbers of a field always form a grid? They might lie closer and closer together, so that no basis is ever enough. That this does not happen is a theorem, and the discriminant proves it.

:::atom nt.whole.integral-basis | The whole numbers of a field have a basis
Let $K$ be a number field of degree $n$. There are $\omega_1, \dots, \omega_n$ in $\mathcal O_K$ such that every element of $\mathcal O_K$ is $x_1\omega_1 + \dots + x_n\omega_n$ for exactly one list of integers $x_1, \dots, x_n$. Such a list is called an *integral basis* of $K$.

All integral bases have the same discriminant. It is an integer different from $0$ and is called the *discriminant* $d_K$ of $K$.
:::

*Why there is one.* There are bases of $K$ that consist of whole numbers: take any basis, and [multiply each member by a positive integer that makes it whole][^clear]. The discriminant of such a basis is an integer and not $0$. *So among all these bases there is one whose discriminant has the least absolute value.* Call it $\omega_1, \dots, \omega_n$. We claim that it misses nothing.

[^clear]: Every number in $K$ is a root of a polynomial with integer coefficients. If the leading coefficient is $c > 0$, then $c$ times the number is whole. [The first page on whole numbers](/read/dev.nt.whole.powers.which-numbers-are-whole).

Every number in $K$ is $x_1\omega_1 + \dots + x_n\omega_n$ for exactly one list of rational numbers $x_i$. Suppose that for some whole number $\alpha$ one of these coordinates is not an integer. We may change the order so that it is $x_1$. Write $x_1 = q + r$ with an integer $q$ and $0 < r < 1$. Then

$$\omega_1' = \alpha - q\omega_1 = r\omega_1 + x_2\omega_2 + \dots + x_n\omega_n$$

is whole as well. Put it in the place of $\omega_1$. This [makes the cell smaller][^smaller] by the factor $r$. By (b) the discriminant is multiplied by $r^2 < 1$, and it is not $0$. So its absolute value is smaller than ours, and this was the least. So there is no such $\alpha$.

[^smaller]: ![smaller]
  The white cell belongs to $\omega_1$ and $\omega_2$. The green one belongs to $\omega_1'$ and $\omega_2$. It has the same side $\omega_2$, and its height is smaller by the factor $r$.

*Why all have the same discriminant.* Take two integral bases. Each member of one is an integer combination of the other. So there are two integer matrices whose product is the identity. Their determinants are integers with the product $1$, so they are both $1$ or both $-1$. By (b) the discriminant is multiplied by $(\pm1)^2 = 1$.

:::pause
Where was it used that the discriminants are integers? What would happen with positive rational numbers?
+++
Among positive integers there is always a least one. Among positive rational numbers there need not be: $1, \frac12, \frac14, \dots$ go down without end. Then the cell could become smaller for ever. That whole numbers have integers as traces stops this.
:::

## What can be missing

Now let $b_1, \dots, b_n$ be any basis of $K$ that consists of whole numbers. Let $M$ be the set of their integer combinations, the numbers that we can see. How much is missing? The *index* $f$ of $M$ says [how many shifted copies][^index] of $M$ are needed to fill $\mathcal O_K$.

[^index]: These copies are the *cosets* of $M$, the sets $\alpha + M$. If $f$ is finite, then $f\alpha$ lies in $M$ for each $\alpha$ in $\mathcal O_K$: the order of the coset $\alpha + M$ divides $f$, [by Lagrange's theorem](/read/dev.grp.cosets.lagrange.equal-cosets). For $\sqrt5$ the index is $2$: the dark points of the first picture and the light ones.

:::atom nt.whole.index | The discriminant limits what can be missing
Let $K$ be a number field, let $b_1, \dots, b_n$ in $\mathcal O_K$ be a basis of $K$ over $\mathbb Q$, and let $M$ be the group of their integer combinations. Then $M$ has a finite index $f$ in $\mathcal O_K$, and

$$\operatorname{disc}(b_1, \dots, b_n) = f^2\,d_K .$$

In particular, if $\operatorname{disc}(b_1, \dots, b_n)$ is not divisible by the square of a prime number, then $M = \mathcal O_K$.
:::

*Why.* Write the $b_j$ as integer combinations of an integral basis, with the matrix $C$. By (b) the discriminant is $\det(C)^2d_K$. And [the index is $|\det C|$][^determinant]: this is the number of small cells that fit into a large one. If $f > 1$, then a prime $p$ divides $f$, and $p^2$ divides the discriminant.

[^determinant]: *A fact that we use.* If $C$ is an $n$ by $n$ integer matrix with $\det C \ne 0$, then its columns generate a subgroup of $\mathbb Z^n$ with the index $|\det C|$. [The index is the determinant](/atom/grp.abelian.index-is-determinant).

:::recall guess
Did you guess that the integer measures the size of a cell?
:::

::drills finer

::live nt-whole/two-numbers

## Where $-23$ comes from

For $1, \theta, \theta^2$ one can write down the nine traces. But there is a shorter way, and it needs only the polynomial. The matrix $S$ has the rows $1, \theta_k, \theta_k^2, \dots$, where $\theta_1, \dots, \theta_n$ are the images of $\theta$. Its determinant is [the product of all differences][^vandermonde], up to the sign. Its square is this:

[^vandermonde]: This is Vandermonde's determinant. For $n = 2$ it is $\theta_2 - \theta_1$. In general it is $0$ as soon as two of the numbers are equal, and so every difference is a factor. [The whole argument](/atom/lin.exterior.vandermonde).

:::atom nt.whole.trace-form | The powers of one number
Let $K = \mathbb Q(\theta)$ have the degree $n$, and let $m$ be the minimal polynomial of $\theta$ over $\mathbb Q$, with the roots $\theta_1, \dots, \theta_n$. Then

$$\operatorname{disc}(1, \theta, \dots, \theta^{n-1}) = \prod_{i < j}(\theta_i - \theta_j)^2 .$$

This number is also called the *discriminant* of the polynomial $m$.
:::

The same product is used for every polynomial with leading coefficient $1$. Its complex roots are then taken as often as they occur. So the discriminant of a polynomial is $0$ exactly if it has a double root.

One can calculate it without the roots. Put $\theta_1$ into the derivative of $m = (X - \theta_1)\cdots(X - \theta_n)$. Of the $n$ terms of the product rule only one is not $0$, and $m'(\theta_1) = (\theta_1 - \theta_2)\cdots(\theta_1 - \theta_n)$. So the product of all $m'(\theta_k)$ contains each difference twice, once with each sign. But $m'(\theta_k)$ is the image of $m'(\theta)$ under $\sigma_k$. So this product is [the norm][^norm] of $m'(\theta)$. There are $\frac{n(n-1)}2$ pairs, and so

$$\operatorname{disc}(1, \theta, \dots, \theta^{n-1}) = (-1)^{\frac{n(n-1)}2}\,N(m'(\theta)) .$$

[^norm]: The *norm* $N(\alpha)$ is the product of all $\sigma_k(\alpha)$. It is also the determinant of the matrix of $x \mapsto \alpha x$, in any basis of $K$ over $\mathbb Q$. [The page before](/read/dev.nt.whole.norm.what-ordinary-integers-know).

:::pause
Do this for $m = X^3 - X - 1$, with the basis $1, \theta, \theta^2$.
+++
First, $m$ has no rational root: only $1$ and $-1$ are possible, and both give $-1$. So it is irreducible, and $1, \theta, \theta^2$ is a basis. We have $m'(\theta) = 3\theta^2 - 1$, and with $\theta^3 = \theta + 1$

$$\begin{aligned} (3\theta^2 - 1) \cdot 1 &= -1 + 3\theta^2,\\ (3\theta^2 - 1) \cdot \theta &= 3 + 2\theta,\\ (3\theta^2 - 1) \cdot \theta^2 &= 3\theta + 2\theta^2 . \end{aligned}$$

These coordinates are the columns of the matrix of multiplication by $m'(\theta)$. So the norm is

$$\det \begin{pmatrix} -1 & 3 & 0\\ 0 & 2 & 3\\ 3 & 0 & 2 \end{pmatrix} = -4 + 27 = 23 .$$

For $n = 3$ the sign is $(-1)^3$, and the discriminant is $-23$.
:::

As $23$ is a prime number, no square of a prime divides the discriminant. So $1, \theta, \theta^2$ is an integral basis. We know all whole numbers of this field, and we have not looked at a single fraction.

For every polynomial $X^3 + pX + q$ a similar calculation gives [the formula][^formula]

$$\operatorname{disc}(X^3 + pX + q) = -4p^3 - 27q^2 .$$

[^formula]: For $X^2 + pX + q$ it is $p^2 - 4q$, the number under the root in the formula for the two solutions. [The discriminant](/atom/ring.roots.discriminant).

:::note
*The square of an area cannot be negative.* Here $-23$ is not the square of a real area. Of the three roots of $X^3 - X - 1$ only one is real. The two others are $z$ and $\bar z$, and $(z - \bar z)^2$ is negative. The two other squares are conjugate to each other, so their product is positive. So the sign tells us something as well: for a polynomial of degree $3$ with real coefficients, leading coefficient $1$ and no double root the discriminant is positive exactly if all three roots are real.
:::

::drills polynomial

::live nt-whole/third-degree show=roots

## When a square divides

What if the discriminant is divisible by the square of a prime number?

:::pause no
The discriminant of $1, \sqrt3$ is $12 = 2^2 \cdot 3$. Must a whole number of $\mathbb Q(\sqrt3)$ be missing?
+++
No. We know that [the whole numbers of this field][^quadratic] are the $a + b\sqrt3$ with integers $a$ and $b$.
:::

[^quadratic]: For an integer $d \ne 0, 1$ that no square greater than $1$ divides, the whole numbers of $\mathbb Q(\sqrt d)$ are the $a + b\sqrt d$ if $d \equiv 2$ or $3$ modulo $4$, and the $a + b\,\frac{1 + \sqrt d}2$ if $d \equiv 1$. So $d_K$ is $4d$ in the first case and $d$ in the second.

So a square is only a suspicion. But now the search is finite. Suppose that the prime number $p$ divides the index $f$. Then [some whole number][^cauchy] outside $M$ comes into $M$ when it is multiplied by $p$. So it is

$$\frac{a_1b_1 + \dots + a_nb_n}p$$

with integers $a_i$ that are not all divisible by $p$. One may subtract elements of $M$. This changes each $a_i$ by any multiple of $p$. So it is enough to try $a_i = 0, 1, \dots, p - 1$, not all $0$.

[^cauchy]: The cosets of $M$ form a group with $f$ elements. If a prime $p$ divides the number of elements of a finite commutative group, then some element has the order $p$. [Cauchy's theorem](/atom/grp.abelian.cauchy-abelian).

For $\sqrt3$ only the prime $2$ can divide $f$, because $12 = 2^2 \cdot 3$. There are three candidates, $\frac12$, $\frac{\sqrt3}2$ and $\frac{1 + \sqrt3}2$. Their norms are $\frac14$, $-\frac34$ and $-\frac12$. None of them is an integer, so none of the three is whole. So nothing is missing, and here we did not use what we knew.

For $\theta = \sqrt[3]{10}$ the discriminant is $-27 \cdot 10^2 = -2^2 \cdot 3^3 \cdot 5^2$. So $f$ divides $2 \cdot 3 \cdot 5 = 30$. We know a whole number with the denominator $3$, so $3$ divides $f$. Do $2$ and $5$ divide it too? This is the second problem below.

::drills search

::live nt-whole/third-degree show=search

:::write whole-proof proof | From memory: there is a finest grid
Let $K$ be a number field of degree $n$. Prove that there are whole numbers $\omega_1, \dots, \omega_n$ in $K$ such that every whole number of $K$ is a combination of them with integer coefficients.

You may use: every element of $K$ becomes whole when it is multiplied by some positive integer; the discriminant of a basis of whole numbers is an integer other than $0$; and if one writes a new basis in terms of an old one with the matrix $C$, the discriminant is multiplied by $\det(C)^2$.
+++ hint
Which basis would you take, if you want one that cannot be made better?
+++
Take any basis of $K$ over $\mathbb Q$ and multiply each member by a positive integer that makes it whole. So there are bases of whole numbers. The absolute values of their discriminants are positive integers. Let $\omega_1, \dots, \omega_n$ be such a basis for which this value is least.

Suppose that some whole number $\alpha = x_1\omega_1 + \dots + x_n\omega_n$ with rational $x_i$ has a coordinate that is not an integer. We may change the order so that it is $x_1$. Let $q$ be the largest integer below $x_1$, and $r = x_1 - q$. Then $0 < r < 1$. The number $\omega_1' = \alpha - q\omega_1$ is whole.

Writing $\omega_1', \omega_2, \dots, \omega_n$ in terms of $\omega_1, \dots, \omega_n$ gives a matrix whose first column is $r, x_2, \dots, x_n$ and whose other columns are those of the identity. Its determinant is $r \ne 0$. So $\omega_1', \omega_2, \dots, \omega_n$ is again a basis of whole numbers, and its discriminant is $r^2$ times the old one. Its absolute value is smaller, and this contradicts the choice of the basis.

So all coordinates of all whole numbers are integers.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a list is complete, find a number that would have to change if something were added, and that cannot change.
- A quantity that is a positive integer cannot become smaller for ever. Take the case where it is least.
- To calculate with numbers that are hard to reach, such as complex images, look for a combination that is rational. Here it was the trace of a product.
- If a test fails to prove something, it may still leave only finitely many cases.
- The absolute value of a real determinant is a volume, and an index is a quotient of two volumes.
:::

## Problems

::problem x.nt.whole.cube-root-two

::problem x.nt.whole.cube-root-ten

:::write modulo-four proof | Never two or three more than a multiple of four
Let $K$ be a number field of degree $n$, and let $b_1, \dots, b_n$ be whole numbers in $K$. We have seen the discriminants $20$, $5$, $12$ and $-23$. Show that a discriminant of whole numbers is always $0$ or $1$ modulo $4$.

(a) The determinant $\det(\sigma_k(b_j))$ is a sum of products, one for each permutation, with the sign of the permutation. Let $P$ be the sum of the products that belong to even permutations, and $Q$ the sum of those that belong to odd ones. Express the discriminant by $P + Q$ and $PQ$.

(b) What happens to $P$ and $Q$ if the embeddings are put in another order?

(c) Finish the proof. You may use this fact: a number that is made from the images $\sigma_k(b_j)$ by adding and multiplying, and that is the same for every order of the embeddings, is rational.
+++ hint
$(P - Q)^2 = (P + Q)^2 - 4PQ$.
+++ hint
Which rational numbers are whole? And which remainders modulo $4$ do squares leave?
+++
(a) The determinant is $P - Q$. So the discriminant is $(P - Q)^2 = (P + Q)^2 - 4PQ$.

(b) Another order of the embeddings is another order of the rows. An even change of the order leaves $P$ and $Q$ as they are, and an odd one exchanges them. In both cases $P + Q$ and $PQ$ stay the same.

(c) By the fact, $P + Q$ and $PQ$ are rational. Each image of a whole number is whole, because it is a root of the same polynomial. So $P$ and $Q$ are whole, and with them $P + Q$ and $PQ$. Whole numbers that are rational are integers. Hence the discriminant is the square of an integer minus a multiple of $4$. A square leaves the remainder $0$ or $1$ modulo $4$: the square of $2m$ is $4m^2$, and the square of $2m + 1$ is $4(m^2 + m) + 1$.
:::
