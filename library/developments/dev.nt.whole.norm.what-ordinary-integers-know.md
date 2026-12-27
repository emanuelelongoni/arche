---
id: dev.nt.whole.norm.what-ordinary-integers-know
title: What do ordinary integers know about a larger number?
status: draft
commission: the reading "what-norm-and-trace-tell" of the inquiry "whole-numbers" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.whole.norm.what-ordinary-integers-know/checks/
mathematics: dev.nt.whole.norm.what-ordinary-integers-know/mathematics.yaml
raised: 2026-12-27
assumes:
  - {atom: nt.whole.number-field, capability: apply}
  - {atom: nt.whole.minimal, capability: apply}
---

At school one learns to remove a root from under a fraction bar:

$$\frac1{1 + \sqrt2} = \frac{1 - \sqrt2}{(1 + \sqrt2)(1 - \sqrt2)} = \frac{1 - \sqrt2}{-1} = \sqrt2 - 1 .$$

Now try it with a cube root. Let $\theta = \sqrt[3]2$, and take these two numbers:

$$\frac1{1 + \theta + \theta^2}, \qquad \frac1{1 + \theta} .$$

With some luck one finds that the first is $\theta - 1$. No denominator is left at all. In the second a denominator $3$ remains, whatever one does. How could one know this before one begins?

There is a rule. For $a + b\theta + c\theta^2$ with integers $a, b, c$ calculate the integer

$$a^3 + 2b^3 + 4c^3 - 6abc .$$

For the first number it is $1 + 2 + 4 - 6 = 1$, and for the second $1 + 2 = 3$. This page is about where such an integer comes from, and what it knows.

:::write guess line
For $1 + \sqrt2$ one multiplies by $1 - \sqrt2$. What should one multiply $1 + \theta$ by, and how would you find it?
:::

## To multiply is to move a grid

Look at the numbers $x + y\sqrt2$ with integers $x$ and $y$ as the points $(x, y)$ of a grid. Multiply all of them by $1 + \sqrt2$. This is a linear map. It sends $1$ to $1 + \sqrt2$ and $\sqrt2$ to $2 + \sqrt2$. So the [unit square goes to a parallelogram][^area], and the matrix is

$$\begin{pmatrix} 1 & 2\\ 1 & 1 \end{pmatrix}, \qquad \text{with the determinant } -1 .$$

[^area]: ![area]
  The unit square in grey and, in green, its image. At the left everything is multiplied by $1 + \sqrt2$: the area is still $1$. At the right by $2 + \sqrt2$: the area is $2$. The dark points are images of points of the grid, and the hollow points are not reached.

:::pause
Every point of the grid goes to a point of the grid. Is every point of the grid reached? Look at the determinant. And what does this say about $\frac1{1 + \sqrt2}$?
+++
The inverse of an integer matrix with the determinant $1$ or $-1$ has integer entries again. So the map can be undone inside the grid, and every point is reached. In particular the number $1$ is reached: there are integers $x$ and $y$ with $(1 + \sqrt2)(x + y\sqrt2) = 1$. So $\frac1{1 + \sqrt2}$ is a number of the grid.

For $2 + \sqrt2$ the area is $2$. Then there is not enough room for the image to fill the grid, and only every second point is reached. Indeed $(2 + \sqrt2)(x + y\sqrt2) = (2x + 2y) + (x + 2y)\sqrt2$, and here the first coordinate is always even.
:::

So the area of one parallelogram answers a question on division. The same can be done in every field of finite degree.

:::atom nt.whole.norm | The norm and the trace
Let $L/K$ be an extension of fields of finite degree $n$. For $\alpha$ in $L$ let $M_\alpha$ be the matrix of the map $x \mapsto \alpha x$ in some basis of $L$ over $K$. The *norm* and the *trace* of $\alpha$ are

$$N(\alpha) = \det M_\alpha, \qquad \operatorname{Tr}(\alpha) = \operatorname{tr} M_\alpha .$$

They lie in $K$. The characteristic polynomial $\chi_\alpha = \det(XI - M_\alpha)$ has the form $X^n - \operatorname{Tr}(\alpha)\,X^{n-1} + \dots + (-1)^nN(\alpha)$.
:::

Another basis gives [the same determinant and the same trace][^basis]. So norm and trace belong to the number and the two fields, and not to our coordinates.

:::aloud
$N(\alpha)$ | the norm of alpha
$\operatorname{Tr}(\alpha)$ | the trace of alpha
$M_\alpha$ | M alpha
$\chi_\alpha$ | chi alpha, or: the characteristic polynomial of alpha
:::

[^basis]: In another basis the matrix is $S^{-1}M_\alpha S$ with an invertible matrix $S$. The *trace* is the sum of the entries on the diagonal. Determinant, trace and characteristic polynomial do not change when $M$ is replaced by $S^{-1}MS$.

To multiply by $\beta$ and then by $\alpha$ is to multiply by $\alpha\beta$. So [$M_{\alpha\beta} = M_\alpha M_\beta$][^matrix], and in the same way $M_{\alpha + \beta} = M_\alpha + M_\beta$. It follows at once that

$$N(\alpha\beta) = N(\alpha)\,N(\beta), \qquad \operatorname{Tr}(\alpha + \beta) = \operatorname{Tr}(\alpha) + \operatorname{Tr}(\beta) .$$

[^matrix]: We have met [a number as a matrix](/read/dev.fld.extensions.algebraic-elements.sum-of-two-roots) before. A rational number $c$ becomes $cI$. So in a field of degree $n$ it has the norm $c^n$ and the trace $nc$.

For a square root that is not rational, in the basis $1, \sqrt d$, one finds $N(x + y\sqrt d) = x^2 - dy^2$ and $\operatorname{Tr}(x + y\sqrt d) = 2x$ for rational $d, x, y$. For the cube root of $2$ write $\alpha = a + b\theta + c\theta^2$. Then

$$\begin{aligned} \alpha \cdot 1 &= a + b\theta + c\theta^2,\\ \alpha \cdot \theta &= 2c + a\theta + b\theta^2,\\ \alpha \cdot \theta^2 &= 2b + 2c\,\theta + a\theta^2 . \end{aligned}$$

These are the three columns of the matrix, and its determinant is the rule from the beginning:

$$\det \begin{pmatrix} a & 2c & 2b\\ b & a & 2c\\ c & b & a \end{pmatrix} = a^3 + 2b^3 + 4c^3 - 6abc .$$

The trace is $3a$.

:::pause
Multiply $1 + \sqrt2$ by itself, again and again, and write $(1 + \sqrt2)^k = x_k + y_k\sqrt2$. What is $x_k^2 - 2y_k^2$? What does this say about the fraction $\frac{x_k}{y_k}$?
+++
The norm of $1 + \sqrt2$ is $-1$. So $x_k^2 - 2y_k^2 = (-1)^k$. The powers are

$$1 + \sqrt2, \quad 3 + 2\sqrt2, \quad 7 + 5\sqrt2, \quad 17 + 12\sqrt2, \quad \dots$$

and for example $17^2 - 2 \cdot 12^2 = 1$. Divide by $y_k^2$: the square of $\frac{x_k}{y_k}$ differs from $2$ only by $\frac1{y_k^2}$. The fractions $\frac11, \frac32, \frac75, \frac{17}{12}, \dots$ are the convergents of $\sqrt2$, the fractions from its continued fraction, [which we found by cutting squares from a rectangle](/read/dev.nt.approx.convergents.name-for-every-number).
:::

::drills matrix

## The number divides its norm

From here on the larger field is a number field $K$ of degree $n$, the smaller one is $\mathbb Q$, and norm and trace are taken over $\mathbb Q$. Now let $\alpha$ be [whole][^whole]. Is its norm an integer? In a basis such as $1, \theta, \theta^2$ this is clear if $\alpha$ is an integer combination of the basis. But there may be whole numbers with other coordinates, as $\frac12 + \frac12\sqrt5$ shows. So we argue with the characteristic polynomial. It is [a power of the minimal polynomial][^power]. For a whole number the minimal polynomial has integer coefficients, and so have its powers. Conversely, $\alpha$ is a root of $\chi_\alpha$. If this has integer coefficients, then $\alpha$ is whole, because the leading coefficient is $1$.

[^whole]: *From the page before.* A number is *whole*, or an *algebraic integer*, if it is a root of a polynomial with integer coefficients and leading coefficient $1$. Then its minimal polynomial over $\mathbb Q$ has integer coefficients. The whole numbers in $K$ form a ring, and those among them that are rational are the integers. [Which numbers deserve to be called whole?](/read/dev.nt.whole.powers.which-numbers-are-whole)

[^power]: Let $m$ be the minimal polynomial of $\alpha$ and $d$ its degree. Then $\chi_\alpha = m^{n/d}$. For $K$ consists of $\frac nd$ copies of $\mathbb Q(\alpha)$, and multiplication by $\alpha$ does the same in each. [Reading the exponent](/read/dev.fld.extensions.algebraic-elements.sum-of-two-roots).

:::atom nt.whole.norm-integral | What the norm tells about whole numbers
Let $K$ be a number field and let $\alpha$ be in $K$.

(a) $\alpha$ is an algebraic integer if and only if all coefficients of $\chi_\alpha$ are integers. In particular the norm and the trace of an algebraic integer are integers.

(b) If $\alpha$ is an algebraic integer, then $N(\alpha) = \alpha\beta$ for some algebraic integer $\beta$ in $K$.

(c) Let $\alpha$ be an algebraic integer. Then $\alpha\beta = 1$ for some algebraic integer $\beta$ in $K$ if and only if $N(\alpha)$ is $1$ or $-1$.
:::

A whole number whose inverse is whole too is called a *unit*.

*Why (b).* As $\chi_\alpha$ is a power of the minimal polynomial, $\chi_\alpha(\alpha) = 0$. Written out this says

$$\alpha^n + c_{n-1}\alpha^{n-1} + \dots + c_1\alpha = -c_0 = \pm N(\alpha) .$$

Every term on the left has a factor $\alpha$. Take it out. What remains in the bracket is made from whole numbers by adding and multiplying, so it is whole, and it lies in $K$. Take this bracket or its negative as $\beta$.

*Why (c).* If $\alpha\beta = 1$ with whole $\alpha$ and $\beta$, then $N(\alpha)N(\beta) = N(1) = 1$. Both factors are integers, so $N(\alpha)$ is $1$ or $-1$. Conversely, let $N(\alpha) = \pm1$. By (b) $\alpha\beta = \pm1$ with a whole $\beta$, and $\beta$ or $-\beta$ is the inverse.

:::pause
The characteristic polynomial of $\gamma = 1 + \theta + \theta^2$ is $X^3 - 3X^2 - 3X - 1$. Find $\frac1\gamma$ from it, without luck. You may use $\gamma^2 = 5 + 4\theta + 3\theta^2$.
+++
From $\gamma^3 - 3\gamma^2 - 3\gamma = 1$ we get $\gamma\,(\gamma^2 - 3\gamma - 3) = 1$. So

$$\begin{aligned} \frac1\gamma &= \gamma^2 - 3\gamma - 3\\ &= (5 + 4\theta + 3\theta^2) - (3 + 3\theta + 3\theta^2) - 3\\ &= \theta - 1 . \end{aligned}$$

For $1 + \theta$ the polynomial is $X^3 - 3X^2 + 3X - 3$. It gives $\alpha\,(\alpha^2 - 3\alpha + 3) = 3$ for $\alpha = 1 + \theta$, and the bracket is $1 - \theta + \theta^2$.
:::

This settles the question from the beginning. Let $\alpha = a + b\theta + c\theta^2$ with integers $a, b, c$. Then the bracket in (b) is an integer combination of $1, \theta, \theta^2$ too. So if the norm is $1$ or $-1$, no denominator is left in $\frac1\alpha$. The norm of $1 + \theta$ is $3$. So $\frac1{1 + \theta}$ is not even whole, and no trick will remove the $3$. In general the norm is enough as a denominator, but a smaller one may do: the norm of $2$ is $8$.

The norm helps with other divisions too. If $\alpha$ divides $\beta$, that is, if $\beta = \alpha\gamma$ with whole numbers, then $N(\beta) = N(\alpha)N(\gamma)$. So *the norm of a divisor divides the norm*. For example $1 + \theta$ does not divide $5$, because $3$ does not divide $5^3 = 125$.

::drills units

::live nt-whole/moved-grid

## Where the others are

At school one multiplies by $1 - \sqrt2$. What is this number? It is what becomes of $1 + \sqrt2$ if we exchange $\sqrt2$ with $-\sqrt2$. No equation with rational coefficients can tell the two apart. The cube root $\theta$ has two such partners. They are [the other complex roots][^three] of $X^3 - 2$, namely $\omega\theta$ and $\omega^2\theta$ with

$$\omega = \frac{-1 + i\sqrt3}2, \qquad \omega^3 = 1, \qquad 1 + \omega + \omega^2 = 0 .$$

[^three]: ![three]
  The three complex numbers with the cube $2$. The field $\mathbb Q(\theta)$ has three images in $\mathbb C$, one for each of them. Only one image consists of real numbers.

If we replace $\theta$ by one of them everywhere, all calculations stay correct, because they use only $\theta^3 = 2$. So there are three [ways to place][^place] the field $\mathbb Q(\theta)$ in the complex numbers, and each element has an image for each of them. For a rational number the three images are equal. The images of $1 + \theta$ are $1 + \theta$, $1 + \omega\theta$ and $1 + \omega^2\theta$.

[^place]: *A word that we know.* An *embedding* of a field $K$ in $\mathbb C$ is a map that respects sums and products and sends $1$ to $1$. It fixes the rational numbers, and different elements have different images. [In how many ways does a field embed?](/read/dev.fld.embeddings.count.consistent-choices)

:::atom nt.whole.embeddings | As many embeddings as the degree says
A number field $K$ of degree $n$ has exactly $n$ embeddings in $\mathbb C$.

If $F \subseteq K$ is a smaller number field, then each embedding of $F$ is continued by exactly $[K : F]$ embeddings of $K$.
:::

*Why.* Begin with an embedding of $F$. To continue it to $F(b)$ one has to choose the image of $b$. Take the minimal polynomial of $b$ over $F$, and apply the embedding to its coefficients. The image of $b$ must be a root of this polynomial, and [every root is possible](/read/dev.fld.embeddings.count.consistent-choices). In $\mathbb C$ every polynomial is a product of factors of degree $1$, and [an irreducible polynomial over a number field has no double roots][^double]. So there are as many different roots as the degree says. If $F(b)$ is not yet $K$, go on in the same way. In a tower both the numbers of choices and the degrees multiply. The first claim is the case $F = \mathbb Q$, which has only one embedding.

[^double]: A double root would also be a root of the derivative $m'$. But $m$ is irreducible, and $m'$ is not $0$ and has a smaller degree. So they have no common factor, and $um + vm' = 1$ for some polynomials $u$ and $v$. Then they have no common root either. This remains true after the embedding has been applied to all coefficients.

:::atom nt.whole.conjugates | Norm and trace from the images
Let $\sigma_1, \dots, \sigma_n$ be the embeddings of a number field $K$ of degree $n$. For every $\alpha$ in $K$

$$\chi_\alpha = (X - \sigma_1(\alpha)) \cdots (X - \sigma_n(\alpha)) .$$

In particular

$$\begin{aligned} N(\alpha) &= \sigma_1(\alpha) \cdots \sigma_n(\alpha),\\ \operatorname{Tr}(\alpha) &= \sigma_1(\alpha) + \dots + \sigma_n(\alpha) . \end{aligned}$$
:::

*Why.* Let $m$ be the minimal polynomial of $\alpha$, and $d$ its degree. The field $\mathbb Q(\alpha)$ has $d$ embeddings, one for each root of $m$. Each of them is continued by $\frac nd$ embeddings of $K$. So on the right side every root of $m$ occurs $\frac nd$ times, and the product is $m^{n/d}$. This is $\chi_\alpha$.

:::pause
Calculate the norm of $1 + \theta$ in this way. By what does one multiply $1 + \theta$ to clear the denominator?
+++
The three roots give $X^3 - 2 = (X - \theta)(X - \omega\theta)(X - \omega^2\theta)$. Put $X = -1$ and change all signs:

$$(1 + \theta)(1 + \omega\theta)(1 + \omega^2\theta) = 1 + 2 = 3 .$$

So one multiplies with *all the others*. Their product is $(1 + \omega\theta)(1 + \omega^2\theta) = 1 - \theta + \theta^2$. Each factor is a complex number that does not lie in $\mathbb Q(\theta)$. But the product does, because it is $\frac3{1 + \theta}$. For $1 + \sqrt2$ there is only one other, and this is the trick from school.
:::

:::recall guess
Is this what you proposed for $1 + \theta$?
:::

::drills images

::live nt-whole/cube-root

## One integer with three faces

The norm has come to us in three ways. They are equal, but each one shows something that is hard to see in the others.

| the norm is | what one sees at once |
|---|---|
| the determinant of $M_\alpha$ | it is rational, and $N(\alpha\beta) = N(\alpha)N(\beta)$ |
| up to a sign, the last coefficient of $\chi_\alpha$ | for a whole number it is an integer, and a multiple of $\alpha$ |
| the product of the images of $\alpha$ under all $n$ embeddings | it is found without a basis, and its size comes from the sizes of the images |

The trace has three faces too: the sum on the diagonal of $M_\alpha$, the coefficient of $X^{n-1}$ in $\chi_\alpha$ up to the sign, and the sum of the images.

One should not forget the field. The number $\sqrt2$ has the norm $-2$ in $\mathbb Q(\sqrt2)$. In a field of degree $4$ that contains it, each of its two images occurs twice, and the norm is $4$.

## What it does not know

:::pause no
Let the norm of $\alpha$ be an integer. Must $\alpha$ be whole?
+++
No. Take $\alpha = \frac{3 + 4i}5$ in $\mathbb Q(i)$. Its norm is $\frac{9 + 16}{25} = 1$. But its trace is $\frac65$, so $\alpha$ is not whole.
:::

So an integer as norm does not make a number whole. Norms can cancel where the numbers do not. We have [$\frac{3 + 4i}5 = \frac{2 + i}{2 - i}$][^circle]. Both $2 + i$ and $2 - i$ have the norm $5$, but neither divides the other: both quotients, $\frac{3 + 4i}5$ and $\frac{3 - 4i}5$, have the trace $\frac65$ and are not whole. So equal norms do not mean that two numbers differ only by a unit.

[^circle]: In $\mathbb Q(i)$ the norm of $x + yi$ is $x^2 + y^2$. So the numbers with the norm $1$ are the points with rational coordinates on the circle with radius $1$. From $3^2 + 4^2 = 5^2$ we get $\frac{3 + 4i}5$.

In a quadratic field norm and trace *together* are enough, because $\chi_\alpha = X^2 - \operatorname{Tr}(\alpha)X + N(\alpha)$ has no other coefficients. In degree $3$ there is one more. The polynomial

$$X^3 + \tfrac12X + 1$$

has [no rational root][^noroot], so it is irreducible. In the field of degree $3$ that a root generates, this root has the trace $0$ and the norm $-1$. But it is not whole. One needs *all* the coefficients.

[^noroot]: A rational root $\frac ab$ in lowest terms would satisfy $2a^3 + ab^2 + 2b^3 = 0$. So $a$ divides $2b^3$ and $b$ divides $2a^3$, and $\frac ab$ is one of $\pm1, \pm2, \pm\frac12$. None of them is a root.

::drills blind

:::write whole-proof proof | From memory: the norm finds the units
Let $K$ be a number field, and let $\alpha$ in $K$ be an algebraic integer with the characteristic polynomial $\chi_\alpha = X^n + c_{n-1}X^{n-1} + \dots + c_0$, where $c_0 = (-1)^nN(\alpha)$. Prove that $\frac1\alpha$ is an algebraic integer if and only if $N(\alpha) = \pm1$. (For $\alpha = 0$ there is no $\frac1\alpha$, and the norm is $0$.)

You may use: the norm respects products and $N(1) = 1$, the $c_i$ are integers for every algebraic integer in $K$, $\chi_\alpha(\alpha) = 0$, and sums and products of algebraic integers are algebraic integers.
+++ hint
In one direction use the norm. In the other direction use the equation, and take out a factor $\alpha$.
+++
Let $\alpha \ne 0$, and let $\beta = \frac1\alpha$ be an algebraic integer. Then $N(\alpha)N(\beta) = N(1) = 1$. Both norms are integers. So $N(\alpha)$ divides $1$, and $N(\alpha) = \pm1$.

Conversely let $N(\alpha) = \pm1$. Then $\alpha \ne 0$, since $N(0) = 0$. From $\chi_\alpha(\alpha) = 0$ we get

$$\alpha\,(\alpha^{n-1} + c_{n-1}\alpha^{n-2} + \dots + c_1) = -c_0 = \pm1 .$$

The bracket is made from the algebraic integer $\alpha$ and the integers $c_i$ by adding and multiplying. So it is an algebraic integer. It is $\frac1\alpha$ or $-\frac1\alpha$, and in both cases $\frac1\alpha$ is an algebraic integer.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To understand a number, look at what it does to the others when one multiplies with it.
- If an equation has a last coefficient that is not $0$, take out a factor, and you have an inverse.
- To remove a number from under a fraction bar, multiply by its images under all the other embeddings.
- The norm turns a question on division of larger numbers into one on integers. A "no" there is final. A "yes" is only a hint, except for units.
- If one thing can be calculated in several ways, ask what each way shows that the others hide.
:::

## Problems

:::write newton proof | Why Newton skips
Whoever looks for $\sqrt2$ by Newton's method, [by correcting a guess](/read/dev.ana.deriv.newton.what-was-dropped) replaces the guess $s$ by $\frac12\left(s + \frac2s\right)$. Beginning with $\frac32$, one gets $\frac{17}{12}$ and then $\frac{577}{408}$.

(a) Let $x$ and $y$ be positive integers and $s = \frac xy$. Write the next guess as a fraction $\frac{x'}{y'}$ with $x' = x^2 + 2y^2$, and compare $x' + y'\sqrt2$ with $x + y\sqrt2$.

(b) Let $(1 + \sqrt2)^k = x_k + y_k\sqrt2$. Beginning with $\frac{x_k}{y_k}$ for some $k \ge 1$, which of the fractions $\frac{x_j}{y_j}$ does one meet?

(c) Show that $\left|\frac{x_k}{y_k} - \sqrt2\right| < \frac1{2y_k^2}$ for every $k \ge 1$.
+++ hint
What is $(x + y\sqrt2)^2$?
+++ hint
For (c): the norm of $x_k + y_k\sqrt2$ is $(x_k - y_k\sqrt2)(x_k + y_k\sqrt2)$.
+++
(a) The next guess is $\frac12\left(\frac xy + \frac{2y}x\right) = \frac{x^2 + 2y^2}{2xy}$. So $y' = 2xy$. And $(x + y\sqrt2)^2 = x^2 + 2y^2 + 2xy\sqrt2 = x' + y'\sqrt2$. *A step of Newton's method is a squaring.*

(b) The number $x_k + y_k\sqrt2$ becomes its square, which is $(1 + \sqrt2)^{2k}$. So from $k$ one goes to $2k$, then to $4k$, $8k$ and so on. From $\frac32 = \frac{x_2}{y_2}$ one gets $\frac{17}{12} = \frac{x_4}{y_4}$ and $\frac{577}{408} = \frac{x_8}{y_8}$. The others are skipped.

(c) The norm of $1 + \sqrt2$ is $-1$, so $(x_k - y_k\sqrt2)(x_k + y_k\sqrt2) = \pm1$. Take absolute values and divide by $y_k^2$:

$$\left|\frac{x_k}{y_k} - \sqrt2\right| \cdot \left(\frac{x_k}{y_k} + \sqrt2\right) = \frac1{y_k^2} .$$

The numbers $x_k$ and $y_k$ are positive integers, and $x_{k+1} = x_k + 2y_k$, $y_{k+1} = x_k + y_k$. So $x_k \ge y_k$ for all $k \ge 1$: this holds for $k = 1$, and $x_{k+1} > y_{k+1}$. Therefore the second factor is at least $1 + \sqrt2 > 2$, and the first is less than $\frac1{2y_k^2}$.
:::

:::write prime-norm proof | A prime as norm
Let $K$ be a number field and let $\alpha$ be a whole number in $K$.

(a) Suppose that $N(\alpha)$ is $p$ or $-p$ for a prime number $p$. Show that $\alpha$ cannot be split: if $\alpha = \beta\gamma$ with whole numbers $\beta$ and $\gamma$ in $K$, then one of them is a unit.

(b) Now let $\alpha$ be a whole number, neither $0$ nor a unit, that cannot be split. Must its norm be $p$ or $-p$ for a prime number $p$? Look at the number $3$ in $\mathbb Q(i)$. The whole numbers there are the $a + bi$ with integers $a$ and $b$.
+++ hint
For (b): what would be the norms of the factors, if $3$ could be split? Which integers are of the form $a^2 + b^2$?
+++
(a) We have $N(\beta)N(\gamma) = \pm p$ with two integers. As $p$ is a prime number, one of them is $1$ or $-1$. So $\beta$ or $\gamma$ is a unit.

(b) No. The norm of $3$ is $9$, which is not a prime number. Suppose that $3 = \beta\gamma$ and neither factor is a unit. The norms $a^2 + b^2$ are not negative, and their product is $9$. As neither is $1$, both are $3$. But $a^2 + b^2 = 3$ has no solution in integers: the squares up to $3$ are $0$ and $1$, and two of them give at most $2$. So $3$ cannot be split, although its norm is not a prime number.
:::
