---
id: dev.ring.cancel.rectangular.a-hundred-rows
title: What does $1-ab$ know about $1-ba$?
status: draft
commission: the reading "two-orders" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.rectangular.a-hundred-rows/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take a matrix with a hundred rows and a hundred columns. On the diagonal every entry is $2$, and everywhere else the entries are $1$.

Its inverse has $\tfrac{100}{101}$ on the diagonal and $-\tfrac1{101}$ everywhere else.

One can check this. Multiply a row of the first matrix by a column of the second. If they belong to the same place, we get $2 \cdot \tfrac{100}{101} - 99 \cdot \tfrac1{101} = 1$, and otherwise $\tfrac{100}{101} - 2 \cdot \tfrac1{101} - 98 \cdot \tfrac1{101} = 0$. That is correct, and it explains nothing. How does one find such an inverse?

:::write guess line
What would the inverse be for two rows and two columns, and for three? Where may the $101$ come from? One line.
:::

## A series that does not converge

Let $J$ be the matrix with all entries $1$. Then our matrix is $1 + J$, where $1$ means the identity matrix. We calculate with fractions. We want the inverse of one plus something, and for this [there is a series](/read/dev.ring.cancel.paths.a-sum-that-stops):

$$(1 + J)^{-1} = 1 - J + J^2 - J^3 + \cdots$$

Try it. Every entry of $J^2$ is a sum of a hundred ones, so $J^2 = 100J$, and $J^3 = 100^2J$. The series is

$$1 - J + 100J - 100^2J + 100^3J - \cdots$$

This is hopeless. The partial sums become larger and larger, with changing signs.

Let us be stubborn and calculate with it all the same. Collect what stands with $J$:

$$1 - \bigl(1 - 100 + 100^2 - 100^3 + \cdots\bigr)J .$$

:::pause
If you did not know better, what would you write for the sum in the brackets?
+++
It is a geometric series with the ratio $-100$. The formula $\tfrac1{1 - q}$ would give $\tfrac1{1 + 100} = \tfrac1{101}$. For real numbers the formula holds only for $\lvert q \rvert < 1$. As a statement about sums this is wrong.
:::

:::aloud
$\lvert q \rvert < 1$ | the absolute value of q is less than one
:::

But look what comes out: $1 - \tfrac1{101}J$. This is the inverse from the beginning. And whoever has it does not need the series any more. As $J^2 = 100J$,

$$\begin{aligned} &(1 + J)\bigl(1 - \tfrac1{101}J\bigr) \\ &\quad = 1 + \bigl(1 - \tfrac1{101} - \tfrac{100}{101}\bigr)J = 1 . \end{aligned}$$

In the other order the calculation is the same.

Guess with the series, and prove by multiplying out. That is the method of this page.

:::recall guess
Compare with your guess. For $n$ rows and columns the inverse is $1 - \tfrac1{n + 1}J$. For two rows the entries are $\tfrac23$ and $-\tfrac13$, and for three they are $\tfrac34$ and $-\tfrac14$.
:::

## Two products from two factors

Why did it work? The matrix $J$ is a product, [a column times a row][^rects]. Let $u$ be the column of a hundred ones, and $v$ the row of a hundred ones. Then $uv = J$ is a large matrix. In the other order $vu$ is a single number, and it is $100$.

[^rects]: ![rects]
  Above a column times a row, below the row times the column.

So each time a $v$ meets a $u$ in $uvuvuv$, a number appears. This is what we have used when we wrote $J^2 = 100J$. We have exchanged a question about $1 + uv$, a matrix with ten thousand entries, for a question about $1 + vu$, which is $101$.

Let us try this with two elements $a$ and $b$ of any [ring][^ring]. Suppose that we know the inverse of $1 - ab$. What about $1 - ba$? Believe in the series for a moment:

[^ring]: The product need not be commutative. Otherwise there would be nothing to ask, because $ab = ba$.

$$\begin{aligned} (1 - ba)^{-1} &= 1 + ba + baba + bababa + \cdots \\ &= 1 + b\,(1 + ab + abab + \cdots)\,a \\ &= 1 + b\,(1 - ab)^{-1}a . \end{aligned}$$

In a ring the infinite sums may have no meaning at all. But the two ends, $(1 - ba)^{-1}$ and $1 + b\,(1 - ab)^{-1}a$, can stand without them.

:::pause
Let $w$ be the inverse of $1 - ab$. Prove without series that $(1 - ba)(1 + bwa) = 1$. *Hint:* from $(1 - ab)w = 1$ you know what $abw$ is.
+++
We have $abw = w - 1$. So
$$\begin{aligned} &(1 - ba)(1 + bwa) \\ &\quad = 1 - ba + bwa - b(abw)a \\ &\quad = 1 - ba + bwa - b(w - 1)a \\ &\quad = 1 . \end{aligned}$$
In the same way $wab = w - 1$ gives $(1 + bwa)(1 - ba) = 1$.
:::

:::atom ring.noncomm.unit-one-minus | From one order to the other
Let $a$ and $b$ be elements of a ring. If $1 - ab$ has the inverse $w$ on both sides, then $1 + bwa$ is the inverse of $1 - ba$ on both sides.
:::

The two halves of the proof do not need each other. If $w$ is an inverse of $1 - ab$ only on the right, then $1 + bwa$ is an inverse of $1 - ba$ on the right.

Our column and our row are not elements of one ring. But go through the proof again: each product in it is one of matrices whose sizes match, and the laws that it uses hold for these too.

:::atom ring.cancel.rectangular | Tall times wide, and wide times tall
Let $u$ be a matrix with $m$ rows and $n$ columns and $v$ a matrix with $n$ rows and $m$ columns, with entries in a ring. If the $n \times n$ matrix $1 - vu$ has an inverse $w$, then the $m \times m$ matrix $1 - uv$ has the inverse $1 + uwv$. So one of the two is invertible if and only if the other is.
:::

For our matrix keep the column $u$ of ones, but let $v$ now be the row with the entries $-1$, so that $uv = -J$. Then $1 - vu = 101$, and we get $1 + u\,\tfrac1{101}v = 1 - \tfrac1{101}J$.

This is of use in practice. Suppose that one knows the inverse of a large matrix $A$, and that one entry of $A$ changes. The new matrix is $A - uv$ with a column $u$ and a row $v$, and $A - uv = A\bigl(1 - (A^{-1}u)v\bigr)$. So a single number, $1 - vA^{-1}u$, tells whether the new matrix is invertible. If it is, the formula gives the inverse with little work.

::drills large

::live ring-cancel/own-pair show=inverse

## Without the one

So $1 - ab$ and $1 - ba$ are both units, or neither of them is. What about $ab$ and $ba$ themselves?

:::pause no
If $ab$ is a unit, is $ba$ a unit?
+++
Let $D$ differentiate real polynomials and let $J$ now stand for integrating from $0$. Then $DJ = 1$ is a unit. But $JD$ sends the constant polynomial $1$ to $0$, so it is not a unit. [The constant is lost](/read/dev.ring.cancel.one-shift.the-lost-constant).

If the factors need not lie in one ring, small matrices do it too. Take a row $v$ and a column $u$, both with the entries $1$ and $0$. Then $vu$ is the number $1$, and $uv$ is a $2 \times 2$ matrix that sends the second unit vector to $0$.
:::

Why is there no way out? We found the inverse of $1 - ba$ as $1$ plus something that begins with $b$ and ends with $a$. The $1$ takes care of what $a$ kills: if $ax = 0$ for some $x \ne 0$, then $(1 - ba)x = x$. But $(ba)x = 0$, and nothing can repair that. This is what happens to the constants under differentiation.

The number $0$ is an exception. It is the only one. Let $a$ and $b$ be elements of an [algebra][^algebra] over a field, and $\lambda \ne 0$ an element of the field. We write $\lambda$ also for $\lambda \cdot 1$. Then

[^algebra]: A ring that is also a vector space over the field, in such a way that numbers can be moved through products. Examples are the square matrices of a fixed size, and the linear maps from a space to itself.

$$\lambda - ab = \lambda\bigl(1 - (\lambda^{-1}a)\,b\bigr) ,$$

and we may exchange $\lambda^{-1}a$ and $b$. So $\lambda - ab$ is a unit if and only if $\lambda - ba$ is one. For square matrices with entries in a field this says that $ab$ and $ba$ have the same [eigenvalues][^eigen] other than $0$. For square matrices of one size $0$ is no exception either: if $ab$ is invertible, then $a$ reaches everything and $b$ kills only $0$. For square matrices each of these is enough for an inverse, so $ba$ is invertible too. The exception needs different sizes, or something like infinite dimension. The last problem looks at the eigenvectors themselves.

:::aloud
$\lambda$ | lambda
:::

[^eigen]: The numbers $\lambda$ such that $Ax = \lambda x$ for some $x \ne 0$. For a square matrix this means that $\lambda - A$ is not invertible. [Which lines does a map keep?](/read/dev.lin.invariant.lines.ten-times)

For square matrices $ab$ and $ba$ share even more than their eigenvalues other than $0$. [They have the same characteristic polynomial](/atom/lin.charpoly.ab-ba). But this needs determinants.

::live ring-cancel/own-pair show=lines

::drills orders

:::write whole-proof proof | The exchange, with nothing in front of you
Let $a$ and $b$ be elements of a ring, and let $1 - ab$ have the inverse $u$ on both sides. Find the inverse of $1 - ba$, and prove that it is one on both sides. If you do not remember the formula, find it again.
+++ hint
Write down the series for $(1 - ba)^{-1}$, whether it means anything or not, and take $b$ out on the left and $a$ on the right.
+++
The series $1 + ba + baba + \cdots$ suggests $1 + b(1 + ab + \cdots)a$, that is, $1 + bua$. This was a guess. Here is the proof.

From $(1 - ab)u = 1$ we get $abu = u - 1$. So

$$\begin{aligned} &(1 - ba)(1 + bua) \\ &\quad = 1 - ba + bua - b(abu)a \\ &\quad = 1 - ba + bua - bua + ba = 1 . \end{aligned}$$

From $u(1 - ab) = 1$ we get $uab = u - 1$. So

$$\begin{aligned} &(1 + bua)(1 - ba) \\ &\quad = 1 - ba + bua - b(uab)a \\ &\quad = 1 - ba + bua - bua + ba = 1 . \end{aligned}$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A formula may be found with means that prove nothing. Then prove it by multiplying out.
- $1 - ab$ and $1 - ba$ are both units, or neither is. The inverse of one gives the inverse of the other.
- Sometimes one of the two orders is much smaller. Go there to calculate.
- $ab$ can be a unit when $ba$ is not. For $\lambda - ab$ and $\lambda - ba$, with $\lambda$ in a field over which one calculates, this can happen only if $\lambda = 0$.
:::

## Problems

:::write integral-equation proof | An equation with an integral
Let $g$ be a continuous function on the interval from $0$ to $1$. Find a continuous function $f$ on this interval with
$$f(x) - x\int_0^1 y\,f(y)\,dy = g(x) \quad \text{for all } x .$$
Is it the only one? What happens if $x\int_0^1 y f(y)\,dy$ is replaced by $3x\int_0^1 yf(y)\,dy$?
+++ hint
The second term is $a(b(f))$, where $b$ makes a number from a function, and $a$ makes a function from a number.
+++ hint
What is $ba$? It takes a number to a number.
+++
For a continuous function $f$ let $b(f) = \int_0^1 yf(y)\,dy$, a number, and for a number $c$ let $a(c)$ be the function $x \mapsto cx$. Both maps are linear. The equation is $(1 - ab)f = g$. In the other order $ba(c) = \int_0^1 y \cdot cy\,dy = \tfrac c3$. So $1 - ba$ is multiplication by $\tfrac23$, with the inverse $\tfrac32$. By the formula of this page, in which each product has a meaning here too, $1 - ab$ has the inverse $1 + a\,\tfrac32\,b$. So there is exactly one solution, namely
$$f(x) = g(x) + \tfrac32\,x\int_0^1 y\,g(y)\,dy .$$

With $3a$ in place of $a$, the product $ba$ becomes $1$, and $1 - ba = 0$ has no inverse. So $1 - ab$ has none either. In fact $f(x) = x$ solves the equation for $g = 0$, since $x - 3x \cdot \tfrac13 = 0$. So if there is a solution, there are infinitely many. And there is one only if $b(g) = 0$: apply $b$ to both sides of $f - abf = g$, and you get $b(f) - b(f) = b(g)$, because now $ba = 1$. In this case $f = g$ is a solution.
:::

::problem x.ring.cancel.same-kernels
