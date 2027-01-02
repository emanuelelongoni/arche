---
id: dev.lin.forms.diagonal.table-of-squares
title: How is a form made diagonal?
status: draft
commission: the reading "how-form-made-diagonal" of the inquiry "quadratic" in docs/proposals/levels (issue 1651)
checks: dev.lin.forms.diagonal.table-of-squares/checks/
mathematics: dev.lin.forms.diagonal.table-of-squares/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You want to multiply large numbers, and all that you have is a table of squares. Is this enough?

$$47 \cdot 53 = 50^2 - 3^2 = 2500 - 9 = 2491 .$$

[It is enough][^rectangle]. For any two numbers

$$4xy = (x + y)^2 - (x - y)^2 .$$

So one looks up two squares, subtracts, and divides by $4$. When calculating machines were scarce, [people used printed tables of this kind][^tables]. A table of all products of two numbers up to $1000$ is a thick book. A table of the squares up to $2000$ is a booklet.

*The squares know all products.* This is not only a trick for merchants. It is the key to all quadratic forms, as long as one can divide by $2$.

[^rectangle]: ![rectangle]
  A strip is cut off the rectangle and laid on the other side. What is missing in the large square is the small one. The strip is drawn wider than it is.

[^tables]: They listed the whole part of $\frac{n^2}4$, so that nothing had to be divided. The numbers $x + y$ and $x - y$ are both even or both odd, so the two parts that were left out are equal and cancel. Antoine Voisin published such a table in 1817, up to $n = 20000$. It is described in [Denis Roegel's collection of old tables](https://locomat.loria.fr/voisin1817/voisin1817doc.pdf).

:::write guess line | Write your guess
Can one write $xy + yz + zx$ as a sum of squares with coefficients, such as $2(x + y)^2 - 5(y - z)^2 + \cdots$? There is no square in it to begin with.
:::

## One vector instead of two

Let $V$ be a vector space over a field $K$, and $b$ [a symmetric bilinear form][^bilinear] on $V$. It gives a number for two vectors. Now put the same vector into both places:

$$q(v) = b(v, v) .$$

Such a map $q \colon V \to K$ is called a *quadratic form*. If $V$ has finite dimension, it is in coordinates a polynomial in which every term has the degree two, like $x^2 + 6xy + y^2$. For the standard form of $\mathbb{R}^n$ it is the square of the length.

[^bilinear]: Linear in each place, and $b(v, w) = b(w, v)$. In finite dimension it is given in a basis by a symmetric matrix $G$, with $b(v, w) = x^{\mathsf T}Gy$. [What does a form say without lengths?](/read/dev.lin.nearest.form.perpendicular-to-itself)

Going from $b$ to $q$, do we lose something? It looks so. We have asked $b$ only about pairs of equal vectors.

:::pause
Expand $q(v + w) = b(v + w, v + w)$. Can you find $b(v, w)$, if you may ask for as many values of $q$ as you like?
+++
$q(v + w) = q(v) + 2b(v, w) + q(w)$, because $b(v, w) = b(w, v)$. So

$$b(v, w) = \tfrac12\bigl(q(v + w) - q(v) - q(w)\bigr) .$$

Three squares give the product, as in the table. Nothing is lost, if one can divide by $2$.
:::

:::atom lin.forms.polarisation | The squares know all products
Let $K$ be a field with $1 + 1 \ne 0$, and $q$ a quadratic form on a vector space over $K$. There is only one symmetric bilinear form $b$ with $q(v) = b(v, v)$ for all $v$, namely

$$b(v, w) = \tfrac12\bigl(q(v + w) - q(v) - q(w)\bigr) .$$

So a bijective linear map that keeps $q$ also keeps $b$.
:::

For example a linear map that keeps all lengths keeps all angles too. One need not check it.

If a polynomial is given, one reads off $b$ by halving the mixed terms. For $q = x^2 + 6xy + y^2$ the matrix is $\begin{pmatrix} 1 & 3 \\ 3 & 1 \end{pmatrix}$.

::drills products

## Where two is nothing

What if $1 + 1 = 0$?

:::atom lin.forms.false-characteristic-two | Does every such polynomial come from a product?
Let $K$ be any field. For every polynomial $q$ in $x$ and $y$ over $K$ whose terms all have the degree $2$ there is a symmetric bilinear form $b$ on $K^2$ with $q(v) = b(v, v)$ for all $v$.
:::

Take the field with the elements $0$ and $1$, and the innocent product $q = xy$. One would need half of the mixed term. There is no half.

:::pause
Prove that no $b$ belongs to $xy$ over this field. What does the formula for $q(v + w)$ become, if $q(v) = b(v, v)$ and $2 = 0$?
+++
$q(v + w) = q(v) + 2b(v, w) + q(w) = q(v) + q(w)$. So $q$ would be additive. But $xy$ has the value $0$ at $(1, 0)$ and at $(0, 1)$, and the value $1$ at their sum $(1, 1)$.
:::

The same argument shows more. Over this field $xy$ is no sum of squares with coefficients, in no coordinates at all, because every such sum is additive: $(x + y)^2 = x^2 + y^2$. *So from here on let $1 + 1 \ne 0$.*

## One good vector is enough

A form is *diagonal* in a basis if there are no mixed terms, that is, if any two different vectors of the basis are perpendicular for $b$. From here on $V$ has finite dimension, and we look for such a basis.

Suppose that we have one vector $e$ with $q(e) \ne 0$. Then every vector $v$ can be made perpendicular to $e$, by taking away the right multiple of $e$:

$$v - \frac{b(v, e)}{q(e)}\,e .$$

So [every vector is the sum of a multiple of $e$ and a vector in $e^\perp$][^split], the space of the vectors perpendicular to $e$. And only $0$ is both, because $b(ce, e) = c\,q(e)$. Now forget $e$ and go on in $e^\perp$, whose dimension is one less.

[^split]: A special case of what we know for every subspace $U$ of finite dimension on which $b$ is nondegenerate: then $V = U \oplus U^\perp$. Here $U$ is the line of $e$. The step is that of [Gram and Schmidt](/read/dev.lin.nearest.steps.parabola-and-lines). There every vector except $0$ is good, because the form is positive.

This is completing the square. In $x^2 + 6xy + y^2$ the vector $e = (1, 0)$ has the value $1$, and $x^2 + 6xy + y^2 = (x + 3y)^2 - 8y^2$.

But is there always a good vector to begin with? In $xy + yz + zx$ all three basis vectors have the value $0$. It seems that one cannot begin.

:::pause
Remember the table of squares. Which vector would you try? And in general: suppose that $q(v) = 0$ for *all* $v$. What is $b$ then?
+++
Try $(1, 1, 0)$. Its value is $1$. In general, if $q(v) = q(w) = 0$, then $q(v + w) = 2b(v, w)$. So if all values of $q$ are $0$, then all products are $0$. *If the form is not zero, there is a good vector.* One finds it among the vectors of any basis and their sums in pairs.
:::

So put $x = u + v$ and $y = u - v$. This makes squares out of the product $xy$:

:::atom lin.forms.eg-completing-the-square | No square to begin with
Over the real numbers let $x = u + v$ and $y = u - v$. Then

$$\begin{aligned} xy + yz + zx &= u^2 - v^2 + 2uz \\ &= (u + z)^2 - v^2 - z^2 . \end{aligned}$$

In the old letters this is $\bigl(\frac{x + y}2 + z\bigr)^2 - \bigl(\frac{x - y}2\bigr)^2 - z^2$.
:::

:::recall guess
There are three squares, one with plus and two with minus:
:::

:::atom lin.forms.diagonal | Every form is a sum of squares with coefficients
Let $K$ be a field with $1 + 1 \ne 0$, and $q$ a quadratic form on a space $V$ of finite dimension $n$ over $K$. There is a basis of $V$ whose vectors are perpendicular to each other. In its coordinates

$$q = a_1x_1^2 + a_2x_2^2 + \cdots + a_nx_n^2 .$$

In terms of matrices: for every symmetric matrix $A$ over $K$ there is an invertible $P$ such that $P^{\mathsf T}AP$ is diagonal.
:::

[The spectral theorem](/read/dev.lin.spectral.symmetric.tilted-ellipse) makes a real symmetric matrix diagonal too, and there $P$ can even be chosen so that it keeps lengths. But for this one has to find the zeros of a polynomial of degree $n$. Here one only adds, multiplies and divides, and it works over every field in which two is not zero. *The price is that the coefficients have less to say.*

## What the coefficients do not say

We began with $e = (1, 0)$. Somebody else begins with $(1, 1)$, whose value is $8$. The vector $(1, -1)$ is perpendicular to it and has the value $-4$. They take half of each vector. Then the values are $2$ and $-1$, the coordinates are $x + y$ and $x - y$, and

$$x^2 + 6xy + y^2 = 2(x + y)^2 - (x - y)^2 .$$

The coefficients $1, -8$ and $2, -1$ belong to the same form. What do they have in common?

:::pause
A new basis changes the matrix $A$ into $P^{\mathsf T}AP$. What happens to the determinant? Test it with the coefficients of the two people.
+++
$\det(P^{\mathsf T}AP) = (\det P)^2\det A$. So the product of the coefficients is changed by the square of a number that is not $0$. Here the products are $-8$ and $-2$, and $-8 = 2^2 \cdot (-2)$.
:::

So this product is known *up to squares*. How much this says depends on the field. Over the complex numbers every number is a square, and it says only whether the product is $0$. Over the rational numbers it says a lot, but still not everything, as the problem "Three times as much" shows.

::drills squares

::live lin-forms/own-form

:::write whole-proof proof | A basis of perpendicular vectors
Let $q(v) = b(v, v)$ be a quadratic form on a space of finite dimension over a field with $1 + 1 \ne 0$. Prove without looking back that there is a basis of vectors that are perpendicular to each other for $b$.
+++ hint
Use induction on the dimension. What if all values of $q$ are $0$?
+++
For the dimension $0$ there is nothing to show. Let the dimension be $n \ge 1$.

If $q(v) = 0$ for all $v$, then $2b(v, w) = q(v + w) - q(v) - q(w) = 0$ for all $v, w$. As $2 \ne 0$, all vectors are perpendicular to each other, and any basis will do.

Otherwise let $q(e) \ne 0$. For every $v$ the vector $v - \frac{b(v, e)}{q(e)}e$ is perpendicular to $e$. So $V$ is the sum of the line of $e$ and $e^\perp$. If $ce$ lies in $e^\perp$, then $c\,q(e) = 0$, so $c = 0$. So the sum is direct, and $e^\perp$ has the dimension $n - 1$. By induction it has a basis of perpendicular vectors. Add $e$ to it.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $1 + 1 \ne 0$, a quadratic form knows its product: $2b(v, w) = q(v + w) - q(v) - q(w)$.
- One vector $e$ with $q(e) \ne 0$ splits the space into its line and $e^\perp$. Then one goes on in $e^\perp$.
- If the form is not zero, there is such a vector, even if no square is in sight. Try the vectors of a basis. If all have the value $0$, add two of them whose product $b(v, w)$ is not $0$.
- The coefficients depend on the way. Their product changes only by the square of a number that is not $0$.
- Over the field with two elements $xy$ is no sum of squares with coefficients in any coordinates.
:::

## Problems

::problem x.lin.forms.isotropic

:::write three-times proof | Three times as much
Consider forms in two variables over the rational numbers.

(a) Show that $x^2 + y^2$ and $2x^2 + 2y^2$ are the same form in different coordinates.

(b) Show that for $x^2 + y^2$ and $3x^2 + 3y^2$ the products of the coefficients agree up to the square of a rational number.

(c) Show that nevertheless $x^2 + y^2$ and $3x^2 + 3y^2$ are not the same form in different coordinates. Which value does one of them have and the other not?
+++ hint
(a) $(x + y)^2 + (x - y)^2$. (c) Is $3$ a sum of two rational squares? Look at the remainders after division by $3$.
+++
(a) Put $x^\prime = x + y$ and $y^\prime = x - y$. This can be undone, because $2 \ne 0$, and $x^{\prime2} + y^{\prime2} = 2x^2 + 2y^2$.

(b) The products are $1$ and $9 = 3^2$.

(c) A change of coordinates does not change which values occur. The second form has the value $3$, at $(1, 0)$. Suppose that $3 = r^2 + s^2$ with rational $r, s$. With a common denominator $c$ this is $3c^2 = a^2 + b^2$ with integers $a, b, c$ and $c \ne 0$, and we may assume that no integer greater than $1$ divides all three. A square leaves the remainder $0$ or $1$ after division by $3$. So $a^2 + b^2$ is divisible by $3$ only if $a$ and $b$ are. Then $9$ divides $3c^2$, so $3$ divides $c$, a contradiction. *So over the rational numbers it is not enough that the dimensions agree, and the products up to squares.* The two forms must also have the same values, and here the remainders for the prime $3$ show a difference. Such questions are studied [one prime at a time](/read/dev.nt.quadratic.formulas.every-second-number).
:::
