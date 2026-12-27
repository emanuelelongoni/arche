---
id: dev.ring.interpolation.crt.three-theorems
title: How many theorems is the theorem on remainders?
status: draft
commission: how-many-theorems in docs/proposals/levels/designs/split-ring.yaml
raised: 2026-12-27
mathematics-changed: yes
purpose: >-
  For a reader who can solve several congruences at once, and who knows linear maps: how the same line of algebra finds
  a polynomial with given values and splits a vector space along an operator, and how to recognise it in a problem that
  mentions no ring.
assumes:
  - {atom: ring.crt.family, capability: apply}
  - {atom: ring.crt.bezout-formula, capability: apply}
  - {atom: ring.residues.classes, capability: apply}
  - {atom: ring.poly.function, capability: apply}
  - {atom: ring.poly.bezout, capability: apply}
---

Here are two problems.

Find a number that leaves $2$ when divided by $5$, and $3$ when divided by $7$.

Find a polynomial that has the value $2$ at $5$, and [the value $3$ at $7$][^line].

[^line]: ![line]
  Many curves go through the two points. The straight line is the simplest.

The first is about divisibility, and the second about a curve through two points. Now look at two solutions. For the first, write $1$ with the help of $5$ and $7$. For the second, write $1$ with the help of $x - 5$ and $x - 7$.

$$\begin{aligned} 1 &= 3 \cdot 5 - 2 \cdot 7 \\[2pt] 1 &= \tfrac12 (x - 5) - \tfrac12 (x - 7) \end{aligned}$$

In the first line $-14$ leaves $1$ when divided by $5$ and $0$ when divided by $7$, and $15$ does it the other way round. In the second line $-\tfrac12 (x - 7)$ has the value $1$ at $5$ and $0$ at $7$, and $\tfrac12 (x - 5)$ does it the other way round. So the answers are

$$\begin{aligned} 2 \cdot (-14) + 3 \cdot 15 &= 17 , \\[2pt] 2 \cdot \bigl( -\tfrac12 (x - 7) \bigr) + 3 \cdot \tfrac12 (x - 5) &= \tfrac12 x - \tfrac12 . \end{aligned}$$

:::write guess line | A guess
Is this only a likeness, or is it one theorem? If it is one, what is the *remainder* in the second problem?
:::

::drills one-line-twice

## A value is a remainder

Let $F$ be a field, for example the rational or the real numbers, and let $F[x]$ be the ring of polynomials with coefficients in $F$. Divide a polynomial $p$ by $x - a$. The remainder is a constant $c$, so $p = (x - a) q + c$. Put in $a$ for $x$, and $c = p(a)$ is left.

:::atom ring.interpolation.value | The value at a point
For a polynomial $p$ over a field and elements $a$ and $b$ of the field, $p(a) = b$ exactly when $x - a$ divides $p - b$.
:::

So to prescribe the value at $a$ is to prescribe the remainder modulo $x - a$. Take two different points $a$ and $d$. The difference $(x - d) - (x - a) = a - d$ is a constant that is not $0$, and one can divide by it. So $1$ is a multiple of $x - a$ plus a multiple of $x - d$. This is all that [the theorem on remainders](/atom/ring.crt.family) needs, in any ring. So it applies here, for any finite number of points.

The remainder may also be taken modulo other polynomials. Two polynomials over a field are called coprime if no polynomial of positive degree divides both. [It is known](/atom/ring.poly.bezout) that then $1$ is a multiple of the first plus a multiple of the second.

:::atom ring.interpolation.crt | The theorem on remainders for polynomials
Let $m_1, \dots, m_n$ be polynomials over a field $F$, any two of them coprime, with $n \ge 1$, and let $q_1, \dots, q_n$ be any polynomials. Then there is a polynomial $p$ such that $m_i$ divides $p - q_i$ for every $i$. If $p$ is one, then all of them are $p + hM$ with $M = m_1 \cdots m_n$ and any polynomial $h$.
:::

## A polynomial for each point

For integers one needs for each modulus a number that is $1$ there and $0$ for all the others. What is this for points $a_1, \dots, a_n$? A polynomial $L_i$ with the value $1$ at $a_i$ and $0$ at all other $a_j$.

:::pause
Find one for the points $1$, $2$, $3$ and $a_i = 2$. Start with a polynomial that is $0$ at $1$ and at $3$.
+++
Take $(x - 1)(x - 3)$. At $2$ it has the value $-1$. So divide by $-1$: $L_2 = -(x - 1)(x - 3)$.
:::

In general let $R_i$ be the product of all $x - a_j$ with $j \ne i$. For integers one takes the product of the other moduli in the same way. Modulo $x - a_i$ it is the constant $R_i(a_i)$, which is not $0$, because the points are different. So we [divide by this constant][^basis]. For integers one has to look for an inverse modulo the remaining modulus. Here it is simply an inverse in $F$.

[^basis]: ![basis]
  $L_1$, $L_2$ and $L_3$ for the points $1$, $2$, $3$. Each is $1$ at one of the points, marked by a dark dot, and $0$ at the two others, marked by hollow dots.

:::atom ring.interpolation.lagrange | Lagrange's formula
Let $a_1, \dots, a_n$ be different elements of a field $F$, and $L_i = R_i / R_i(a_i)$. For any $b_1, \dots, b_n$ in $F$ the polynomial

$$p = b_1 L_1 + \dots + b_n L_n$$

has the value $b_i$ at $a_i$ for every $i$. It is $0$ or has degree less than $n$, and it is the only such polynomial with these values.
:::

Why is there no other? By the theorem two solutions differ by a multiple of $M = (x - a_1) \cdots (x - a_n)$. A multiple of $M$ that is not $0$ has degree at least $n$. For integers the same reason gives only one solution that is at least $0$ and less than the product of the moduli.

:::atom ring.interpolation.three-values | Three points
The values $2$, $5$, $4$ at the points $1$, $2$, $3$ belong to

$$\begin{aligned} p &= (x - 2)(x - 3) - 5 (x - 1)(x - 3) \\ &\quad + 2 (x - 1)(x - 2) \\ &= -2x^2 + 9x - 5 . \end{aligned}$$
:::

::live ring-interpolation/through

::drills through-the-points

Here is a third problem with the same solution: write a fraction as a sum of fractions with simpler denominators. Divide the two lines at the beginning by $5 \cdot 7$ and by $(x - 5)(x - 7)$:

$$\begin{aligned} \frac{1}{35} &= \frac{3}{7} - \frac{2}{5} , \\[2pt] \frac{1}{(x - 5)(x - 7)} &= \frac{1/2}{x - 7} - \frac{1/2}{x - 5} . \end{aligned}$$

The second line is used to calculate integrals.

## Put something else in for x

A polynomial can be evaluated at more than a number. Let $T$ be a linear map from a vector space $V$ over $F$ to itself. We call it an *operator*. Then $T^2$ means to apply $T$ twice, and $1$ becomes the map $I$ that changes nothing. For example, for $f = x^2 - 3x + 2$ we have $f(T) = T^2 - 3T + 2I$. Sums go to sums, and products to products: $(fg)(T)$ is $f(T)$ after $g(T)$.

So an equation between polynomials stays true when $T$ is put in for $x$. Take the equation

$$1 = \tfrac12 (x + 1) - \tfrac12 (x - 1) .$$

:::pause
Let $T$ be the map of the real plane that exchanges the two coordinates. Put it into the equation, and apply both sides to a vector $v$. What are the two parts of $v$?
+++
One gets $v = \tfrac12 (Tv + v) - \tfrac12 (Tv - v)$, that is,

$$v = \tfrac12 (v + Tv) + \tfrac12 (v - Tv) .$$

For $v = (3, 1)$ this is $(2, 2) + (1, -1)$. Since $T^2 = I$, the map $T$ does not change the first part, and it multiplies the second by $-1$.
:::

:::aloud
$f(T)$ | f of T
$T^2 - 3T + 2I$ | T squared minus three T plus twice the identity
:::

Here is a larger example. Let $C$ be the map $(a, b, c) \mapsto (c, a, b)$ of $\mathbb{R}^3$. Three steps bring everything back, so $C^3 = I$, and the polynomial

$$x^3 - 1 = (x - 1)(x^2 + x + 1)$$

becomes $0$ when $C$ is put in. The two factors are coprime:

$$1 = \tfrac13 (x^2 + x + 1) - \tfrac13 (x + 2)(x - 1) .$$

Put in $C$. The first term sends $v$ to $\tfrac13 (C^2 v + Cv + v)$, and here [each entry is the mean][^mean] of $a$, $b$ and $c$. The second term is what is left when the mean is taken away.

[^mean]: ![mean]
  The vector $(1, 2, 6)$ is the sum of $(3, 3, 3)$ and $(-2, -1, 3)$. The first part does not change when the entries are moved on. The entries of the second add up to $0$.

So $\mathbb{R}^3$ is the sum of a line and a plane. The line consists of the vectors with three equal entries, and $C - I$ sends it to $0$. The plane consists of the vectors with $a + b + c = 0$, and $C^2 + C + I$ sends it to $0$. Only $0$ lies in both.

::live ring-interpolation/shift

::drills parts-of-a-vector

## Why it always works

Let $f$ be a polynomial with $f(T) = 0$, and let $f = f_1 f_2 \cdots f_n$, where any two factors are coprime. By the theorem there is for each $k$ a polynomial $e_k$ that is $1$ modulo $f_k$ and $0$ modulo all the others. Their sum is $1$ modulo every factor, and so $e_1 + \dots + e_n - 1$ is divisible by $f$. When we put in $T$, multiples of $f$ become $0$. So

$$v = e_1(T) v + \dots + e_n(T) v$$

for every vector $v$. Which vectors are the parts $e_k(T) v$?

:::pause
Show that $f_k(T)$ sends $e_k(T) v$ to $0$. And if $f_k(T) v = 0$, what is $e_k(T) v$?
+++
The polynomial $f_k e_k$ is divisible by $f_k$ and by all the other factors, and so by $f$. So $f_k(T) e_k(T) = 0$.

$e_k - 1$ is a multiple of $f_k$. So if $f_k(T) v = 0$, then $e_k(T) v - v = 0$, and $e_k(T) v = v$.
:::

So the $k$-th part lies in the kernel of $f_k(T)$, and on this kernel $e_k(T)$ changes nothing. On the kernel of another $f_j(T)$ it is $0$, because $e_k$ is a multiple of $f_j$. Therefore each vector has only one expression as a sum of vectors from the kernels: apply $e_k(T)$ to such a sum, and the $k$-th term comes out.

On a space of finite dimension there is always such a polynomial $f$ other than $0$. The maps $I, T, T^2, \dots$ lie in a space of finite dimension, so finitely many of them satisfy a linear equation whose coefficients are not all $0$. Write $f$ as a constant times powers of different irreducible polynomials with leading coefficient $1$. Irreducible polynomials are those of positive degree that are not a product of two of smaller degree. Powers of different ones are coprime: a common factor of positive degree would contain an irreducible polynomial that divides both.

:::atom lin.operator.primary | A space falls apart along an operator
Let $T$ be an operator on a space $V$ of finite dimension over a field, and let $f(T) = 0$, where $f = c\, p_1^{r_1} \cdots p_n^{r_n}$ with a constant $c \ne 0$, different irreducible polynomials $p_i$ with leading coefficient $1$, and all $r_i \ge 1$. Then

$$V = \ker p_1(T)^{r_1} \oplus \dots \oplus \ker p_n(T)^{r_n} ,$$

and $T$ maps each of these spaces into itself.
:::

:::aloud
$\ker p_1(T)^{r_1}$ | the kernel of p one of T, to the r one
$\oplus$ | direct sum
:::

Some of these spaces may be $\lbrace 0 \rbrace$. The last claim holds because $T$ commutes with each polynomial in $T$: if $h(T)v = 0$, then $h(T)Tv = T h(T) v = 0$.

A vector $v \ne 0$ with $Tv = \lambda v$ is called an *eigenvector*, and $\lambda$ its *eigenvalue*. If $p_i = x - \lambda$, and $\ker (T - \lambda I)^{r_i}$ is not $\lbrace 0 \rbrace$, this space is called a *generalised eigenspace*. If in addition $r_i = 1$, all its vectors except $0$ are eigenvectors. So if $f(T) = 0$ for a product $f$ of different factors $x - \lambda$, there is a basis of eigenvectors. Such an operator is called *diagonalisable*.

But no eigenvalue is needed. The quarter turn $J$ of the real plane has none, since it leaves no line through $0$ in place. It satisfies $J^2 + I = 0$, and $x^2 + 1$ is irreducible over the real numbers. The theorem gives one piece, the whole plane. For a quarter turn of space about an axis, $T - I$ sends the axis to $0$, and $T^2 + I$ sends the plane at right angles to it to $0$. So $(x - 1)(x^2 + 1)$ becomes $0$, and these are the two pieces.

::drills which-polynomials

## Another field

:::pause no
Let $K$ be a field in which $1 + 1 + 1 = 0$, for example $\mathbb{Z}/3$. Is $K^3$ still the sum of the vectors with three equal entries and the vectors whose entries add up to $0$?
+++
The entries of $(1, 1, 1)$ add up to $3 = 0$. So the line lies in the plane, and their sum is only the plane.



Over this field $x^3 - 1 = (x - 1)^3$, since the terms $3x^2$ and $3x$ vanish. The factors $x - 1$ and $x^2 + x + 1 = (x - 1)^2$ are not coprime. And the equation for $1$ had a $\tfrac13$ in it.
:::

::live ring-interpolation/shift show=mod

So the factors have to be coprime. With integers it is the same. The remainders modulo $2$ and $3$ decide a number modulo $6$. The remainders modulo $2$ and $2$ do not decide it modulo $4$.

::drills without-division

## How to recognise it

$$\begin{array}{l|l|l} & \text{coprime} & \text{one place} \\ \hline \text{integers} & \text{moduli} & \text{a remainder} \\ \text{polynomials} & x - a_i & \text{a value } p(a_i) \\ \text{operators} & \text{factors of } f & \text{a part of } v \end{array}$$

In each line the places do not depend on each other: whatever stands in one, anything may stand in the others. And in each line the work is done by things that are $1$ in one place and $0$ in the others: numbers, polynomials, and maps that keep one part of a vector.

The third line is a little different from the others. The space $V$ is not a ring. But the polynomials in $T$ form one, and it falls apart into a product. Each factor has its own $1$, namely $e_k(T)$. To apply such a map twice is the same as to apply it once, and together these maps cut the space into its parts.

:::recall guess
You wrote what the remainder in the second problem is. Is it the value of the polynomial?
:::

::drills under-another-name

## What to take with you

- The value of a polynomial at $a$ is its remainder modulo $x - a$. So to find a polynomial with given values is to solve congruences.
- An equation $1 = \dots$ between polynomials can be read with a number or with an operator in the place of $x$. Read with an operator, it takes each vector apart.
- A vector space falls apart along an operator $T$ as a polynomial $f$ with $f(T) = 0$ falls into coprime factors. A linear factor $x - \lambda$ gives the vectors with $Tv = \lambda v$, if it occurs once. There may be none except $0$.
- When several conditions seem not to touch each other, look for something that is $1$ for one of them and $0$ for the rest.

:::write whole-proof proof | Two kernels, with nothing in front of you
Let $T$ be an operator on a vector space $V$ over a field, and let $f$ and $g$ be polynomials with $f(T) g(T) = 0$ and $1 = af + bg$ for some polynomials $a$ and $b$. Prove that each vector of $V$ is the sum of a vector in $\ker f(T)$ and a vector in $\ker g(T)$, and in only one way.
+++ hint
Put $T$ into $1 = af + bg$, and apply it to a vector. Which of the two terms does $f(T)$ send to $0$?
+++
For $v$ in $V$ we have $v = a(T)f(T)v + b(T)g(T)v$. Polynomials in $T$ commute with each other. So $g(T)$ sends the first term to $0$, because $g(T)a(T)f(T)v = a(T)f(T)g(T)v = 0$. In the same way $f(T)$ sends the second term to $0$. So $v$ is a sum as wanted.

Suppose that $v = u + w = u' + w'$ with $u, u' \in \ker f(T)$ and $w, w' \in \ker g(T)$. Then $z = u - u' = w' - w$ lies in both kernels. So $z = a(T)f(T)z + b(T)g(T)z = 0$, and $u = u'$, $w = w'$.
:::

## Problems

::problem x.ring.interpolation.three-values

::problem x.lin.operator.cube
