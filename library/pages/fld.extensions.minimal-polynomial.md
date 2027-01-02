---
id: fld.extensions.minimal-polynomial
status: draft
reading:
  - id: dev.fld.extensions.one-element.one-equation-or-none
    says: Why there is one equation from which all others follow, or none at all.
  - id: dev.fld.embeddings.splitting-unique.no-preferred-root
    says: What the equation cannot say, namely which of its roots is meant.
  - id: dev.lin.annihilate.equation.one-more-than-itself
    says: The same idea for linear maps.
says: |-
  Let $K \subseteq L$ be fields and let $a \in L$. Suppose that some polynomial with coefficients in $K$, not $0$, vanishes at $a$.
  Let $p$ be a polynomial over $K$ with leading coefficient $1$ and $p(a) = 0$. Then these say the same:

  1. *It is the shortest.* No polynomial over $K$ of smaller degree vanishes at $a$, except $0$.
  2. *It contains the others.* Every $f$ over $K$ with $f(a) = 0$ is a multiple of $p$.
  3. *It does not split.* $p$ is irreducible over $K$.
  4. *It has the right degree.* The degree of $p$ is $[K(a) : K]$.

  Exactly one $p$ is of this kind. It is the *minimal polynomial* of $a$ over $K$.
needs: 'Division of polynomials with remainder, over a field. A polynomial of degree at least $1$ is *irreducible* over $K$ if it is not a
  product of two polynomials over $K$ of smaller degree. On this page such a polynomial, if it is not irreducible,
  *splits*. (Elsewhere the word often means more: into factors of degree $1$.) Two polynomials $f$ and $p$ without a common factor of degree
  at least $1$ satisfy $uf + vp = 1$ for some polynomials $u, v$. $K(a)$ is the smallest field that contains $K$ and $a$, and $[K(a):K]$ is its
  dimension as a vector space over $K$.'
techniques:
  - name: Calculate with remainders
    says: 'To write $f(a)$ as short as possible, divide $f$ by the minimal polynomial and put $a$ into the remainder. To compare $f(a)$ and
      $g(a)$, compare the remainders.'
  - name: Guess a polynomial, then count
    says: 'Find any polynomial with leading coefficient $1$ that vanishes at $a$. Find $[K(a):K]$ in some other way. If the degree is the same, you are done, and you
      also know that the polynomial is irreducible.'
  - name: Invert with the equation
    says: 'If $a \ne 0$, the constant term of the minimal polynomial is not $0$. Bring it to the other side, and divide by $a$ and by this constant. This gives
      $\tfrac1a$ as a polynomial in $a$.'
neighbours:
  stronger:
    items:
      - atom: fld.extensions.one-element
        name: The field that the equation makes
        says: '$K(a)$ is a copy of the polynomials modulo $p$, and $1, a, \dots, a^{n-1}$ is a basis, where $n$ is the degree of $p$.'
      - atom: lin.turn.minimal
        name: The minimal polynomial of a matrix
        says: 'The first two properties remain. The third can be lost, since matrices different from $0$ can have the product $0$.'
  elsewhere:
    items:
      - atom: fld.extensions.multiplication
        name: Multiplication by $a$
        how: carried over by reading $a$ as a linear map
        says: 'If $[L:K]$ is finite, then $x \mapsto ax$ is a linear map from $L$ to $L$. Its minimal polynomial is that of $a$.'
      - name: The order of an element of a group
        how: only alike
        says: '$g^k = e$ holds exactly for the multiples $k$ of the order of $g$, if the order is finite. There one divides whole numbers with remainder, here
          polynomials.'
  confused:
    items:
      - atom: lin.charpoly.minimal-divides
        name: The characteristic polynomial
        says: 'For a matrix it vanishes too, but it may be longer than necessary. The minimal polynomial divides it.'
      - atom: fld.extensions.false-same-polynomial
        name: Elements with the same minimal polynomial
        says: 'They generate copies of one field, and not always the same field. $\sqrt[3]2$ is real, and the other two cube roots of $2$ are not.'
      - atom: fld.extensions.larger-base
        name: The minimal polynomial over a larger field
        says: 'It divides the old one and can be shorter. So one always has to say *over which field*.'
  next:
    items:
      - atom: fld.extensions.product-basis
        name: Degrees multiply
        says: 'A way to find $[K(a):K]$ without looking at a polynomial.'
      - atom: fld.extensions.quadratic
        name: Fields of degree two
        says: 'If $2 \ne 0$ in $K$, they are exactly the fields that arise by adjoining a square root of an element of $K$ that is not a square in $K$.'
      - atom: fld.embeddings.count
        name: Counting embeddings
        says: 'A homomorphism of fields that starts at $K(a)$ and leaves each element of $K$ in its place must send $a$ to a root of the same
          polynomial.'
---

## A number that keeps its name to itself

Somebody has thought of a real number $a$. They do not tell you which. They tell you only that $a^2 = a + 1$.

What is $a^5$? You can say it. Whenever $a^2$ appears, replace it:

$$\begin{aligned} a^3 &= a^2 + a = 2a + 1 \\ a^4 &= 2a^2 + a = 3a + 2 \\ a^5 &= 3a^2 + 2a = 5a + 3 . \end{aligned}$$

What is $\tfrac1a$? From $a^2 - a = 1$ follows $a(a - 1) = 1$. So it is $a - 1$. Every question of this kind can be answered: you calculate with $a$, although you do not know it.

Now somebody else thinks of a number $b$, and tells you that $b^3 = 2b^2 - 1$. Again you can replace high powers by lower ones. But what is $\tfrac{1}{b - 1}$? This time there is no answer. For $b$ could be $1$: then the equation is true, and one must not divide by $b - 1$. Or $b$ could be the number from before. The equation fits both, because

$$X^3 - 2X^2 + 1 = (X - 1)(X^2 - X - 1) .$$

:::note
![three-roots]
*The three numbers that fit $b$.* Rational equations can tell the hollow dot from the two full ones. They cannot tell the two that the arrows join apart.
:::

This is the difference that matters. An equation that splits into *different* irreducible factors leaves open which of them is meant. An equation that does not split leaves nothing open that rational equations could decide. It is all that polynomials with rational coefficients can say about the number.

On this page an equation is *short* if its degree is small.

| The element | over the field | its minimal polynomial |
| --- | --- | --- |
| $\sqrt2$ | $\mathbb{Q}$ | $X^2 - 2$ |
| $\sqrt2$ | $\mathbb{R}$ | $X - \sqrt2$ |
| $i$ | $\mathbb{Q}$, and also $\mathbb{R}$ | $X^2 + 1$ |
| $\sqrt[3]2$ | $\mathbb{Q}$ | $X^3 - 2$ |
| $\sqrt2 + \sqrt3$ | $\mathbb{Q}$ | $X^4 - 10X^2 + 1$ |
| $\omega = e^{2\pi i/3}$ | $\mathbb{Q}$ | $X^2 + X + 1$, and not $X^3 - 1$ |
| an element $c$ of $K$ | $K$ | $X - c$ |
| $\pi$ | $\mathbb{Q}$ | none. That no equation fits is a theorem of Lindemann. |

::drills read

## What one can do with it

:::note
*Two numbers are enough.* A polynomial in $a$ with rational coefficients may be as long as it likes. If $a^2 = a + 1$, it can be written $u + va$ with rational $u$ and $v$.
:::

Replacing high powers again and again is division with remainder. Write $f = q \cdot p + r$, where the degree of $r$ is smaller than that of $p$. Put in $a$. Then $f(a) = r(a)$, since $p(a) = 0$.

:::claim remainders | Remainders decide
Let $p$ be the minimal polynomial of $a$ over $K$, and let $f$ and $g$ be polynomials over $K$. Then $f(a) = g(a)$ exactly when $f$ and $g$ leave the same remainder on division by $p$.
+++
If the remainders are the same, $f(a)$ and $g(a)$ are the value of this remainder at $a$. Conversely, let $r$ and $s$ be the two remainders and let $r(a) = s(a)$. Then $r - s$ vanishes at $a$, and its degree is smaller than that of $p$. So $r - s = 0$.
:::

And how does one find $p$? The four properties are four tests, since each of them implies the others. (The proof is at the end of the page.) In practice one finds *some* polynomial that vanishes at $a$, and then uses the test that is cheapest.

| One knows | The test |
| --- | --- |
| that $p$ has degree $2$ or $3$ | Has $p$ a root in $K$? If not, it is irreducible. |
| that $p$ has integer coefficients, and a prime number fits | [Eisenstein’s criterion](/atom/ring.reduction.eisenstein), for example for $X^5 - 2$. It excludes integer factors, and [then there are no rational ones](/atom/ring.content.transfer) either. |
| the degree of $K(a)$ | Is it the degree of $p$? |

From degree $4$ on it is not enough that there is no root. $X^4 + 4$ has no real root at all, and yet

$$X^4 + 4 = (X^2 + 2X + 2)(X^2 - 2X + 2) .$$

:::pause
Let $s = \sqrt2 + \sqrt3$. Then $s^2 = 5 + 2\sqrt6$, so $(s^2 - 5)^2 = 24$, and $s$ is a root of $X^4 - 10X^2 + 1$. Why is this irreducible over $\mathbb{Q}$?
+++
Count. We have $\tfrac1s = \sqrt3 - \sqrt2$. So $\mathbb{Q}(s)$ contains $\sqrt3 = \tfrac12 \bigl(s + \tfrac1s\bigr)$ and $\sqrt2 = \tfrac12 \bigl(s - \tfrac1s\bigr)$. So it is the field $\mathbb{Q}(\sqrt2, \sqrt3)$, and this has degree $2 \cdot 2$, because [degrees multiply](/atom/fld.extensions.product-basis) and $\sqrt3$ is not in $\mathbb{Q}(\sqrt2)$. (From $\sqrt3 = x + y\sqrt2$ with rational $x, y$ one gets $xy = 0$ by squaring. Then $\sqrt3$ or $\sqrt6$ would be rational.) The polynomial has degree $4$ too. By the fourth property it is the minimal polynomial, and by the third it is irreducible.
:::

::drills calculate

## Why it does not split

:::write why-irreducible line
Let $a$ be a square matrix in place of a number. There is still a shortest polynomial that vanishes at $a$. Must it be irreducible?
:::

Suppose that $p = gh$, with $g$ and $h$ of smaller degree. Then $g(a) \cdot h(a) = 0$. In a field a product is $0$ only if a factor is. So $g(a) = 0$ or $h(a) = 0$, and $p$ was not the shortest.

Which part of this belongs to fields? Only one step. Take the matrix

$$a = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix} .$$

It satisfies $(a - 1)(a - 2) = 0$, where $1$ and $2$ stand for the multiples of the identity matrix. Neither factor is $0$. No polynomial $X - c$ vanishes at $a$, since $a$ is not a multiple of the identity matrix. So its shortest polynomial is $(X - 1)(X - 2)$, and it splits.

:::claim field-or-not | What irreducible means for what one can calculate
Let $K$ be a field and $A$ a ring with $1 \ne 0$ that contains $K$, such that the elements of $K$ commute with all elements of $A$. Let $a \in A$, and let some polynomial over $K$, not $0$, vanish at $a$. Let $p$ be one of smallest degree, with leading coefficient $1$. Then the polynomials over $K$ that vanish at $a$ are exactly the multiples of $p$. And the ring $K[a]$ of all $f(a)$ is a field exactly when $p$ is irreducible.
+++
*Multiples.* Let $f(a) = 0$. Write $f = qp + r$ with $r$ of smaller degree than $p$. Then $r(a) = 0$, so $r = 0$. Conversely, $q(a)p(a) = 0$ for every $q$.

*If $p$ splits.* Let $p = gh$ with factors of smaller degree. Then $g(a)$ and $h(a)$ are not $0$, but their product is. In a field this does not happen.

*If $p$ is irreducible.* The ring $K[a]$ is commutative. Let $f(a) \ne 0$. Then $p$ does not divide $f$. As $p$ is irreducible, the two have no common factor of degree at least $1$, and so there are polynomials $u, v$ with $uf + vp = 1$. Put in $a$: $u(a) f(a) = 1$. So $f(a)$ has an inverse in $K[a]$.
:::

So the riddle at the beginning was typical. If the equation does not split, one can divide by everything that is not $0$, without knowing more. If the shortest polynomial of a matrix splits, there are expressions that are not $0$ and by which one cannot divide. And if a number satisfies an equation with two different irreducible factors, one cannot say from the equation alone which of the two vanishes.

| What if … | What one gets |
| --- | --- |
| one does not ask for the leading coefficient $1$ | All multiples $c \cdot p$ with $c \ne 0$ in $K$ are equally short. The $1$ picks one of them. |
| one takes a larger field in place of $K$ | More polynomials are allowed, so $p$ may split. Over $\mathbb{R}$ the polynomial of $\sqrt[3]2$ is $X - \sqrt[3]2$. |
| no polynomial vanishes at $a$, except $0$ | There is nothing to divide by. Then $f(a) = g(a)$ only if $f = g$. |
| $a$ is a matrix | There is a shortest polynomial, and all others are multiples of it. It may split. |

::drills change

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write reverse proof | The equation of the inverse
Let $K \subseteq L$ be fields, let $a \in L$ with $a \ne 0$, and let $X^n + c_{n-1}X^{n-1} + \dots + c_1X + c_0$ be its minimal polynomial over $K$. Find the minimal polynomial of $\tfrac1a$.
+++ hint
Divide the equation for $a$ by $a^n$.
+++ hint
How large is $[K(\tfrac1a) : K]$?
+++
Divide $a^n + c_{n-1}a^{n-1} + \dots + c_1a + c_0 = 0$ by $a^n$. With $b = \tfrac1a$ one gets
$$1 + c_{n-1}b + \dots + c_1b^{n-1} + c_0b^n = 0 .$$
Here $c_0 \ne 0$. Otherwise $X$ would divide the minimal polynomial. As this is irreducible, it would be $X$, and $a$ would be $0$. So divide by $c_0$:
$$X^n + \tfrac{c_1}{c_0}X^{n-1} + \dots + \tfrac{c_{n-1}}{c_0}X + \tfrac{1}{c_0}$$
vanishes at $b$. Its degree is $n = [K(a) : K]$. And $K(b) = K(a)$, since each contains the inverse of its generator. So by the fourth property it is the minimal polynomial. Nobody had to show that it is irreducible.
:::

::problem x.fld.extensions.denominator
