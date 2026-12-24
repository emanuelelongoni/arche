---
id: dev.ring.quotient.kill.adjoin-root
title: How does one adjoin a root?
status: draft
commission: adjoin-root in docs/proposals/levels/designs/kill.yaml
purpose: >-
  For a reader who knows quotient rings and polynomial rings: how a root of a polynomial is made where there was none,
  how one computes with it, when the result is a field, and why two roots of the same irreducible polynomial cannot be
  told apart by computing.
assumes:
  - {atom: ring.quotient.ring, capability: apply}
  - {atom: ring.poly.evaluation, capability: apply}
  - {atom: ring.forced.image, capability: apply}
  - {atom: ring.poly.division, capability: apply}
---

No real number has the square $-1$. Suppose that you have never heard of complex numbers, and that you want such a number. How could you make one?

You could invent a sign for it, say $X$, and compute with it as one does with a letter. Then there are expressions such as $3 + 2X$ and $X^3 - X$. These are the polynomials with real coefficients. In them $X^2$ is not $-1$. But we know what to do when something is not zero and we want it to be. We set it equal to zero.

So take the ring $\mathbb{R}[X]$ and divide by the ideal $(X^2 + 1)$. In the quotient $X^2 + 1 = 0$, and therefore $X^2 = -1$.

Is this allowed? It cannot lead to a contradiction, since a quotient ring is a ring. But it could be that too much has become zero, perhaps everything. And we do not yet know what we have got.

## What is in it

We write $x$ for the coset of $X$. So $x^2 = -1$, $x^3 = -x$, $x^4 = 1$, and every power of $x$ is one of $1, x, -1, -x$. Every polynomial in $x$ can be written as $a + bx$ with real $a$ and $b$.

:::pause
Can two different expressions $a + bx$ and $c + dx$ be equal in the quotient?
+++
Then $(a - c) + (b - d)X$ is a multiple of $X^2 + 1$. But a multiple of $X^2 + 1$ is $0$ or has at least the degree $2$. So $a = c$ and $b = d$.
:::

So the elements of the quotient are [the points of a plane][^quarter], and not everything has become zero. The real numbers are still there, as the elements with $b = 0$.

[^quarter]: ![quarter]
  The element $a + bx$ is drawn at the point $(a, b)$. To multiply by $x$ is to make a quarter turn.

The same works for other polynomials. To reduce a polynomial $p$ modulo $f$, divide it by $f$ and keep the remainder.

:::atom ring.poly.division | Division with remainder
Let $g$ be a polynomial whose leading coefficient has an inverse. For every polynomial $p$ there is exactly one pair of polynomials $q$ and $r$ with

$$p = qg + r$$

in which $r$ has smaller degree than $g$, or is $0$.
:::

For a polynomial of degree two this gives:

:::atom ring.quotient.linear | One normal form for each element
Let $D$ be a commutative ring with $1 \ne 0$, and $q = X^2 + uX + v$ a polynomial with coefficients in $D$. Every element of $D[X]/(q)$ is the coset of $aX + b$ for exactly one pair $a, b$ in $D$.
:::

:::atom ring.quotient.integers | An example with integers
In $\mathbb{Z}[X]/(X^2 + X + 1)$ let $x$ be the coset of $X$. Then $x^2 = -x - 1$. For instance

$$2x^2 + 5x + 4 = -2x - 2 + 5x + 4 = 3x + 2 .$$
:::

## Is it a field?

In the real numbers one can divide. Can one still do so after $x$ has been added?

:::pause
In $\mathbb{R}[X]/(X^2 + 1)$, find the inverse of $1 + x$. Then find the inverse of $a + bx$, if $a$ and $b$ are not both $0$.
+++
We have $(1 + x)(1 - x) = 1 - x^2 = 2$. So the inverse is $\frac12(1 - x)$.

In the same way $(a + bx)(a - bx) = a^2 + b^2$. This is a positive real number, so the inverse is $\frac{a - bx}{a^2 + b^2}$.
:::

So we have made a field, and everyone who does this makes the same one: the complex numbers.

It does not always go so well. Set $X^2 - 1$ equal to zero in $\mathbb{R}[X]$. Then $(x - 1)(x + 1) = 0$, although neither factor is $0$, by the normal form. In a field this is impossible. The reason is that $X^2 - 1$ is a product.

A polynomial over a field is called *irreducible* if it is not constant and is not the product of two polynomials of smaller degree. If $f$ is irreducible, does every nonzero element of $F[X]/(f)$ have an inverse? We need a way to find it when no trick is at hand.

:::atom ring.poly.bezout | One as a combination
Let $p$ and $f$ be polynomials over a field $F$. They have no common factor except constants exactly when there are polynomials $u$ and $v$ over $F$ with

$$up + vf = 1 .$$
:::

:::pause
Let $f$ be irreducible, and let $p$ not be a multiple of $f$. Why do $p$ and $f$ have no common factor except constants? And what does the equation say in $F[X]/(f)$?
+++
A factor of $f$ is constant, or it is a constant times $f$. The second kind does not divide $p$.

In the quotient $f$ is zero. So the equation says that the coset of $u$ times the coset of $p$ is $1$. We have found the inverse.
:::

:::atom ring.splitting.quotient | A field with a root
Let $F$ be a field and $f$ an irreducible polynomial over $F$. Then $E = F[X]/(f)$ is a field. Sending each $c$ in $F$ to its coset places a copy of $F$ in $E$. The coset $x$ of $X$ is a root of $f$: if one puts $x$ into any polynomial $p$, one gets the coset of $p$, and the coset of $f$ is $0$.
:::

The last part looks like a trick with words, but this is all there is to it. The coset of $X$ is a root of $f$ because we have divided by $f$.

The polynomials $u$ and $v$ can be found by dividing with remainder again and again, as for integers.

:::pause
The polynomial $X^3 - 2$ is irreducible over $\mathbb{Q}$: otherwise it had a factor of degree one, and $2$ had a rational cube root. Find the inverse of $1 + x$ in $\mathbb{Q}[X]/(X^3 - 2)$. Divide $X^3 - 2$ by $X + 1$.
+++
The division gives $X^3 - 2 = (X + 1)(X^2 - X + 1) - 3$. In the quotient the left side is $0$. So $(x + 1)(x^2 - x + 1) = 3$, and the inverse is $\frac13(x^2 - x + 1)$.
:::

The integers are not a field, and the quotient $\mathbb{Z}[X]/(X^2 + X + 1)$ is none either. In it $2$ has no inverse, for $2(ax + b)$ is $2ax + 2b$, and this is never $1$.

With $\mathbb{Z}/2$ in the place of $\mathbb{Z}$ the same equation gives a field.

:::atom ring.quotient.binary | Four elements
Over $\mathbb{Z}/2$ divide by $X^2 + X + 1$. The quotient has the four elements $0$, $1$, $x$ and $x + 1$, and $x^2 = x + 1$, since $-1 = 1$.
:::

Here $x(x + 1) = x^2 + x = 1$. So [each element except $0$ has an inverse][^table].

[^table]: ![four]
  Products of the elements other than $0$. In the shaded places the product is $1$.

## Any polynomial

Let $p$ be any polynomial over a field $F$ that is not constant. Can we always find a field in which it has a root?

:::pause
If $p$ is irreducible, we are done. What do you do if it is not?
+++
Take an irreducible factor $f$ of $p$. There is one: if $p$ is not irreducible itself, it is a product of polynomials of smaller degree, and one can go on with one of them that is not constant, until no factor can be split. A root of $f$ is a root of $p$.
:::

:::atom ring.splitting.root | There is always a root somewhere
Let $F$ be a field and $p$ a polynomial over $F$ of positive degree. There is a field $L$ that contains $F$, with the same arithmetic on $F$, in which $p$ has a root.
:::

With a root $a$ one can split off a factor $T - a$ over the larger field.

:::atom ring.splitting.circle | Both roots at once
In $E = \mathbb{R}[X]/(X^2 + 1)$ let $a$ be the coset of $X$. Then $a^2 = -1$, the inverse of $1 + a$ is $\frac12(1 - a)$, and

$$T^2 + 1 = (T - a)(T + a) .$$
:::

So $-a$ is a root as well. We made one, and we received two.

## Which root is it?

Which of the two square roots of $-1$ did we make? The question has no answer, and this is worth understanding.

Let $L$ be a field that contains $F$, and let $a$ in $L$ be a root of an irreducible polynomial $f$ over $F$. Put $a$ into all polynomials over $F$. This is a ring map $F[X] \to L$.

:::pause
Show that its kernel is $(f)$. Suppose that $p(a) = 0$ and that $p$ is not a multiple of $f$.
+++
Then $up + vf = 1$ for some polynomials $u$ and $v$. Put in $a$. The left side is $0$ and the right side is $1$. This is impossible in a field.

So only multiples of $f$ go to zero. And all of them do, since $f(a) = 0$.
:::

Therefore $F[X]/(f)$ is isomorphic to the set of all values $p(a)$. This set is a field that contains $F$ and $a$, and it is written $F(a)$. The isomorphism sends $x$ to $a$ and leaves $F$ as it is.

:::atom ring.maps.shifted-evaluation | A root that we already know
Let $w = i\sqrt5$, so that $w^2 = -5$. The number $1 + w$ is a root of $X^2 - 2X + 6$. The map $p \mapsto p(1 + w)$ gives an isomorphism from $\mathbb{Q}[X]/(X^2 - 2X + 6)$ to $\mathbb{Q}(w)$.
:::

If $b$ is another root of the same $f$, the field $F(b)$ is isomorphic to the same quotient. So $F(a)$ and $F(b)$ are isomorphic, by a map that sends $a$ to $b$ and leaves $F$ as it is. Whatever one can say about $a$ by equations with coefficients in $F$ is true of $b$ too.

This can be surprising. The polynomial $X^3 - 2$ has [three complex roots][^cube]. One is the real number $\sqrt[3]{2}$, and the others are not real. Still, the field that the real root generates over $\mathbb{Q}$ and the field that another one generates have the same arithmetic.

[^cube]: ![cube]
  The three cube roots of $2$ in the plane. Only the dark one is real. By computing with rational coefficients one cannot tell them apart.

## What to take with you

- If you want an object with a certain property and have none, begin with one that is free, and impose the property.
- After imposing, ask two things. Has everything collapsed? And what is a normal form for what is left?
- To invert an element of $F[X]/(f)$, divide with remainder until you reach a constant.
- That something is a root, or an inverse, is a statement about equations. What satisfies the same irreducible equation cannot be told apart by equations.

## Problems

::problem x.ring.quotient.complex

::problem x.ring.maps.quadratic-polynomial

::problem x.ring.maps.quadratic-field
