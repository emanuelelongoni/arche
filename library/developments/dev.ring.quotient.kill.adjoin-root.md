---
id: dev.ring.quotient.kill.adjoin-root
title: How does one adjoin a root?
status: draft
commission: adjoin-root in docs/proposals/levels/designs/kill.yaml
raised: 2026-12-27
mathematics-changed: yes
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

You could invent a sign for it, say $X$, and compute with it as one does with a letter. Then there are expressions such as $3 + 2X$ and $X^3 - X$. These are the polynomials with real coefficients. In them $X^2$ is not $-1$, and so $X^2 + 1$ is not zero. But we know what to do when something is not zero and we want it to be. We set it equal to zero.

So take the ring $\mathbb{R}[X]$ and divide by the ideal $(X^2 + 1)$. In the quotient $X^2 + 1 = 0$, and therefore $X^2 = -1$.

Is this allowed? It cannot lead to a contradiction, since a quotient ring is a ring. But it could be that too much has become zero, perhaps everything. And we do not yet know what we have got.

:::write guess short | A guess
What do the elements of this quotient look like, and can one divide in it? What would happen with another polynomial in the place of $X^2 + 1$?
:::

## What is in it

We write $x$ for the coset of $X$. So $x^2 = -1$, $x^3 = -x$, $x^4 = 1$, and every power of $x$ is one of $1, x, -1, -x$. Every polynomial in $x$ can be written as $a + bx$ with real $a$ and $b$.

:::pause
Can two different expressions $a + bx$ and $c + dx$ be equal in the quotient?
+++
No. Suppose that they are equal. Then $(a - c) + (b - d)X$ is a multiple of $X^2 + 1$. But a multiple of $X^2 + 1$ is $0$ or has at least the degree $2$. So $a = c$ and $b = d$.
:::

So each element of the quotient is $a + bx$ for one pair of real numbers. We can draw them as [the points of a plane][^quarter], and we see that not everything has become zero. The real numbers are still there, as the elements with $b = 0$.

[^quarter]: ![quarter]
  The element $a + bx$ is drawn at the point $(a, b)$. Full: the powers of $x$. Hollow: some other elements. To multiply by $x$ is to make a quarter turn.

The same works for other polynomials. If the leading coefficient of $f$ has an inverse, one can reduce any polynomial $p$ modulo $f$: divide it by $f$ and keep the remainder.

:::atom ring.poly.division | Division with remainder
Let $g$ be a polynomial over a commutative ring $D$, whose leading coefficient has an inverse. For every polynomial $p$ over $D$ there is exactly one pair of polynomials $q$ and $r$ over $D$ with

$$p = qg + r$$

in which $r$ has smaller degree than $g$, or is $0$.
:::

To find them, subtract multiples of $g$ from $p$ that remove the leading term, until the degree is smaller than that of $g$. And if $qg + r = q'g + r'$, then $r - r'$ is a multiple of $g$. As the leading coefficient of $g$ has an inverse, a multiple of $g$ other than $0$ has at least the degree of $g$. So $r - r' = 0$, and then $(q - q')g = 0$. If $q - q'$ were not $0$, this product would not be $0$ either, again because the leading coefficient of $g$ has an inverse. So $q = q'$ too.

For a polynomial of degree two this gives:

:::atom ring.quotient.linear | One normal form for each element
Let $D$ be a commutative ring with $1 \ne 0$, and $f$ a polynomial $X^2 + cX + d$ with coefficients in $D$. Every element of $D[X]/(f)$ is the coset of $a + bX$ for exactly one pair $a, b$ in $D$. This is its *normal form*.
:::

:::atom ring.quotient.integers | An example with integers
In $\mathbb{Z}[X]/(X^2 + X + 1)$ let $x$ be the coset of $X$. Then $x^2 = -x - 1$. For instance

$$2x^2 + 5x + 4 = -2x - 2 + 5x + 4 = 3x + 2 .$$
:::

::drills normal

## Is it a field?

A *field* is a commutative ring with $1 \ne 0$ in which every element except $0$ has an inverse. The real numbers are one. Is this still so after $x$ has been added?

:::pause
In $\mathbb{R}[X]/(X^2 + 1)$, find the inverse of $1 + x$. Then find the inverse of $a + bx$, if $a$ and $b$ are not both $0$.
+++
We have $(1 + x)(1 - x) = 1 - x^2 = 2$. So the inverse is $\frac12(1 - x)$.

In the same way $(a + bx)(a - bx) = a^2 + b^2$. This is a positive real number, so the inverse is $\frac{a - bx}{a^2 + b^2}$.
:::

So we have made a field. If you know the complex numbers, you see that you have computed with them all the time, with $x$ in the place of $i$.

It does not always go so well. Set $X^2 - 1$ equal to zero in $\mathbb{R}[X]$. Then $(x - 1)(x + 1) = 0$, although neither factor is $0$, by the normal form. In a field this is impossible. The reason is that $X^2 - 1$ is a product of polynomials of smaller degree. It is the same for every such product $f = gh$: the cosets of $g$ and $h$ are not $0$, but their product is.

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

Why can $1$ be written in this way? Look at all combinations $up + vf$. They form an ideal of $F[X]$. If $p$ and $f$ are not both $0$, take in it a polynomial $d \ne 0$ of least degree. If one divides any member of the ideal by $d$, the remainder lies in the ideal too. It cannot be a polynomial other than $0$ of smaller degree, so it is $0$. So $d$ divides $p$ and $f$. If they have only constant common factors, $d$ is a constant, and a multiple of it is $1$. The other way round, a common factor of $p$ and $f$ divides $up + vf = 1$, and so it is constant.

:::atom ring.splitting.quotient | A field with a root
Let $F$ be a field and $f$ an irreducible polynomial over $F$. Then $E = F[X]/(f)$ is a field. Sending each $c$ in $F$ to its coset places a copy of $F$ in $E$, since a constant other than $0$ is no multiple of $f$. The coset $x$ of $X$ is a root of $f$: if one puts $x$ into any polynomial $p$, one gets the coset of $p$, and the coset of $f$ is $0$.
:::

The last part looks like a trick with words, but this is all there is to it. The coset of $X$ is a root of $f$ because we have divided by $f$.

In practice $u$ and $v$ are found by dividing with remainder until a constant other than $0$ is left, as in Euclid's algorithm for integers.

:::pause
The polynomial $X^3 - 2$ is irreducible over $\mathbb{Q}$: otherwise it would have a factor of degree one, and $2$ would have a rational cube root $\frac{m}{n}$ in lowest terms. But $m^3 = 2n^3$ makes $m$ even, then $8$ divides $2n^3$, and $n$ is even too. Find the inverse of $1 + x$ in $\mathbb{Q}[X]/(X^3 - 2)$.
+++
Divide $X^3 - 2$ by $X + 1$. This gives $X^3 - 2 = (X + 1)(X^2 - X + 1) - 3$. In the quotient the left side is $0$. So $(x + 1)(x^2 - x + 1) = 3$, and the inverse is $\frac13(x^2 - x + 1)$.
:::

If the first remainder is not constant, go on. For $x^2 + 1$ in the same ring, $X^3 - 2 = X(X^2 + 1) - (X + 2)$ gives $x + 2 = x(x^2 + 1)$. Then $X^2 + 1 = (X - 2)(X + 2) + 5$ gives

$$5 = (x^2 + 1) - (x - 2)(x + 2) = (x^2 + 1)\bigl(1 - (x - 2)x\bigr) .$$

So the inverse of $x^2 + 1$ is $\frac15(1 + 2x - x^2)$.

The integers are not a field, and the quotient $\mathbb{Z}[X]/(X^2 + X + 1)$ is not a field either. In it $2$ has no inverse, for $2(a + bx)$ is $2a + 2bx$, and this is never $1$.

With $\mathbb{Z}/2$ in the place of $\mathbb{Z}$ the same equation gives a field.

:::atom ring.quotient.binary | Four elements
Over $\mathbb{Z}/2$ divide by $X^2 + X + 1$. The quotient has the four elements $0$, $1$, $x$ and $x + 1$, and $x^2 = x + 1$, since $-1 = 1$.
:::

Here $x(x + 1) = x^2 + x = 1$. So [each element except $0$ has an inverse][^table].

::live ring-quotient/own-root

[^table]: ![four]
  Products of the elements other than $0$. In the shaded places the product is $1$.

::drills field

## Any polynomial

Let $p$ be any polynomial over a field $F$ that is not constant. Can we always find a field in which it has a root?

:::pause
If $p$ is irreducible, we are done. What do you do if it is not?
+++
Take an irreducible factor $f$ of $p$. There is one: if $p$ is not irreducible itself, it is a product of polynomials of smaller degree, and one can go on with one of them that is not constant, until no factor can be split. A root of $f$ is a root of $p$.
:::

Strictly speaking, $F[X]/(f)$ does not contain $F$ but a copy of $F$. Put the elements of $F$ in the place of their copies, and you have a field that contains $F$ itself.

:::atom ring.splitting.root | There is always a root somewhere
Let $F$ be a field and $p$ a polynomial over $F$ of positive degree. There is a field $L$ that contains $F$, with the same arithmetic on $F$, in which $p$ has a root.
:::

Once there is a root $a$, one can split off a factor. Divide $p$ by $T - a$, where we now write $T$ for the variable. The remainder is a constant, and if one puts in $a$, it turns out to be $p(a) = 0$.

:::atom ring.splitting.circle | Both roots at once
In $E = \mathbb{R}[X]/(X^2 + 1)$ let $a$ be the coset of $X$. Then $a^2 = -1$. Over $E$ the polynomial falls apart:

$$T^2 + 1 = (T - a)(T + a) .$$
:::

So $-a$ is a root as well. We asked for one root, and now there are two.

:::recall guess
We have a normal form, and over a field division is possible if the polynomial is irreducible. Which of the two did you foresee?
:::

::drills roots

## Which root is it?

We have made two square roots of $-1$. Which of them is $i$, and which is $-i$? Can one tell them apart at all?

Let $L$ be a field that contains $F$, and let $a$ in $L$ be a root of an irreducible polynomial $f$ over $F$. Put $a$ into all polynomials over $F$. This is a ring map $F[X] \to L$, since the coefficients lie in $L$ too.

:::pause
Show that its kernel is $(f)$.
+++
Suppose that $p(a) = 0$ and that $p$ is not a multiple of $f$. Then $up + vf = 1$ for some polynomials $u$ and $v$. Put in $a$. The left side is $0$ and the right side is $1$. This is impossible in a field.

So only multiples of $f$ go to zero. And all of them do, since $f(a) = 0$.
:::

Therefore $F[X]/(f)$ is isomorphic to the set of all values $p(a)$. This set is a field that contains $F$ and $a$, and it is written $F(a)$. The isomorphism sends $x$ to $a$ and leaves $F$ as it is.

:::atom ring.maps.shifted-evaluation | A root that we already know
Let $w = i\sqrt5$, so that $w^2 = -5$. The number $1 + w$ is a root of $X^2 - 2X + 6$, which is irreducible over $\mathbb{Q}$. The map $p \mapsto p(1 + w)$ gives an isomorphism from $\mathbb{Q}[X]/(X^2 - 2X + 6)$ to $\mathbb{Q}(w)$.
:::

Here $\mathbb{Q}(1 + w)$ is the same as $\mathbb{Q}(w)$, since $1$ is rational. And the polynomial is irreducible because it is $(X - 1)^2 + 5$. It has no rational root, and a product of two rational factors of degree one would have at least one.

:::aloud
$F(a)$ | F adjoin a
:::

If $b$ is another root of the same $f$, the field $F(b)$ is isomorphic to [the same quotient][^roots]. So $F(a)$ and $F(b)$ are isomorphic, by a map that sends $a$ to $b$ and leaves $F$ as it is. Every equation with coefficients in $F$ that holds for $a$ holds for $b$ too.

[^roots]: ![roots]
  Go up from $F(a)$, against the arrow, and then down to $F(b)$. This sends $a$ to $b$, and it is the faint arrow.

So there is no answer to the question about $i$ and $-i$. Exchange them everywhere, that is, send $s + ti$ to $s - ti$ for all real $s$ and $t$. All sums and products are respected, and the real numbers stay where they are. No equation with real coefficients notices the difference.

::live ring-quotient/own-root show=roots

This can be surprising. The polynomial $X^3 - 2$ has [three complex roots][^cube]. One is the real number $\sqrt[3]{2}$, and the others are not real. Still, if $a$ is the real root and $b$ another one, the fields $\mathbb{Q}(a)$ and $\mathbb{Q}(b)$ have the same arithmetic.

[^cube]: ![cube]
  The three cube roots of $2$ in the plane, on the circle with radius $\sqrt[3]{2}$. Only the dark one is real. By computing with rational coefficients one cannot tell them apart.

::drills same

## What to take with you

- If you want an object with a certain property and have none, begin with one of which nothing is required, as $X$ in $F[X]$, and impose the property.
- After imposing, ask two things. Has everything collapsed? And what is a normal form for what is left?
- Let $F$ be a field. If $f$ is irreducible, every element of $F[X]/(f)$ except $0$ has an inverse. To find that of the coset of $p$, divide with remainder, beginning with $f$ and $p$, until you reach a constant that is not $0$. For any other $f$ this works if $p$ and $f$ have only constant common factors.
- That something is a root, or an inverse, is a statement about equations. Two roots of the same irreducible polynomial over $F$ cannot be told apart by equations with coefficients in $F$.

:::write whole-proof proof | A field with a root, from memory
Let $F$ be a field and $f$ an irreducible polynomial over $F$. Prove that $F[X]/(f)$ is a field, and that the coset of $X$ is a root of $f$ in it. You may use division with remainder.
+++ hint
Let $p$ be no multiple of $f$. Look at all $up + vf$, and take one of least degree among those that are not $0$.
+++
The quotient is a commutative ring. It is not the zero ring, because $1$ is no multiple of $f$: multiples of $f$ are $0$ or have at least the degree of $f$, and $f$ is not constant.

Take an element other than $0$, the coset of a polynomial $p$ that is no multiple of $f$. The polynomials $up + vf$ form an ideal of $F[X]$. Let $d$ be one of least degree among those that are not $0$. Divide a member of the ideal by $d$. The remainder lies in the ideal and has smaller degree than $d$ or is $0$, so it is $0$. So $d$ divides all members, and among them $p$ and $f$.

Since $f$ is irreducible, a factor of $f$ is a constant or a constant times $f$. If $d$ were a constant times $f$, then $f$ would divide $p$. So $d$ is a constant other than $0$, and dividing by it we get $up + vf = 1$ for some $u$ and $v$. In the quotient this says that the coset of $u$ is the inverse of the coset of $p$.

Let $x$ be the coset of $X$. Sums and products of cosets are the cosets of the sums and products. So if one puts $x$ into $f$, one gets the coset of $f$, and this is $0$.
:::

## Problems

In the first problem the variable is written $x$, and the remainders $ax + b$.

::problem x.ring.quotient.complex

::problem x.ring.maps.quadratic-field
