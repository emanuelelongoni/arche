---
id: fld.embeddings.one-root
status: draft
reading:
  - id: dev.fld.embeddings.count.consistent-choices
    says: The same choice made step by step, and why the numbers of choices need not multiply.
  - id: dev.fld.embeddings.splitting-unique.no-preferred-root
    says: Why nothing distinguishes one square root of minus one from the other.
  - id: dev.fld.symmetry.relations.which-permutations
    says: Which exchanges of roots come from a map of the whole field.
says: |-
  Let $K(a)$ be a field generated over $K$ by one element $a$ that is algebraic over $K$. Let $m$ be the minimal polynomial of $a$, and let $\Omega$ be a
  field that contains $K$.

  To each homomorphism $\tau : K(a) \to \Omega$ that leaves the elements of $K$ in their place belongs a root of $m$ in $\Omega$, namely $\tau(a)$.
  *Every* root of $m$ in $\Omega$ belongs to exactly one $\tau$.

  So there are as many of these homomorphisms as $m$ has different roots in $\Omega$, and at most $[K(a) : K]$.
needs: 'A *homomorphism* of fields respects sums and products and sends $1$ to $1$. It sends different elements to different elements, and is therefore
  also called an *embedding*. The
  [minimal polynomial](/atom/fld.extensions.minimal-polynomial) $m$ of $a$ over $K$ divides each polynomial over $K$ that vanishes at $a$, and every element of $K(a)$ is $f(a)$
  for some polynomial $f$ over $K$. The degree of $m$ is $[K(a):K]$, and a polynomial of degree $n$ has at most $n$ roots in a field.'
techniques:
  - name: Follow the generator
    says: 'To know a homomorphism from $K(a)$ that leaves $K$ in its place, ask only where $a$ goes. To build one, choose a root of the
      minimal polynomial. Nothing else has to be checked.'
  - name: Exchange the root
    says: 'If an equation with coefficients in $K$ is true for $a$, it is true for each other root of the minimal polynomial. So from one
      calculation one gets several.'
  - name: Look for a root that is missing
    says: 'To show that $K(a)$ is not a copy of a subfield of $\Omega$ over $K$, show that $m$ has no root in $\Omega$.'
neighbours:
  same:
    items:
      - name: Homomorphisms from the ring of polynomials
        says: 'For each element $b$ of $\Omega$ there is one homomorphism from $K[X]$ to $\Omega$ that leaves $K$ in its place and sends $X$ to $b$,
          namely $f \mapsto f(b)$. It makes sense on $K(a)$ exactly when it sends
          $m$ to $0$.'
  stronger:
    items:
      - atom: fld.embeddings.count
        name: Several generators
        says: 'For a finite extension $L$ of $K$ there are at most $[L:K]$ homomorphisms that leave $K$ in its place, chosen one generator after the other.'
      - atom: fld.embeddings.extend
        name: When there is at least one
        says: 'If the polynomials of the generators fall into factors of degree $1$ over $\Omega$, there is always a next choice.'
  elsewhere:
    items:
      - atom: grp.free.universal-property
        name: Maps out of a group with generators
        how: only alike
        says: 'A homomorphism is known by the images of the generators, and if there are no equations between the generators, the images are free. Here
          there is one generator, and one equation that its image has to satisfy, $m(a) = 0$.'
  confused:
    items:
      - atom: fld.embeddings.false-count
        name: As many as the degree
        says: 'Only if $m$ has as many different roots in $\Omega$ as its degree says. Some may be missing in $\Omega$. In characteristic $p$ several may
          coincide.'
      - name: A homomorphism respects the order
        says: 'False. $\sqrt2 \mapsto -\sqrt2$ sends a positive number to a negative one. Equations with coefficients in $K$ are kept, and “positive” is not an equation.'
  next:
    items:
      - atom: fld.embeddings.separable
        name: Separable elements
        says: 'Those whose minimal polynomial has no repeated roots.'
      - atom: fld.embeddings.normal
        name: Normal extensions
        says: 'When in every $\Omega$ all choices lead to the same subfield.'
      - atom: fld.symmetry.torsor
        name: Galois extensions
        says: 'When there are, in a field $\Omega$ that is large enough, as many choices as the degree says, and the symmetries of the field lead from each
          to each.'
---

## A calculator with a wrong sign

A calculator keeps the numbers $p + q\sqrt2$, with rational $p$ and $q$, as pairs $(p, q)$. It adds them place by place. It multiplies by the rule

$$(p, q) \cdot (r, s) = (pr + 2qs, \; ps + qr) .$$

Only at the end it shows a decimal number. For that it has to know what $(0, 1)$ is, and there somebody has typed $-1.41421\dots$ in place of $1.41421\dots$ When will it be noticed?

Not from the sums and products. The pair $(0, 1) \cdot (0, 1)$ is $(2, 0)$, and the square of $-1.41421\dots$ is $2$ as well. The rule for multiplication uses only that the square of the new number is $2$. Whatever one calculates with sums, products and quotients, the displayed results fit together. This calculator does not calculate wrongly. Only somebody who compares sizes will wonder that $\sqrt2$ is shown as a negative number. The calculator shows *another true picture* of the same field.

How many such pictures are there? For $(0, 1)$ one may type any number whose square is $2$. There are two.

Now take a calculator for the numbers $p + qa + ra^2$ with $a^3 = 2$. On a display for real numbers there is only one possibility: $a = 1.25992\dots$. On a display for complex numbers there are three.

:::note
![three-places]
*Three places for one element.* The three complex numbers with the cube $2$, on a circle around $0$. The line is the real line, and only one of them lies on it.
:::

Let $\omega = e^{2\pi i/3}$. The last column counts the homomorphisms.

| The field | over | into | the roots to choose from | how many |
| --- | --- | --- | --- | --- |
| $\mathbb{Q}(\sqrt2)$ | $\mathbb{Q}$ | $\mathbb{R}$ | $\sqrt2, -\sqrt2$ | $2$ |
| $\mathbb{Q}(\sqrt[3]2)$ | $\mathbb{Q}$ | $\mathbb{R}$ | $\sqrt[3]2$ | $1$ |
| $\mathbb{Q}(\sqrt[3]2)$ | $\mathbb{Q}$ | $\mathbb{C}$ | $\sqrt[3]2, \; \omega\sqrt[3]2, \; \omega^2\sqrt[3]2$ | $3$ |
| $\mathbb{Q}(\sqrt2)$ | $\mathbb{Q}$ | $\mathbb{Q}(\sqrt3)$ | none | $0$ |
| $\mathbb{C} = \mathbb{R}(i)$ | $\mathbb{R}$ | $\mathbb{C}$ | $i, -i$ | $2$ |
| a field with $4$ elements | $\mathbb{F}_2$ | itself | the two roots of $X^2 + X + 1$ | $2$ |

::drills count

## Why nothing else has to be checked

:::claim one-root | The value at the generator decides everything
Let $a$ be algebraic over $K$ with the minimal polynomial $m$, and let $\Omega$ be a field that contains $K$. Then $\tau \mapsto \tau(a)$ is a bijection from the homomorphisms $K(a) \to \Omega$ that leave each element of $K$ in its place to the roots of $m$ in $\Omega$.
+++
*It is a root.* $\tau$ respects sums and products and leaves the coefficients in their place. So $\tau(f(a)) = f(\tau(a))$ for each polynomial $f$ over $K$. For $f = m$ this gives $m(\tau(a)) = 0$.

*The value decides.* Every element of $K(a)$ is $f(a)$ for some $f$, and $\tau(f(a)) = f(\tau(a))$. So whoever knows $\tau(a)$ knows $\tau$.

*Every root is good.* Let $m(b) = 0$. We want to put $\tau(f(a)) = f(b)$. But an element can be written as $f(a)$ in many ways. Suppose that $f(a) = g(a)$. Then $f - g$ vanishes at $a$, so it is a multiple of $m$, and it vanishes at $b$ too. So $f(b) = g(b)$, and the rule makes sense. It respects sums, products and $1$, and leaves $K$ as it is.
:::

:::note
*The one place with content.* All depends on this: that $f(a) = g(a)$ implies $f(b) = g(b)$. An element that satisfies *more* equations than $b$ cannot be sent to $b$.
:::

The third part is where the *minimal* polynomial is needed. Take $a = \omega$. It is a root of $X^3 - 1$, and so is $1$. But there is no homomorphism with $\omega \mapsto 1$. For $\omega$ also satisfies $\omega^2 + \omega + 1 = 0$, and $1$ does not.

:::pause
What are the homomorphisms from the field $\mathbb{Q}(\sqrt[3]2)$ to itself?
+++
They send $1$ to $1$, so they leave each rational number in its place. The element $\sqrt[3]2$ goes to a root of $X^3 - 2$ in $\mathbb{Q}(\sqrt[3]2)$. This field consists of real numbers, so there is only one root. So there is only one homomorphism, and it changes nothing. The field has degree $3$ and no symmetry but the identity.
:::

## What it gives

Every polynomial equation with rational coefficients that is true for $1 + \sqrt2$ is true for $1 - \sqrt2$. If $(1 + \sqrt2)^{10} = p + q\sqrt2$ with rational $p$ and $q$, then $(1 - \sqrt2)^{10} = p - q\sqrt2$, without a new calculation. This has a curious consequence.

:::claim nearly-whole | Powers that are nearly whole numbers
For each $n \ge 0$ the number $(1 + \sqrt2)^n + (1 - \sqrt2)^n$ is an integer. For $n \ge 1$ it is the integer nearest to $(1 + \sqrt2)^n$.
+++
Multiply out: $(1 + \sqrt2)^n = p + q\sqrt2$ with integers $p$ and $q$. Exchange the root: $(1 - \sqrt2)^n = p - q\sqrt2$. The sum is $2p$.

As $|1 - \sqrt2| < \tfrac12$, the second power is smaller than $\tfrac12$ in absolute value for $n \ge 1$. So the first power differs from the integer $2p$ by less than $\tfrac12$.
:::

For $n = 10$ the integer is $6726$, and $(1 + \sqrt2)^{10} = 6725.99985\dots$

::drills exchange

## Change what is around

:::write tower line
How many homomorphisms from $\mathbb{Q}(\sqrt[4]2)$ to $\mathbb{R}$ send $\sqrt2$ to $-\sqrt2$?
:::

One can also start from a homomorphism that does *not* leave $K$ in its place. Then the coefficients of $m$ have to be carried along.

:::claim carried | When the lower field moves too
Let $\sigma : K \to \Omega$ be a homomorphism of fields, and let $m^\sigma$ be the polynomial that arises from $m$ by applying $\sigma$ to each coefficient. Then the homomorphisms $\tau : K(a) \to \Omega$ that agree with $\sigma$ on $K$ correspond to the roots of $m^\sigma$ in $\Omega$, by $\tau \mapsto \tau(a)$.
+++
The proof is the same, with $\tau(f(a)) = f^\sigma(\tau(a))$ in place of $\tau(f(a)) = f(\tau(a))$. If $f - g = mh$, then $f^\sigma - g^\sigma = m^\sigma h^\sigma$.
:::

For example, let $K = \mathbb{Q}(\sqrt2)$ and $a = \sqrt[4]2$. Over $K$ its minimal polynomial is $X^2 - \sqrt2$. Let $\Omega = \mathbb{R}$. If $\sigma$ leaves $\sqrt2$ as it is, there are two real roots to choose from. If $\sigma$ sends $\sqrt2$ to $-\sqrt2$, the polynomial becomes $X^2 + \sqrt2$, and this has no real root. So the first choice may lead to a dead end. For $\Omega = \mathbb{C}$ this does not happen: both polynomials have two roots.

| What if … | What one gets |
| --- | --- |
| $a$ is algebraic, and one takes a longer polynomial that vanishes at $a$ | Every $\tau(a)$ is a root of it. But a root of it need not be a $\tau(a)$. |
| $a$ satisfies no equation over $K$ | Then $a$ can be sent to any element of $\Omega$ that satisfies none either, and to no other. |
| $\tau$ need not leave $K$ in its place | One first chooses what happens to $K$, and then a root of the carried polynomial. |
| $m$ has repeated roots | They count once. In characteristic $p$ it can happen that there is a single homomorphism, though the degree is $p$. |

::drills change

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write not-isomorphic proof | Two fields of the same degree
Show that the fields $\mathbb{Q}(\sqrt2)$ and $\mathbb{Q}(\sqrt3)$ are not isomorphic, although they have the same degree over $\mathbb{Q}$ and are isomorphic as vector spaces.
+++ hint
Where would $\sqrt2$ go?
+++
An isomorphism sends $1$ to $1$ and so leaves every rational number in its place. So it would send $\sqrt2$ to a number $x + y\sqrt3$ with rational $x, y$ and $(x + y\sqrt3)^2 = 2$. Then $x^2 + 3y^2 = 2$ and $2xy = 0$, since $1$ and $\sqrt3$ are independent over $\mathbb{Q}$. If $y = 0$, then $x^2 = 2$. If $x = 0$, then $3y^2 = 2$, so $(3y)^2 = 6$. Neither $2$ nor $6$ is the square of a rational number.
:::

For the next problem: an extension is [normal](/atom/fld.embeddings.normal) if every irreducible polynomial over the lower field that has a root in the upper one falls into factors of degree $1$ there. The [normal closure](/atom/fld.embeddings.normal-closure) is the smallest larger field that is normal.

::problem x.fld.embeddings.fourth-root
