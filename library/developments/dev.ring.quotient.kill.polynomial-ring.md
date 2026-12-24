---
id: dev.ring.quotient.kill.polynomial-ring
title: What is a polynomial ring for?
status: draft
commission: polynomial-ring in docs/proposals/levels/designs/kill.yaml
purpose: >-
  For a reader who knows ring maps and has computed with polynomials: why a polynomial is more than a function, what
  the ring maps out of a polynomial ring are, how one changes coefficients, and how polynomials describe the subring
  that some elements generate.
assumes:
  - {atom: ring.commutative, capability: apply}
  - {atom: ring.forced.map, capability: apply}
  - {atom: ring.forced.image, capability: state}
---

Compute with even and odd, that is, in $\mathbb{Z}/2$. There $0^2 + 0 = 0$ and $1^2 + 1 = 0$. So the polynomial $X^2 + X$ has the value $0$ wherever we look. Is it zero?

There is [a field with four elements][^four] that contains $\mathbb{Z}/2$. Besides $0$ and $1$ it has an element $a$ with $a^2 = a + 1$, and the element $a + 1$. In it, $a^2 + a = 1$. So the same polynomial has a value that is not $0$. It was not zero, and only in $\mathbb{Z}/2$ one could not see it.

[^four]: ![four]
  The values of $X^2$ and of $X^2 + X$ at the four elements. At the shaded places, in $\mathbb{Z}/2$, the second is $0$.

If a polynomial is not known from its values, what is it? And why does one want it to be this?

## A list of coefficients

There are two ways to say what a polynomial with coefficients in a ring $R$ is. One could say that it is a function from $R$ to $R$ that is given by such a formula. Then $X^2 + X$ and $0$ would be the same polynomial over $\mathbb{Z}/2$. Or one could say that it is the formula itself: a finite list of coefficients. Then they are different.

:::pause
Let $R$ be a commutative ring with finitely many elements $r_1, \dots, r_n$, and $1 \ne 0$. Find a formula that has the value $0$ at each of them, and whose coefficients are not all $0$.
+++
Take $(X - r_1)(X - r_2) \cdots (X - r_n)$. At $r_i$ one factor is $0$. But the coefficient of $X^n$ is $1$.

So over a finite ring there are always different formulas for the same function. For $\mathbb{Z}/2$ this is $X(X - 1)$, and that is $X^2 + X$, since $-1 = 1$.
:::

We choose the second way. Two polynomials are equal if they have the same coefficients. The sum adds coefficients, and the product is found by multiplying out and collecting: if $p$ has the coefficients $p_i$ and $q$ the coefficients $q_j$, the coefficient of $X^n$ in $pq$ is the sum of all $p_iq_j$ with $i + j = n$. All rings in this section are commutative.

:::atom ring.seq.variables | The polynomial ring
Let $R$ be a commutative ring. The polynomials in $X$ with coefficients in $R$ form a commutative ring $R[X]$. The same is true of the polynomials $R[X_1, \dots, X_n]$ in several variables, or in infinitely many, where each polynomial uses only finitely many of them.
:::

With this choice we have lost something: a polynomial is no function. We can get it back. Write $p(a)$ for the element that one gets if $a$ is put in the place of $X$.

:::atom ring.poly.evaluation | Putting in a value
Let $R$ be commutative and $a$ an element of $R$. The rule $p \mapsto p(a)$ is a ring map from $R[X]$ to $R$. It leaves the constants as they are and sends $X$ to $a$. For several variables one puts in an element of $R$ for each.
:::

That it respects products uses that $R$ is commutative: multiplying out, one must turn $p_ia^iq_ja^j$ into $p_iq_ja^{i+j}$. So a polynomial has values, and to compute with polynomials first and then to put in $a$ is the same as the other way round. What have we gained by not making it a function?

## A free choice

In our example the coefficients lay in $\mathbb{Z}/2$, and we put in an element of a larger ring. Let us allow this in general. We have a ring map $\sigma \colon R \to S$ between commutative rings, and an element $s$ of $S$. To put $s$ into a polynomial over $R$, first send its coefficients to $S$.

:::atom ring.poly.induced | Changing the coefficients
Let $\sigma \colon R \to S$ be a ring map. Apply $\sigma$ to each coefficient of a polynomial. This is a ring map from $R[X]$ to $S[X]$ that sends $X$ to $X$.
:::

:::pause
Why does it respect products? Compare the coefficient of $X^n$ on both sides.
+++
In $pq$ it is the sum of the $p_iq_j$ with $i + j = n$. Since $\sigma$ respects sums and products, it goes to the sum of the $\sigma(p_i)\sigma(q_j)$. This is the coefficient of $X^n$ in the product of the two new polynomials.
:::

Even this step by itself is useful. Has $X^2 + X + 1$ an integer root? Modulo $2$ its values are $0 + 0 + 1 = 1$ and $1 + 1 + 1 = 1$. An integer root would give a root modulo $2$. So there is none.

Now do both steps, first $\sigma$ on the coefficients and then $s$ for $X$. The result is a ring map

$$R[X] \to S, \qquad \sum r_i X^i \mapsto \sum \sigma(r_i)\,s^i .$$

:::pause
Is there [another ring map][^choice] from $R[X]$ to $S$ that does the same as $\sigma$ on constants, and also sends $X$ to $s$?
+++
No. It respects products, so it sends $X^i$ to $s^i$ and $r_iX^i$ to $\sigma(r_i)s^i$. It respects sums. So its value at every polynomial is the one above.
:::

[^choice]: ![choice]
  Upright: each element of $R$ is a constant polynomial. Given are $\sigma$ and an element $s$ of $S$. The slanted map is then determined.

*So a ring map from $R[X]$ to $S$ is the same as two things that can be chosen independently: a ring map from $R$ to $S$, and an element of $S$.*

This is what the polynomial ring is for. About $X$ nothing has been said, except that it commutes with the coefficients. For that reason it can become anything.

And this tells us why the formula was the right choice and not the function. If $X^2 + X$ were zero over $\mathbb{Z}/2$, then $X$ could only be sent to elements with $s^2 + s = 0$. The element $a$ of the field with four elements would be excluded.

:::pause
How many ring maps are there from $\mathbb{Z}[X]$ to $\mathbb{Z}/4$? How many from $\mathbb{Z}[X, Y]$?
+++
There is only one ring map from $\mathbb{Z}$ to $\mathbb{Z}/4$, since $1$ goes to $1$. For $X$ there are four choices. So there are $4$. With two variables there are $4 \cdot 4 = 16$.
:::

What if $S$ is not commutative? In $R[X]$ we have $X r = r X$ for each coefficient $r$. So $s\,\sigma(r) = \sigma(r)\,s$ is needed for each $r$. If this holds, all goes through as before. For example, one may put a square matrix with integer entries into a polynomial with integer coefficients, for it commutes with all integer multiples of the identity matrix.

## What some elements generate

Take the number $\frac12$. Which numbers must a subring of $\mathbb{Q}$ contain, if it contains $\frac12$? Its powers, and $1$, and all sums and differences of these.

:::atom ring.maps.generated-values | From below
Let $M$ be a set of elements of a ring $S$. The sums and differences of products of elements of $M$, where a product may have any number of factors and the product without factors is $1$, are the elements of the subring *generated by* $M$.
:::

:::atom ring.maps.generated-subring-least | The smallest one
The subring generated by $M$ contains $M$, and it is contained in every subring of $S$ that contains $M$.
:::

If $M$ has the single element $s$, these are the values $p(s)$ of all polynomials $p$ with integer coefficients. In other words, they are the image of the map $\mathbb{Z}[X] \to S$ that sends $X$ to $s$. This image is written $\mathbb{Z}[s]$.

:::pause
Describe $\mathbb{Z}[\frac12]$ in $\mathbb{Q}$, and $\mathbb{Z}[i]$ in $\mathbb{C}$.
+++
The value $c_0 + c_1\frac12 + \dots + c_n\frac{1}{2^n}$ is an integer divided by $2^n$. And each $\frac{m}{2^n}$ is the value of $mX^n$. So $\mathbb{Z}[\frac12]$ consists of the fractions whose denominator is a power of $2$.

Since $i^2 = -1$, all higher powers of $i$ are $\pm 1$ or $\pm i$. So $\mathbb{Z}[i]$ consists of the numbers $a + bi$ with integers $a$ and $b$.
:::

The same polynomial ring stands above both. It knows nothing of $2 \cdot \frac12 = 1$ or of $i^2 = -1$. These equations say that $2X - 1$ goes to zero in the first case, and $X^2 + 1$ in the second. Dividing $\mathbb{Z}[X]$ by the kernel gives a copy of the image. So every ring generated by one element is $\mathbb{Z}[X]$ with some of its elements set equal to $0$.

This can also be read as a plan. If you want an element with a certain property, and you have none, begin with $X$, of which nothing is required. Then impose the equation that you want.

## What to take with you

- Ask of a construction not only what it is made of, but which maps leave it. For $R[X]$, once it is settled where $R$ goes, this is a free choice of one element, if the rings are commutative. Otherwise the element must commute with the image of $R$.
- To define a ring map on polynomials, say where the coefficients go and where $X$ goes. There is nothing to test, if the rings are commutative.
- If two definitions seem equally good, look for a case in which they differ, and see which one still does what you want.
- To show that an equation has no integer solution, look at it modulo a small number.

## Problems

::problem x.ring.maps.integer-subrings

::problem x.ring.maps.adjoining
