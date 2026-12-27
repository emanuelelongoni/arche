---
id: dev.ring.content.inheritance.two-kinds
title: Why does unique factorisation survive one more variable?
status: draft
commission: the reading "why-unique-factorisation-pass-polynomials" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.content.inheritance.two-kinds/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Let $\mathbb{Z}[X]$ be the ring of all polynomials with integer coefficients. In it $2$ and $X$ have nothing in common: only $1$ and $-1$ divide both of them.

:::aloud
$\mathbb{Z}[X]$ | Z X
:::

For two integers without a common divisor other than $\pm1$, such as $5$ and $7$, one can always write $1$ as a combination, $1 = 3 \cdot 5 - 2 \cdot 7$. Here this is impossible. In $2f + Xg$, with $f$ and $g$ in $\mathbb{Z}[X]$, the constant coefficient is $2f(0)$, an even number. It is never $1$.

But the combination that gives $1$ was the heart of [the proof that integers factor in only one way][^pid]. So this proof fails for polynomials with integer coefficients.

[^pid]: [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves)

:::write guess line
And yet the theorem remains true: a polynomial with integer coefficients factors in only one way, up to the order and the signs of the factors. Where would you look for another proof? One line.
:::

## Two places to factor

We use one example all the time:

$$6X^2 + 30X + 36 = 2 \cdot 3 \cdot (X + 2)(X + 3) .$$

For polynomials with *rational* coefficients everything is fine. There one can divide by any polynomial $g \ne 0$ with a remainder that is $0$ or has smaller degree than $g$. So every ideal has one generator, and factorisation is unique. This works over every [field][^field].

[^field]: A commutative ring with $1 \ne 0$ in which one can divide by everything except $0$. For the division with remainder one has to divide by the leading coefficient.

:::pause
Try to divide $X$ by $2$ with remainder in $\mathbb{Z}[X]$. What goes wrong? And what happens to the factors $2$ and $3$ of our example, if one admits rational coefficients?
+++
In $X = 2q + r$ the remainder should have a smaller degree than the constant $2$, so it should be $0$. But $X = 2q$ has no solution with integer coefficients. The leading coefficient $2$ has no inverse.

With rational coefficients $2$ and $3$ do have inverses. They are units, and no longer factors. Over the rational numbers the example has only two irreducible factors, $X + 2$ and $X + 3$.
:::

:::atom ring.poly.integer-failure | An ideal with two generators
In $\mathbb{Z}[X]$ the ideal of all $2f + Xg$ consists of the polynomials with even constant coefficient. It does not consist of the multiples of a single polynomial.
:::

A generator would divide $2$ and $X$, so it would be $\pm1$. But $1$ is not in this ideal.

So in $\mathbb{Z}[X]$ one cannot divide with remainder by every polynomial. And the polynomials with rational coefficients, which we call $\mathbb{Q}[X]$, forget the prime numbers. We shall need both rings.

:::aloud
$\mathbb{Q}[X]$ | Q X
:::

## Two kinds of irreducible elements

Recall that a polynomial with integer coefficients is *primitive* if no prime number divides all its coefficients. We need [two facts][^gauss] about such polynomials.

[^gauss]: [Can fractions help to factor an integer polynomial?](/read/dev.ring.content.descend.hidden-six)

- *Gauss's lemma.* If a prime number divides all coefficients of $gh$, where $g$ and $h$ have integer coefficients, it divides all coefficients of $g$ or all of $h$.
- *Fractions do not hide.* If $f$ is primitive and $g = fk$, where $g$ has integer and $k$ rational coefficients, then $k$ has integer coefficients.

:::pause
Which elements of $\mathbb{Z}[X]$ are [irreducible][^irr]? Look first at the constants, and then at polynomials of positive degree. When can such a polynomial not be split?
+++
A constant other than $0$ can be split only into constants. So the irreducible constants are the prime numbers and their negatives.

A polynomial of positive degree must be primitive, because otherwise a prime number can be taken out. And it must not be a product of two polynomials of smaller degree. For a primitive polynomial it makes no difference whether we admit rational coefficients here: multiply one factor by a rational number so that it becomes primitive, and divide the other by it. By the second fact the other then has integer coefficients. This is also enough: if a constant is a factor of a primitive polynomial, it divides all coefficients, so it is $\pm1$.
:::

[^irr]: *Irreducible* means: neither $0$ nor a unit, and not a product of two nonunits. The units of $\mathbb{Z}[X]$ are $1$ and $-1$.

:::atom ring.content.criterion | Which polynomials cannot be split
A polynomial of positive degree with integer coefficients is irreducible in $\mathbb{Z}[X]$ if and only if it is primitive and irreducible in $\mathbb{Q}[X]$.
:::

So there are two kinds of irreducible elements: up to sign they are the prime numbers, and the primitive polynomials of positive degree that cannot be split over the rational numbers. [One can draw them][^lines].

[^lines]: ![lines]
  Each vertical line is a prime number $p$, and the points on it are the remainders modulo $p$. Each curve is a polynomial. The remainder $0$ is at the bottom. The curve meets the line $p$ at its zeros modulo $p$, if there are any. Only the points on the lines count: between them a curve has no meaning. The line $2$ and the curve $X$ meet, though they have no common factor.

Our example $6X^2 + 30X + 36$ consists of the lines $2$ and $3$ and the curves $X + 2$ and $X + 3$.

::drills kinds

::live ring-content/own-lines

## Both kinds are prime

If irreducible elements are [prime][^prime], factorisation is unique. So let us test both kinds. The boxes speak of any integral domain $R$ with unique factorisation. We prove them for $\mathbb{Z}$, and see afterwards what has to be changed.

[^prime]: An element that is neither $0$ nor a unit is *prime* if it divides a product only when it divides one of the factors. That this is enough was shown [on the page about one generator](/read/dev.ring.factors.pid-unique.two-halves).

The first kind is Gauss's lemma. A prime number $p$ divides a polynomial exactly if it divides all its coefficients. So if $p$ divides $gh$, it divides $g$ or $h$.

:::atom ring.content.prime-constant | Prime numbers stay prime
Let $R$ be an integral domain and $r$ a prime element of $R$. Then the constant $r$ is prime in $R[X]$.
:::

:::aloud
$R[X]$ | R X
:::

For the second kind let $f$ be primitive and irreducible in $\mathbb{Q}[X]$. Let $f$ divide $gh$, where $g$ and $h$ have integer coefficients.

:::pause
Why does $f$ divide $g$ or $h$, if rational coefficients are allowed in the quotient? And why are they not needed?
+++
In $\mathbb{Q}[X]$ every ideal has one generator, so there the irreducible polynomial $f$ is prime. Hence $f$ divides $g$ or $h$ in $\mathbb{Q}[X]$, say $g = fk$ with rational coefficients in $k$. As $f$ is primitive and $g$ has integer coefficients, $k$ has integer coefficients, too.
:::

*The field does the work, and the primitive factor brings the result back.*

:::atom ring.content.prime-polynomial | Irreducible polynomials are prime
If $R$ has unique factorisation, then each irreducible element of $R[X]$ is prime.
:::

It remains to see that every polynomial $f$ is a product of irreducible ones, if it is not $0$, $1$ or $-1$. First take out the greatest number that divides all coefficients, and factor it. What remains is $\pm1$ or a primitive polynomial of positive degree. If it can be split, both factors have positive degree, and both are primitive, because a prime number that divides one factor divides the product. So the degrees become smaller, and this ends.

:::atom ring.content.inheritance | Unique factorisation passes to polynomials
If an integral domain $R$ has unique factorisation, then so has $R[X]$.
:::

:::recall guess
Compare with your guess. For which polynomials did we still use that every ideal has one generator?
:::

## And again

Where did we use that the coefficients are integers? We used that they factor in only one way, and that one can form fractions of them. Both hold for every integral domain $R$ with unique factorisation. In the place of the rational numbers there is the *field of fractions* of $R$, which consists of all fractions of elements of $R$. So the theorem holds for $R$, as the box says.

And then we can use it again. If $R$ has unique factorisation, so has $R[X]$, and so has $(R[X])[Y]$, the ring of polynomials in $Y$ whose coefficients are polynomials in $X$. These are the polynomials in two letters. In this way *polynomials in any finite number of letters, with coefficients in a field or in $\mathbb{Z}$, factor in only one way.* For a field there is nothing to factor among the constants, since all except $0$ are units.

:::pause
Let $K$ be a field. Show that $Y^2 - X^3$ is irreducible among the polynomials in $X$ and $Y$ with coefficients in $K$. *Hint:* take it as a polynomial in $Y$, with coefficients in $K[X]$. What would a root be?
+++
The leading coefficient is $1$, so the polynomial is primitive. By the criterion, for $K[X]$ in the place of $\mathbb{Z}$, it is enough to show that it cannot be split over the field of fractions of $K[X]$. It has degree $2$ in $Y$, so this would need a root $\tfrac gh$ with $g^2 = X^3h^2$. But the degree of $g^2$ is even, and the degree of $X^3h^2$ is odd.
:::

::drills letters

:::write whole-proof proof | The second kind, from memory
Let $f$ be a primitive polynomial with integer coefficients that is irreducible in $\mathbb{Q}[X]$. Prove that $f$ is prime in $\mathbb{Z}[X]$. You may use Gauss's lemma: products of primitive polynomials are primitive. And you may use that in $\mathbb{Q}[X]$ irreducible elements are prime.
+++ hint
Let $f$ divide $gh$. First divide with rational coefficients. Then write the quotient as a rational number times a primitive polynomial.
+++
$f$ has positive degree, so it is neither $0$ nor $\pm1$. Let $f$ divide $gh$ in $\mathbb{Z}[X]$. Then it does so in $\mathbb{Q}[X]$, and there $f$ is prime. So it divides one factor there, say $g = fk$ with $k$ in $\mathbb{Q}[X]$.

If $k = 0$, then $g = 0$, and $f$ divides $g$. Otherwise write $k = \tfrac mn k_0$, where $k_0$ is primitive with integer coefficients and $\tfrac mn$ is a reduced fraction with $n \ge 1$. Then $ng = m \cdot fk_0$. Let $p$ be a prime number that divides $n$. It divides all coefficients of $m \cdot fk_0$. As it does not divide $m$, it divides all coefficients of $fk_0$. But $fk_0$ is primitive by Gauss's lemma. So there is no such $p$, and $n = 1$. Hence $k = mk_0$ has integer coefficients, and $f$ divides $g$ in $\mathbb{Z}[X]$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $\mathbb{Z}[X]$ has unique factorisation, although not every ideal has one generator. So one generator for every ideal is enough for unique factorisation, but it is not necessary.
- Up to sign there are two kinds of primes in $\mathbb{Z}[X]$: the prime numbers, and the primitive polynomials of positive degree that cannot be split over the rational numbers.
- When a proof fails in a ring, one can try a larger ring where it works. Then one needs a way back. Here the primitive polynomials gave it.
- The theorem can be applied to its own result. So it holds for polynomials in any finite number of letters.
:::

## Problems

:::write determinant proof | The determinant cannot be split
Let $K$ be a field and take the entries $x_{ij}$ of an $n \times n$ matrix as $n^2$ different letters. The determinant is a polynomial in these letters.

(a) Let $n = 2$. Show that $ad - bc$ is irreducible among the polynomials in the letters $a$, $b$, $c$, $d$ with coefficients in $K$.

(b) Show that the determinant is irreducible for every $n \ge 1$.
+++ hint
The determinant contains each letter at most to the first power. So take it as a polynomial of degree $1$ in one letter. When is a polynomial $gX + h$ irreducible?
+++ hint
For (b) use induction. The coefficient of $x_{11}$ is a smaller determinant. Find a matrix where this smaller determinant is $0$ and the large one is not.
+++
Let $R$ be the ring of polynomials in all letters except one, which we call $X$. A polynomial $gX + h$ with $g, h$ in $R$ and $g \ne 0$ has degree $1$ in $X$. So in a product of two factors one has degree $0$ in $X$, that is, it lies in $R$, and it divides $g$ and $h$. So $gX + h$ is irreducible if only units divide both $g$ and $h$.

(a) Here $X = a$, $g = d$ and $h = -bc$. The letter $d$ is irreducible, so a divisor of $d$ is a unit or a unit times $d$. And $d$ does not divide $bc$, since $bc$ does not become $0$ if one puts $d = 0$.

(b) For $n = 1$ the determinant is a letter, and this is irreducible. Let $n \ge 2$. Take $X = x_{11}$. Expanding along the first row we get $gX + h$, where $g$ is the determinant of the matrix without the first row and the first column, and $h$ does not contain $X$. By induction $g$ is irreducible among the polynomials in its own letters. It remains so if there are more letters: in a product the degrees in each new letter add up to $0$, so the factors do not contain it. So it is enough that $g$ does not divide $h$. If it did, the whole determinant would be a multiple of $g$. So for every matrix with $g = 0$ it would be $0$. But take the matrix that exchanges the first two basis vectors and leaves the others where they are. Its determinant is $-1$. Without the first row and the first column it has a row of zeros, since the second row has its only $1$ in the first column. So there $g = 0$.
:::

::problem x.ring.content.line
