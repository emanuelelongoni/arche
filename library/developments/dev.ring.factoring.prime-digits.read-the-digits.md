---
id: dev.ring.factoring.prime-digits.read-the-digits
title: Can the values at a few whole numbers decide?
status: draft
commission: the reading "how-integer-polynomial-factored-by" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.prime-digits.read-the-digits/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take a prime number with at least two digits, for example $2027$. Read its digits as the coefficients of a polynomial:

$$f = 2X^3 + 0X^2 + 2X + 7 .$$

This polynomial is not a product of two polynomials with integer coefficients, except for the trivial factors $1$ and $-1$.

It is not a special property of $2027$. Take the year of your birth, if it is a prime number, or any prime number with a hundred digits. It always works.

:::write guess line
What has a prime number to do with the factors of a polynomial? One line.
:::

## Put in a number

The digits were made for the number $10$: we have $f(10) = 2027$. Suppose that $f = gh$ with integer coefficients. Put in $10$. Then

$$2027 = g(10) \cdot h(10) ,$$

and $g(10)$ and $h(10)$ are integers. As $2027$ is a prime number, one of them is $1$ or $-1$.

Are we finished?

:::pause
Test this on $X^2 - 6X + 5$. Its value at $0$ is the prime number $5$. Can it be split? What are the values of the factors at $0$?
+++
$X^2 - 6X + 5 = (X - 1)(X - 5)$. At $0$ the factors have the values $-1$ and $-5$. A factor may be $\pm1$ at one place without being the constant $\pm1$.
:::

So one prime value does not prove that a polynomial is irreducible. The value of a factor divides the value of the polynomial, and this is all that we know. There are two ways out. Either one takes more places, or one finds a reason why no factor except $1$ and $-1$ is $\pm1$ at the place $10$.

We call a polynomial with integer coefficients *irreducible* here if it is not $0$, $1$ or $-1$ and is not a product of two polynomials with integer coefficients that are both different from $\pm1$. If its degree is positive, then [fractions do not help to split it][^frac] into factors of smaller degree either.

[^frac]: [Can fractions help to factor an integer polynomial?](/read/dev.ring.content.descend.hidden-six)

## Many prime values

We begin with more places.

:::pause
Let $g$ have degree $d \ge 1$. At how many places at most can $g$ have the value $1$? At how many at most the value $1$ or $-1$?
+++
$g - 1$ has degree $d$, so it has at most [$d$ zeros][^zeros]. The same holds for $g + 1$. So together there are at most $2d$ places.
:::

[^zeros]: [Do its values determine a polynomial?](/read/dev.ring.free.values.do-values-decide)

Now let $f = gh$ have degree $n$, where neither factor is $\pm1$. Where $\lvert f(m) \rvert$ is a prime number, $g(m)$ or $h(m)$ is $\pm1$. If a factor is constant, it never has the value $\pm1$. So this happens for at most $2 \deg g + 2 \deg h = 2n$ integers $m$.

:::aloud
$\lvert f(m) \rvert$ | the absolute value of f at m
:::

:::atom ring.factoring.prime-values | More than $2n$ prime values
Let $f$ be a polynomial with integer coefficients of degree $n \ge 1$. If $\lvert f(m) \rvert$ is a prime number for more than $2n$ integers $m$, then $f$ is irreducible.
:::

For example $X^2 + X + 17$ has the values $17, 19, 23, 29, 37$ at $0, 1, 2, 3, 4$. All five are prime numbers, and $5 > 2 \cdot 2$. So it is irreducible.

Four values would not be enough for degree $2$. Our polynomial $(X - 1)(X - 5)$ has the values $5, -3, -3, 5$ at $0, 2, 4, 6$.

::live ring-factoring/own-values

::drills values

## Why the digits of a prime are enough

With the digits one value is enough. So something must keep the factors away from $\pm1$ at the place $10$. Let $f$ again have the digits of a prime number as coefficients, let $f = gh$ with integer coefficients, and let $g$ have degree $d \ge 1$. What do we know about the value $g(10)$?

Over the complex numbers [$g$ is a product][^fund]

[^fund]: Every complex polynomial of positive degree is a constant times factors $X - \alpha$, one for each zero, where multiple zeros are repeated. We quote this theorem.

$$g = c\,(X - \alpha_1)(X - \alpha_2) \cdots (X - \alpha_d) ,$$

where $c$ is the leading coefficient, an integer other than $0$, and the $\alpha_i$ are complex zeros of $g$. They are zeros of $f$ too. So

$$\lvert g(10) \rvert = \lvert c \rvert \cdot \lvert 10 - \alpha_1 \rvert \cdots \lvert 10 - \alpha_d \rvert .$$

:::pause
What would be enough to know about the zeros of $f$, so that $\lvert g(10) \rvert$ cannot be $1$?
+++
It is enough that every zero $\alpha$ of $f$ has a distance greater than $1$ from $10$. Then all factors $\lvert 10 - \alpha_i \rvert$ are greater than $1$, and $\lvert c \rvert \ge 1$. So $\lvert g(10) \rvert > 1$.
:::

So it is enough to show that [no zero of $f$ is near $10$][^plane]. The digits lie between $0$ and $9$, and this keeps the zeros away.

[^plane]: ![plane]
  The complex plane. All zeros of a polynomial with digits as coefficients lie in the shaded region, the left half-plane and the disc of radius $4$ around $0$. The three dark points are the zeros of $2X^3 + 2X + 7$. The small circle has radius $1$ and the centre $10$.

A zero whose real part is not positive has a distance of at least $10$ from $10$. If $\lvert \alpha \rvert \le 1$, the distance is at least $9$. So let $\alpha$ be a zero of $f$ with positive real part and $\rho = \lvert \alpha \rvert > 1$. We write $f = a_nX^n + \cdots + a_0$ with $a_n \ge 1$, and divide $f(\alpha) = 0$ by $\alpha^n$:

$$a_n + \frac{a_{n - 1}}\alpha = -\frac{a_{n - 2}}{\alpha^2} - \cdots - \frac{a_0}{\alpha^n} .$$

:::pause
Show that the left side has absolute value at least $1$. *Hint:* the real part of $\tfrac1\alpha$ is positive. How large can the right side be?
+++
The real part of the left side is $a_n$ plus something that is not negative, so it is at least $1$. So the absolute value is at least $1$.

For $n = 1$ the right side is $0$. Otherwise each digit is at most $9$, so the absolute value is at most
$$\begin{aligned} \frac9{\rho^2} + \cdots + \frac9{\rho^n} &< \frac9{\rho^2} \cdot \frac1{1 - \frac1\rho} \\ &= \frac9{\rho(\rho - 1)} . \end{aligned}$$
:::

Hence $1 < \tfrac9{\rho(\rho - 1)}$, or $\rho(\rho - 1) < 9$. The product grows with $\rho$, and for $\rho = 4$ it is $12$. So $\rho < 4$. And a point with $\lvert \alpha \rvert < 4$ has a distance greater than $6$ from $10$. All zeros are far away.

So a factor of positive degree is not $\pm1$ at $10$. A constant factor other than $\pm1$ is not $\pm1$ there either. If $f = gh$ and neither factor is $\pm1$, then $\lvert g(10) \rvert$ and $\lvert h(10) \rvert$ are both greater than $1$, and their product is not a prime number.

:::atom ring.factoring.prime-digits | The digits of a prime number
Let $r$ be a prime number with at least two digits in base $10$, and let $a_n, \dots, a_1, a_0$ be its digits, so that $r = a_n \cdot 10^n + \cdots + a_1 \cdot 10 + a_0$ and $a_n \ne 0$. Then $a_nX^n + \cdots + a_1X + a_0$ is irreducible in $\mathbb{Z}[X]$, the ring of polynomials with integer coefficients.
:::

The converse is false. $X^2 + 2$ is irreducible, since no number except $\pm1$ can be taken out and there is no real zero. But $102$ is even.

::live ring-factoring/own-digits

:::recall guess
Compare with your guess. A prime number says that one factor is $\pm1$ at the place $10$, and the size of the digits says that this is impossible for a factor other than $\pm1$.
:::

## A search that always ends

And if we do not find enough prime values? Then one can still decide. Let $f$ have degree $n \ge 1$ and integer coefficients. If $f = gh$ and neither factor is $\pm1$, one of the two has degree at most $\tfrac n2$. Call it $g$ (it may be a constant), and let $d$ be the greatest integer with $d \le \tfrac n2$. For each integer $i$ the value $g(i)$ divides $f(i)$. If $f(i) \ne 0$, there are only finitely many possibilities for $g(i)$. And [$d + 1$ values determine a polynomial of degree at most $d$](/read/dev.ring.free.values.do-values-decide).

:::atom ring.reduction.divisor-values | Few values, finitely many candidates
Let $f$ and $g$ be polynomials with integer coefficients, let $f = gh$ where $h$ has integer coefficients, too, and let $\deg g \le d$. Then $g(i)$ divides $f(i)$ for every integer $i$, and $g$ is determined by its values at $0, 1, \dots, d$. If all $f(i)$ for these $i$ are different from $0$, there are only finitely many possible lists of values.
:::

The places may be any $d + 1$ different integers. If $f(i) = 0$ at one of them, then $X - i$ is a factor. For $n \ge 2$ this splits $f$, and for $n = 1$ one takes another place. So there are finitely many lists of values. For each of them we calculate the polynomial, and if its coefficients are integers, and if it is not $\pm1$, we divide $f$ by it and see whether the quotient has integer coefficients. If this never happens, $f$ is irreducible.

:::pause
Let $f = X^4 - X^2 + 1$. Calculate $f(-1)$, $f(0)$ and $f(1)$. Which polynomials $g$ of degree at most $2$ with integer coefficients have at $-1$, $0$ and $1$ values that divide those of $f$? Do not distinguish $g$ and $-g$.
+++
All three values are $1$. So $g$ is $1$ or $-1$ at each of the places $-1, 0, 1$. We may take $g(0) = 1$. For $g = aX^2 + bX + 1$ the values at $-1$ and $1$ are $a - b + 1$ and $a + b + 1$.

- Values $1, 1, 1$: $g = 1$.
- Values $1, 1, -1$: $g = -X^2 - X + 1$.
- Values $-1, 1, 1$: $g = -X^2 + X + 1$.
- Values $-1, 1, -1$: $g = -2X^2 + 1$.
:::

The first is trivial. The last cannot divide $f$, because its leading coefficient $-2$ does not divide $1$. For the second take $X^2 + X - 1$, since the sign does not matter. The difference of $X^2$ and $1 - X$ is this polynomial, so we may replace $X^2$ by $1 - X$ without changing the remainder of $f$. Then $X^4$ becomes $1 - 2X + X^2$, which becomes $2 - 3X$, and $f$ becomes $2 - 3X - (1 - X) + 1 = 2 - 2X$. This is not $0$. In the same way $X^2 - X - 1$ leaves the remainder $2X + 2$. So $f$ is irreducible.

The search always ends, and in principle it settles every polynomial of positive degree. But the number of candidates grows very fast with the degree and with the number of divisors. For a polynomial of degree $20$ nobody would do it by hand.

::drills search

:::write whole-proof proof | Many prime values, from memory
Let $f$ be a polynomial with integer coefficients of degree $n \ge 1$, and let $\lvert f(m) \rvert$ be a prime number for at least $2n + 1$ integers $m$. Prove that $f$ is not a product of two polynomials with integer coefficients that are both different from $1$ and $-1$.
+++ hint
At how many places can a factor be $1$ or $-1$?
+++
Suppose that $f = gh$ and that neither factor is $\pm1$. Let $m$ be one of the integers where $\lvert f(m) \rvert$ is a prime number. Then $\lvert g(m) \rvert \cdot \lvert h(m) \rvert$ is a prime number, and both are whole numbers. So $g(m) = \pm1$ or $h(m) = \pm1$.

If $g$ is a constant, it is not $\pm1$, so $g(m) = \pm1$ happens $0 = 2 \deg g$ times. If $g$ has positive degree, then $g - 1$ and $g + 1$ are not $0$ and have the same degree as $g$. So each has at most $\deg g$ zeros, and $g(m) = \pm1$ for at most $2 \deg g$ integers $m$. The same holds for $h$.

So there are at most $2 \deg g + 2 \deg h = 2n$ such $m$, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The value of a factor divides the value of the polynomial. If the value is a prime number, one factor is $\pm1$ at this place.
- One prime value is in general not enough. More than $2n$ of them are enough for degree $n$, and a single one is enough if all complex zeros have a distance greater than $1$ from the place.
- The size of the coefficients limits where the complex zeros can lie.
- A finite search decides for every polynomial of positive degree with integer coefficients whether it is irreducible.
:::

## Problems

:::write far-from-zeros proof | Another number in the place of ten
Let $f = a_nX^n + \cdots + a_0$ have integer coefficients, which may be negative now, with $n \ge 1$ and $a_n \ne 0$. Let $H$ be the greatest of the numbers $\lvert a_k \rvert / \lvert a_n \rvert$ for $k < n$.

(a) Show that every complex zero $\alpha$ of $f$ satisfies $\lvert \alpha \rvert < H + 1$.

(b) Let $m \ge H + 2$ be an integer such that $\lvert f(m) \rvert$ is a prime number. Show that $f$ is irreducible in $\mathbb{Z}[X]$.

(c) Use (b) to show once more that $X^4 - X^2 + 1$ is irreducible.
+++ hint
For (a) suppose that $\lvert \alpha \rvert > 1$ and compare $\lvert a_n\alpha^n \rvert$ with the sum of the other terms.
+++ hint
In (b) do not forget constant factors.
+++
(a) If $\lvert \alpha \rvert < 1$, or if $\lvert \alpha \rvert = 1$ and $H > 0$, this is clear. If $H = 0$, then $f = a_nX^n$ and $\alpha = 0$. Let $\rho = \lvert \alpha \rvert > 1$. From $a_n\alpha^n = -(a_{n - 1}\alpha^{n - 1} + \cdots + a_0)$ follows
$$\rho^n \le H(\rho^{n - 1} + \cdots + 1) = H\,\frac{\rho^n - 1}{\rho - 1} .$$
As $H > 0$ here, the right side is less than $H\tfrac{\rho^n}{\rho - 1}$. So $\rho - 1 < H$.

(b) Every zero $\alpha$ of $f$ satisfies $\lvert m - \alpha \rvert \ge m - \lvert \alpha \rvert > 1$. Let $f = gh$, where neither factor is $\pm1$. If $g$ has positive degree, then $\lvert g(m) \rvert$ is the absolute value of its leading coefficient, at least $1$, times factors $\lvert m - \alpha \rvert > 1$. So $\lvert g(m) \rvert > 1$. If $g$ is a constant other than $\pm1$, then $\lvert g(m) \rvert > 1$ too, since $g \ne 0$. The same holds for $h$. So $\lvert f(m) \rvert$ is a product of two integers greater than $1$, and not a prime number.

(c) Here $H = 1$, so we may take $m \ge 3$. We have $f(3) = 81 - 9 + 1 = 73$, and this is a prime number. So $f$ is irreducible.
:::

::problem x.ring.factoring.values
