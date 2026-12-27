---
id: dev.ring.multiple.remove.nobody-looked
title: Can one see that a factor occurs twice without finding it?
status: draft
commission: the reading "how-repeated-factors-removed" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.multiple.remove.nobody-looked/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Here is a polynomial with rational coefficients:

$$X^5 - X^4 - 3X^3 + X^2 + 3X + 1 .$$

The golden ratio $\tfrac12(1 + \sqrt5)$ is a root of it, and even [a double root][^double]. One can find this out with a few divisions of polynomials with rational coefficients. One does not have to look for a root, and one does not have to know the golden ratio.

[^double]: A root $a$ of $f$ is a *multiple root* if $(X - a)^2$ divides $f$. It is a *double root* if, moreover, $(X - a)^3$ does not divide $f$. A root that is not multiple is *simple*.

:::write guess line
How does the graph of a real polynomial look near a double root? Could this help? One line.
:::

## A graph that only touches

[Near a double root a real graph touches the axis][^graph]. So there not only the value is $0$, but also the slope. And the slope is again a polynomial.

[^graph]: ![graph]
  The polynomial from the beginning. It crosses the axis at $-1$, and it touches it at two other points.

We want to use this over every field, also where there is no graph. So we define the *derivative* by a rule:

$$\begin{aligned} f &= a_nX^n + \cdots + a_1X + a_0 , \\ f' &= na_nX^{n - 1} + \cdots + 2a_2X + a_1 . \end{aligned}$$

Here $n a_n$ means $a_n + \cdots + a_n$ with $n$ terms. No limit is needed. The product rule is still true.

:::aloud
$f'$ | f prime
$na_n$ | n times a n
:::

:::atom ring.multiple.product | The product rule
For polynomials $g$ and $h$ over a field, $(gh)' = g'h + gh'$. The derivative does not change if one takes the coefficients as elements of a larger field.
:::

:::pause
Why is the product rule true for $g = X^i$ and $h = X^j$? Why is this enough?
+++
If $i = 0$ or $j = 0$, one of the two is $1$ and has the derivative $0$, and the rule is clear. For $i, j \ge 1$ we have $(X^{i + j})' = (i + j)X^{i + j - 1}$, and $iX^{i - 1}X^j + X^i \cdot jX^{j - 1}$ is the same. Both sides of the rule add up if $g$ or $h$ is a sum, and constants can be taken out. Every polynomial is a sum of constants times powers of $X$.
:::

:::pause
Let $g^2$ divide $f$. What does the product rule say about $g$ and $f'$?
+++
Let $f = g^2h$. Then $f' = 2gg'h + g^2h' = g\,(2g'h + gh')$. So $g$ divides $f'$, too.
:::

So a factor that occurs twice is a common factor of $f$ and $f'$. And [common factors can be found by repeated division][^gcd], without knowing any factor before.

[^gcd]: [Do two polynomials share a root, if nobody can find the roots?](/read/dev.ring.roots.resultant.nobody-finds-them) There one also finds that the greatest common divisor does not change in a larger field.

For the polynomial from the beginning one gets the greatest common divisor $X^2 - X - 1$. Its roots are the golden ratio and $\tfrac12(1 - \sqrt5)$. Dividing twice by it we find

$$f = (X^2 - X - 1)^2(X + 1) .$$

## How often does a factor remain?

Does a common factor of $f$ and $f'$ always come from a factor that occurs twice? Let $K$ be a field of [characteristic $0$][^char], for example the rational numbers.

[^char]: In $K$ no sum $1 + 1 + \cdots + 1$ is $0$. In characteristic $p$ the sum of $p$ ones is $0$.

:::pause
Let $g$ be irreducible over $K$, and let $f = g^mu$ with $m \ge 1$, where $g$ does not divide $u$. Calculate $f'$. How often does $g$ divide it?
+++
By the product rule $(g^m)' = mg^{m - 1}g'$. So
$$f' = g^{m - 1}(m\,g'u + gu') .$$
If $g$ divided the bracket, it would divide $m\,g'u$. It does not divide $u$. And $g'$ is not $0$ and has a smaller degree than $g$, so $g$ does not divide $g'$. And $m$ is not $0$ in $K$. So $g$ divides $f'$ exactly $m - 1$ times.
:::

So one copy of each irreducible factor is lost. The greatest common divisor of $f$ and $f'$ contains $g$ exactly $m - 1$ times, and $f$ contains it $m$ times. *So the quotient contains each irreducible factor of $f$ exactly once.*

:::atom ring.multiple.remove | Every root once
Let $K$ be a field of characteristic $0$, let $f \ne 0$ be a polynomial over $K$, and let $D$ be a greatest common divisor of $f$ and $f'$. In every larger field $f/D$ has the same roots as $f$, and each of them is simple.
:::

:::pause
Do it for $f = X^3 - X^2$. Which polynomial remains?
+++
$f' = 3X^2 - 2X = X(3X - 2)$. The common divisor is $X$, and $f/X = X^2 - X = X(X - 1)$. The roots $0$ and $1$ remain, each once.
:::

::live ring-common/own-remove

For whole numbers this is different. The coefficients of a polynomial give its derivative at once, before one knows any factor. One can also define a derivative of a whole number that satisfies the product rule. But the usual definition begins with the prime factors, so it does not help to find them.

:::recall guess
Compare with your guess.
:::

::drills remove

## When does a multiple root appear?

If one changes the coefficients of a polynomial a little, a double root usually disappears. Where exactly does it appear?

:::pause
For which rational numbers $q$ does $X^3 - 3X + q$ have a multiple root in some larger field?
+++
The derivative is $3X^2 - 3 = 3(X - 1)(X + 1)$. A multiple root is a common root, so it is $1$ or $-1$. For the root $1$ we get $q = 2$, and for $-1$ we get $q = -2$. Indeed $X^3 - 3X + 2 = (X - 1)^2(X + 2)$ and $X^3 - 3X - 2 = (X + 1)^2(X - 2)$.
:::

:::atom ring.multiple.coprime | The test for multiple roots
Let $f \ne 0$ be a polynomial over a field $K$. It has no multiple root in any larger field if and only if $f$ and $f'$ have only constants as common divisors.
:::

This box holds in *every* characteristic. A root $a$ is multiple exactly if $f'(a) = 0$: from $f = (X - a)u$ follows $f' = u + (X - a)u'$, so $f'(a) = u(a)$. So multiple roots are common roots of $f$ and $f'$.

One can also put the answer into one number.

:::atom ring.roots.discriminant | The discriminant
Let $f = (X - \alpha_1) \cdots (X - \alpha_m)$ over some larger field of $K$, where $f$ has coefficients in $K$ and $m \ge 1$. The **discriminant** of $f$ is the product of all $(\alpha_i - \alpha_j)^2$ with $i < j$. It lies in $K$, and it is $0$ exactly if $f$ has a multiple root.

For $X^2 + pX + q$ it is $p^2 - 4q$, and for $X^3 + pX + q$ it is $-4p^3 - 27q^2$.
:::

For $p = -3$ the last formula gives $108 - 27q^2$, which is $0$ for $q = \pm2$, as we found.

::live ring-common/own-touch

## What goes wrong modulo a prime

In characteristic $0$ only constants have the derivative $0$. In characteristic $p$ this is false.

:::pause
Take $f = X^2 + 1$ over the field $\mathbb{F}_2$ with two elements. What are $f'$ and the greatest common divisor of $f$ and $f'$? What does $f/D$ look like now?
+++
$f' = 2X = 0$. Every polynomial divides $0$, so $D = f$, and $f/D = 1$. But $f = (X + 1)^2$ has the root $1$. It has disappeared from the quotient.
:::

Look at the bracket $m\,g'u + gu'$ again. If $p$ divides $m$, the number $m$ is $0$ in the field, and the bracket is divisible by $g$. So $D$ contains $g$ as often as $f$ does, and in the quotient $g$ is missing.

:::atom ring.factoring.zero-derivative | When the derivative is zero
Let $K$ be a finite field of characteristic $p$.

- For a polynomial $f$ over $K$ we have $f' = 0$ if and only if $f = g^p$ for some polynomial $g$ over $K$.
- Let $f' \ne 0$, and let $D$ be a greatest common divisor of $f$ and $f'$. Then $f/D$ is, up to a constant, the product of those irreducible factors of $f$, each once, that occur in $f$ with an exponent not divisible by $p$.
:::

::live ring-common/own-remove over=prime

:::pause
Prove the first statement. *Hint:* in characteristic $p$ [the $p$-th power of a sum is the sum of the $p$-th powers][^sum]. Why is every element of a finite field a $p$-th power?
+++
If $f = g^p$, then $f' = pg^{p - 1}g' = 0$.

Let $f' = 0$. Then $ia_i = 0$ for every coefficient $a_i$ of $f$. So $a_i = 0$ unless $p$ divides $i$, and $f$ is a sum of terms $a_{pj}X^{pj}$.

The map $a \mapsto a^p$ respects sums, and only $0$ is sent to $0$. So different elements have different $p$-th powers. As $K$ is finite, every element is a $p$-th power. Let $a_{pj} = c_j^p$. Then $f$ is the sum of all $(c_jX^j)^p$, and this is the $p$-th power of the sum of all $c_jX^j$.
:::

[^sum]: [When is the power of a sum the sum of the powers?](/read/dev.ring.cancel.power-additive.a-lost-mark)

This also tells how to repair the method over a finite field, for $f \ne 0$. Keep the quotient $Q = f/D$. It contains every factor that was found, each once. As long as $D$ and $Q$ have a common divisor of positive degree, divide $D$ by a greatest common divisor of the two. Each time every factor from $Q$ that is still in $D$ loses one copy. In the end only factors that were missed remain. No factor has to be known for this.

Take $f = X^5 + X^3$ over $\mathbb{F}_2$. Here $f' = X^4 + X^2$, which divides $f$, and $Q = f/D = X$. One factor is found. The greatest common divisor of $D = X^4 + X^2$ and $Q$ is $X$, and after two divisions $X^2 + 1$ remains. It contains only factors that were missed, so it is a $p$-th power, $(X + 1)^2$. Take the root $X + 1$ and go on with it in the same way, until only a constant remains. If $f' = 0$ at the beginning, one takes the root at once. So the irreducible factors of $f$ are $X$ and $X + 1$, and $f = X^3(X + 1)^2$.

:::pause
Why is what remains always a $p$-th power?
+++
All irreducible factors whose exponent in $f$ is not divisible by $p$ were found, and divided out completely. The others occur in $D$ exactly as often as in $f$, so with an exponent divisible by $p$. So what remains is a constant times a $p$-th power, and in a finite field the constant is a $p$-th power, too.
:::

::drills finite

## An irreducible polynomial with a double root

Over a field of characteristic $0$ and over a finite field an irreducible polynomial $f$ never has a multiple root, in whatever larger field one looks. Its derivative is not $0$ and has a smaller degree. So $f$ and $f'$ have only constants as common divisors.

There are fields where this fails. One needs an element that is not a $p$-th power.

:::atom ring.multiple.double | An irreducible polynomial with a double root
Let $K$ be the field of all quotients of polynomials in a letter $t$ with coefficients in $\mathbb{F}_2$. The polynomial $X^2 - t$ is irreducible over $K$. In a larger field it has a double root.
:::

:::pause
Why is this so? Compare the degrees in $t$ to see that $t$ is not a square in $K$.
+++
If $t = \bigl(\tfrac gh\bigr)^2$, then $th^2 = g^2$. The degree of the left side is odd and that of the right side is even. So $X^2 - t$ has no root in $K$, and since its degree is $2$, it is irreducible. [In a larger field there is a root][^adjoin] $b$ with $b^2 = t$. In characteristic $2$ we have $(X - b)^2 = X^2 - 2bX + b^2 = X^2 - b^2$. So $X^2 - t = (X - b)^2$.
:::

[^adjoin]: [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

:::write whole-proof proof | Every factor once, from memory
Let $K$ be a field of characteristic $0$, and let $f$ be a polynomial over $K$ of positive degree. Let $D$ be a greatest common divisor of $f$ and $f'$. Prove that $f/D$ is, up to a constant, the product of the different irreducible factors of $f$, each once. You may use the product rule and that polynomials over $K$ factor in only one way.
+++ hint
Write $f = g^mu$ for one irreducible factor $g$, and count how often $g$ divides $f'$.
+++
Let $g$ be an irreducible factor of $f$, and $f = g^mu$, where $m \ge 1$ and $g$ does not divide $u$. By the product rule $f' = g^{m - 1}(mg'u + gu')$.

As $K$ has characteristic $0$ and $g$ has positive degree $d$, the leading coefficient of $g'$ is $d$ times that of $g$, and not $0$. So $g' \ne 0$, and its degree is smaller than $d$. Hence $g$ does not divide $g'$. It does not divide $u$, and $m$ is a constant other than $0$. As $g$ is irreducible, it does not divide $mg'u$. So it does not divide $mg'u + gu'$. So $g$ divides $f'$ exactly $m - 1$ times.

So $D$ contains $g$ exactly $m - 1$ times, and $f/D$ contains it once. Other irreducible factors than those of $f$ do not occur in $f/D$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The derivative of a polynomial can be defined by a rule, over every field, and the product rule holds.
- A factor that occurs at least twice in $f$ divides $f$ and $f'$. The greatest common divisor is found without knowing any factor.
- In characteristic $0$ the quotient $f/D$ contains each irreducible factor of $f \ne 0$ exactly once.
- In characteristic $p$ factors whose exponent is divisible by $p$ disappear from the quotient. Over a finite field the factors that are missed, each as often as it occurs in $f$, form a $p$-th power up to a constant, and one can take the root.
:::

## Problems

:::write three-real-roots proof | Three real roots and an angle
Let $q$ be a real number and $f = X^3 - 3X + q$.

(a) Calculate the values of $f$ at $-1$ and $1$. Show: if $\lvert q \rvert < 2$, then $f$ has three different real roots. If $\lvert q \rvert > 2$, it has only one real root.

(b) Compare with the sign of the discriminant.

(c) Let $\lvert q \rvert \le 2$ and choose an angle $\varphi$ with $2\cos\varphi = -q$. Show that $2\cos\tfrac\varphi3$, $2\cos\tfrac{\varphi + 2\pi}3$ and $2\cos\tfrac{\varphi + 4\pi}3$ are roots of $f$. What happens at $q = -2$?
+++ hint
In (a) $f$ grows up to $-1$, falls from $-1$ to $1$, and grows again.
+++ hint
In (c) use $\cos3\psi = 4\cos^3\psi - 3\cos\psi$.
+++
(a) $f(-1) = q + 2$ and $f(1) = q - 2$. The derivative $3(X^2 - 1)$ is negative between $-1$ and $1$ and positive outside. If $\lvert q \rvert < 2$, then $f(-1) > 0 > f(1)$, and there is one root to the left of $-1$, one between $-1$ and $1$, and one to the right of $1$. If $q > 2$, both values are positive, so $f$ is positive for all $x \ge -1$, and there is exactly one root to the left of $-1$. For $q < -2$ it is the same on the other side.

(b) The discriminant is $108 - 27q^2 = 27(4 - q^2)$. It is positive for $\lvert q \rvert < 2$, negative for $\lvert q \rvert > 2$, and $0$ for $q = \pm2$, where there is a double root.

(c) Let $x = 2\cos\psi$. Then $x^3 - 3x = 8\cos^3\psi - 6\cos\psi = 2\cos3\psi$. For the three angles $\psi$ we have $\cos3\psi = \cos\varphi$, so $x^3 - 3x = 2\cos\varphi = -q$. For $q = -2$ we may take $\varphi = 0$. The three numbers are $2$, $2\cos\tfrac{2\pi}3 = -1$ and $2\cos\tfrac{4\pi}3 = -1$. Two of them coincide, and $-1$ is the double root.
:::
