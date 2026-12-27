---
id: dev.ring.roots.resultant.nobody-finds-them
title: Do two polynomials share a root, if nobody can find the roots?
status: draft
commission: the reading "when-two-polynomials-share-root" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.roots.resultant.nobody-finds-them/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

There is exactly one real number $r$ with $r^3 = r + 1$. It is about $1.3247$. For this number it is also true that

$$r^5 = r^4 + 1 .$$

The equation $x^3 = x + 1$ has two more solutions, which are not real. Do they satisfy the second equation, too? They do, and one can know this without calculating them.

:::write guess line
How could one know this? One line.
:::

## Divide instead of solving

Take the two polynomials $f = X^3 - X - 1$ and $g = X^5 - X^4 - 1$. A common root of $f$ and $g$ is what we look for.

:::pause
Divide $g$ by $f$ with remainder. What does the result say about the three roots of $f$?
+++
$X^5 - X^4 - 1 = (X^2 - X + 1)(X^3 - X - 1)$, and the remainder is $0$. So where $f$ is $0$, $g$ is $0$. All three roots of $f$ are roots of $g$.
:::

This was lucky, because the remainder was $0$. But the method always works. Let $f \ne 0$, and divide $g$ by $f$ with remainder: $g = qf + r$, where $r$ is $0$ or has a smaller degree than $f$. Then a common root of $f$ and $g$ is a root of $r$, and a common root of $f$ and $r$ is a root of $g$. So the pair $(f, g)$ has the same common roots as the pair $(f, r)$. One goes on with $f$ and $r$, until a remainder is $0$, [as with whole numbers][^euclid].

[^euclid]: [Which numbers can be reached from two?](/read/dev.nt.division.linear-equation.reached-from-two)

:::pause
Do $X^4 - 1$ and $X^6 - 1$ have common roots? And $X^2 + 1$ and $X^3 - X - 1$? Use repeated division, with rational coefficients.
+++
$X^6 - 1 = X^2(X^4 - 1) + (X^2 - 1)$, and $X^4 - 1 = (X^2 + 1)(X^2 - 1)$. The last remainder that is not $0$ is $X^2 - 1$. So the common roots are $1$ and $-1$.

$X^3 - X - 1 = X(X^2 + 1) + (-2X - 1)$. Then $X^2 + 1 = \bigl(-\tfrac12X + \tfrac14\bigr)(-2X - 1) + \tfrac54$. The last remainder that is not $0$ is a constant, and it has no root. So there are no common roots.
:::

The last remainder that is not $0$ divides both polynomials. If already the first remainder is $0$, take $f$ itself, the last polynomial by which one divided. Reading the divisions backwards, one sees that it is a combination of both. Divide it by its leading coefficient.

:::atom ring.poly.monic-gcd | The greatest common divisor is a combination
Let $K$ be a field, and let $f$ and $g$ be polynomials with coefficients in $K$, not both $0$. There is exactly one greatest common divisor $d$ of $f$ and $g$ with leading coefficient $1$. There are polynomials $u$ and $v$ with coefficients in $K$ such that $uf + vg = d$.
:::

So the common roots of $f$ and $g$ are the roots of $d$.

::live ring-common/own-meet

## A larger field changes nothing

We have calculated with rational numbers, and the roots are complex. In a larger field a polynomial may get new factors: $X^2 + 1$ is irreducible over the rational numbers, and over the complex numbers it is $(X - i)(X + i)$. A common factor can split there, too. But can two polynomials that had only constants as common divisors get a common factor of positive degree in this way?

:::pause
Suppose that $f$ and $g$ have the greatest common divisor $1$ over the field $K$. Let $L$ be a larger field. Can they have a common divisor of positive degree over $L$?
+++
No. There are $u$ and $v$ with $uf + vg = 1$. This equation remains true over $L$. A common divisor over $L$ divides the left side, so it divides $1$, and it is a constant.
:::

*The equation goes along, wherever one goes.* With $d$ in the place of $1$ one gets the general statement.

:::atom ring.poly.field-independent | The greatest common divisor stays the same
Let $K$ be contained in a larger field $L$. Two polynomials with coefficients in $K$ have the same greatest common divisor over $K$ and over $L$, if one takes the one with leading coefficient $1$, and $0$ for two polynomials that are both $0$.
:::

And since [every polynomial of positive degree has a root in some larger field][^adjoin], two polynomials without a common root in any larger field have the greatest common divisor $1$.

[^adjoin]: [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

Now we can explain the beginning in general.

:::pause
Let $f$ be irreducible over $K$, and let $g$ be a polynomial with coefficients in $K$. Suppose that one root of $f$, in some larger field, is also a root of $g$. What is the greatest common divisor of $f$ and $g$? What follows for the other roots of $f$?
+++
The greatest common divisor $d$ divides $f$. As $f$ is irreducible, $d$ is $1$ or $f$ divided by its leading coefficient. It is not $1$, because there is a common root. So $f$ divides $g$, and all roots of $f$ are roots of $g$.
:::

:::atom ring.splitting.irreducible | All roots or none
Let $f$ be irreducible over a field $K$, and let $g$ have coefficients in $K$. If $f$ and $g$ have a common root in some larger field, then $f$ divides $g$.
:::

So *a polynomial equation with coefficients in $K$ cannot distinguish the roots of an irreducible polynomial.* The polynomial $X^3 - X - 1$ is irreducible over the rational numbers: otherwise it would have a factor of degree $1$ and so a rational root, but [only $1$ and $-1$ are possible][^ratroot], and neither is a root. So the real number $r$ and its two complex companions satisfy exactly the same polynomial equations with rational coefficients. For such equations there is no "first" root. This is the beginning of the theory of Galois.

[^ratroot]: Let $\tfrac ab$ be a root in lowest terms, with $b \ge 1$. Then $a^3 = ab^2 + b^3$. So $b$ divides $a^3$, and $b = 1$. And $a$ divides $b^3 = 1$.

:::recall guess
Compare with your guess.
:::

::drills divide

## All primes at once

$X^2 + 1$ and $X^3 - X - 1$ have no common root. But calculate modulo $5$: there $2$ is a root of both, since $4 + 1 = 5$ and $8 - 2 - 1 = 5$. So over the [field $\mathbb{F}_5$][^fp] they do have a common root.

[^fp]: For a prime number $p$ the remainders $0, 1, \dots, p - 1$ form a field $\mathbb{F}_p$.

:::pause
How does this fit to the equation $uf + vg = 1$, which remains true wherever one goes? Look at the divisions above.
+++
The divisions used fractions, and at the end one divides by $\tfrac54$. In $\mathbb{F}_5$ this is $0$. With integer coefficients in $u$ and $v$ one does not reach $1$, but
$$\begin{aligned} &(-2X^2 + X + 4)(X^2 + 1) \\ &\quad + (2X - 1)(X^3 - X - 1) = 5 . \end{aligned}$$
Modulo $5$ this says only that a combination is $0$.
:::

This equation shows more. If the two polynomials have a common root in a field that contains $\mathbb{F}_p$, the left side is $0$ there. So $5 = 0$ in this field, and $p = 5$. The two polynomials meet at no other prime number.

Repeated division answers the question for one field at a time. We want one number that tells for all prime numbers at once where a common root is possible. Where does the $5$ come from?

Let us search for $u$ and $v$ directly. We look for $u$ of degree at most $2$ and $v$ of degree at most $1$. So $u$ has three unknown coefficients and $v$ has two. The combination $uf + vg$ has degree at most $4$, so it has five coefficients. *Five unknowns and five equations.* The matrix of this system has the coefficients of $X^2f$, $Xf$, $f$, $Xg$ and $g$ as columns:

$$M = \begin{pmatrix} 1 & 0 & 0 & 1 & 0 \\ 0 & 1 & 0 & 0 & 1 \\ 1 & 0 & 1 & -1 & 0 \\ 0 & 1 & 0 & -1 & -1 \\ 0 & 0 & 1 & 0 & -1 \end{pmatrix}$$

The rows belong to $X^4, X^3, X^2, X, 1$. Its determinant is $5$.

:::pause
Let $f$ and $g$ be any two polynomials over a field $K$, of the degrees $m, n \ge 1$. Now $u$ has degree less than $n$ and $v$ has degree less than $m$. Show: if $f$ and $g$ have a common factor of positive degree, some pair $(u, v) \ne (0, 0)$ gives $uf + vg = 0$. Then show the converse.
+++
If $f = hf_1$ and $g = hg_1$ with a factor $h$ of positive degree, take $u = g_1$ and $v = -f_1$. Then $uf + vg = g_1hf_1 - f_1hg_1 = 0$, and the degrees are less than $n$ and $m$.

Conversely let $uf = -vg$, where $(u, v) \ne (0, 0)$, and suppose that $f$ and $g$ have no common factor of positive degree. Then $f$ divides $vg$, so it divides $v$. But $v$ has a smaller degree than $f$. So $v = 0$, and then $u = 0$, a contradiction.
:::

A square matrix sends some vector other than $0$ to $0$ exactly if its determinant is $0$. So the determinant answers the question.

:::atom ring.roots.resultant | The resultant
Let $f$ and $g$ be polynomials over a field $K$ of the degrees $m, n \ge 1$. The **resultant** of $f$ and $g$ is the determinant of the map $(u, v) \mapsto uf + vg$, from the pairs with $\deg u < n$ and $\deg v < m$ to the polynomials of degree less than $m + n$, for the bases of powers of $X$ in falling order.

It is $0$ if and only if $f$ and $g$ have a common factor of positive degree.
:::

:::aloud
$\deg u < n$ | the degree of u is less than n
:::

If $f$ and $g$ have integer coefficients, the matrix has integer entries, and the resultant is an integer $\rho$. Now take everything modulo $p$. If $p$ does not divide the leading coefficients, [the degrees remain, and the matrix modulo $p$ is the matrix for the polynomials modulo $p$][^lead]. So the resultant modulo $p$ is the remainder of $\rho$.

[^lead]: If $p$ divides a leading coefficient, a degree falls, or a polynomial becomes $0$ altogether. Then the matrix modulo $p$ need not belong to the polynomials modulo $p$, and one has to look at these directly. A prime that divides $\rho$ may still be no meeting prime. For $2X + 1$ and $2X + 3$ the resultant is $4$, and modulo $2$ both are the constant $1$.

:::atom ring.factoring.meeting-primes | At which primes do two polynomials meet?
Let $f$ and $g$ have integer coefficients and positive degrees, and let $\rho$ be their resultant.

- There are $u$ and $v$ with integer coefficients and $uf + vg = \rho$. So if $f$ and $g$ have a common root in a field that contains $\mathbb{F}_p$, then $p$ divides $\rho$.
- If $p$ divides neither of the leading coefficients, the converse is true as well.
- $\rho = 0$ if and only if $f$ and $g$ have a common complex root.
:::

:::pause
Why are there $u$ and $v$ with *integer* coefficients and $uf + vg = \rho$? *Hint:* for every square matrix $M$ with integer entries there is [a matrix $M'$ with integer entries][^adj] and $MM' = (\det M) \cdot E$, where $E$ is the unit matrix.
+++
The column of $M'$ that belongs to the constant polynomial $1$ is a pair $(u, v)$ with integer coefficients. $M$ sends it to $\det M = \rho$ times this column of $E$, that is, to the constant polynomial $\rho$. So $uf + vg = \rho$.
:::

[^adj]: The adjugate matrix. [What does a determinant say where one cannot divide?](/read/dev.lin.det.division.one-in-five)

::drills primes

::live ring-common/own-meet show=primes

:::write whole-proof proof | All roots or none, from memory
Let $K$ be contained in a field $L$, let $f$ be irreducible over $K$, and let $g$ have coefficients in $K$. Let $a$ in $L$ be a root of both. Prove that every root of $f$ in $L$ is a root of $g$. You may use that two polynomials over $K$ without a common divisor of positive degree over $K$ have a combination $uf + vg = 1$ with $u$, $v$ over $K$.
+++ hint
Suppose that $f$ does not divide $g$. Which common divisors do they have over $K$?
+++
Suppose that $f$ does not divide $g$ over $K$. Let $h$ be a common divisor of $f$ and $g$ over $K$, say $f = hk$. As $f$ is irreducible, $h$ or $k$ is a constant. If $k$ were a constant, then $h$ would be a constant times $f$, and $f$ would divide $g$. So $h$ is a constant. Hence there are $u$ and $v$ over $K$ with $uf + vg = 1$. Put in $a$: the left side is $0$, a contradiction.

So $g = fq$ with a polynomial $q$ over $K$. If $b$ in $L$ is a root of $f$, then $g(b) = f(b)q(b) = 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Repeated division finds the common roots as the roots of one polynomial, the greatest common divisor. No root has to be known.
- The greatest common divisor does not change if one passes to a larger field, because $uf + vg = d$ remains true.
- Let $f$ be irreducible over $K$, and let $g$ have coefficients in $K$, too. If $f$ and $g$ have one common root in some larger field, $f$ divides $g$.
- Let two polynomials have integer coefficients and positive degrees. A prime number at which they meet divides the resultant. If a prime divides the resultant and neither of the leading coefficients, they do meet there, in some field that contains $\mathbb{F}_p$. If it divides a leading coefficient, one has to look at the remainders themselves.
:::

## Problems

:::write sum-of-roots proof | An equation for a sum
Let $a = \sqrt2$ and let $b$ be the real number with $b^3 = b + 1$. We look for a polynomial with rational coefficients, not $0$, that has the root $c = a + b$.

(a) Show that $a$ is a common root of $f = X^2 - 2$ and $g = (c - X)^3 - (c - X) - 1$, where $g$ is a polynomial in $X$ whose coefficients are polynomials in the number $c$ with integer coefficients.

(b) Divide $g$ by $f$. Show that the remainder is $A - BX$ with
$$\begin{aligned} A &= c^3 + 5c - 1 , \\ B &= 3c^2 + 1 . \end{aligned}$$

(c) Conclude that $A^2 = 2B^2$. Why is this the equation that we look for? What is its degree?

(d) Where was $a$ removed from the equations without solving anything? Which other numbers satisfy the same equation?
+++ hint
In (b) replace $X^2$ by $2$.
+++
(a) $a^2 - 2 = 0$. And $c - a = b$, so $g(a) = b^3 - b - 1 = 0$.

(b) $(c - X)^3 = c^3 - 3c^2X + 3cX^2 - X^3$. Modulo $X^2 - 2$ we may replace $X^2$ by $2$ and $X^3$ by $2X$. This gives $c^3 + 6c - (3c^2 + 2)X$. Subtract $c - X$ and $1$. The result is $c^3 + 5c - 1 - (3c^2 + 1)X$.

(c) The common root $a$ is a root of the remainder. So $A = Ba$, and $A^2 = 2B^2$. Written out, $(c^3 + 5c - 1)^2 - 2(3c^2 + 1)^2 = 0$. With a letter in the place of $c$ this is a polynomial with integer coefficients, the leading coefficient is $1$, and the degree is $6$.

(d) We only used that $a$ is a common root of two polynomials. So the same calculation holds for $-\sqrt2$ in the place of $\sqrt2$, and for each complex root of $X^3 - X - 1$ in the place of $b$. All six sums satisfy the equation. The left side $A^2 - 2B^2 = (A - B\sqrt2)(A + B\sqrt2)$ is the product of the values of $g$ at the two roots of $f$. So for any number $c$ it is $0$ exactly if $f$ and $g$ have a common root. In fact it is the resultant of $f$ and $g$.
:::
