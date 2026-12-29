---
id: dev.ring.factoring.capelli.minus-four
title: When does a power minus a number factor?
status: draft
commission: the reading "power-minus-number" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.capelli.minus-four/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Look at the polynomials $X + 4$, $X^2 + 4$, $X^3 + 4$, $X^4 + 4$ and so on, with rational coefficients. None of them has an obvious factor. The second has no real root, and the third has no rational one. But

$$X^4 + 4 = (X^2 - 2X + 2)(X^2 + 2X + 2) .$$

If one puts $X^2$ or $X^3$ in the place of $X$, one sees that $X^8 + 4$ and $X^{12} + 4$ factor, too. *And these are all: $X^n + 4$ factors exactly if $4$ divides $n$.*

:::write guess line
When does $X^n - a$ factor, for a rational number $a$? Collect all reasons that you can think of. One line.
:::

By *factor* we always mean: into two polynomials of positive degree, with coefficients in the field that we are looking at.

## Two reasons that one can see

If $a$ is a square and $n$ is even, $X^n - b^2 = (X^{n/2} - b)(X^{n/2} + b)$. More generally let $q$ be a prime number that divides $n$, and $a = b^q$. Then $Y - b$ divides $Y^q - b^q$, and with $Y = X^{n/q}$ we get a factor of $X^n - a$.

The second reason is [the identity from the opening][^sophie], with a letter $b$ in it:

$$\begin{aligned} X^4 + 4b^4 = {}& (X^2 - 2bX + 2b^2) \\ & \cdot (X^2 + 2bX + 2b^2) . \end{aligned}$$

[^sophie]: [Which roots belong together?](/read/dev.ring.factoring.quartic.which-pairs) One completes the square: $X^4 + 4b^4 = (X^2 + 2b^2)^2 - (2bX)^2$.

So $X^n - a$ factors also if $4$ divides $n$ and $a = -4b^4$. The number $-4b^4$ need not be a square in the field.

:::atom ring.factoring.capelli | When a power minus a constant factors
Let $K$ be a field, $a$ in $K$ and $n \ge 1$. The polynomial $X^n - a$ is irreducible over $K$ if and only if

(a) for no prime number $q$ that divides $n$ is $a$ a $q$th power in $K$, and

(b) if $4$ divides $n$, then $a$ is not $-4b^4$ with an element $b$ of $K$.
:::

It is surprising that there is no third reason, for no exponent and *over no field*. We want to see why, and where the strange number $-4$ comes from.

For $a = -4$ this gives the claim of the opening. The number $-4$ is no square, since it is negative. For an odd prime number $q$ it is no $q$th power of a rational number, since the prime number $2$ occurs exactly twice in $4$. So the first reason never applies. And $-4 = -4 \cdot 1^4$, so the second applies whenever $4$ divides $n$.

::drills reasons

::live ring-factoring/own-power

## One prime number

First let $n = q$ be a prime number. Suppose that $X^q - a$ has a factor $g$ of degree $d$ with $0 < d < q$ and leading coefficient $1$. We want to show that $a$ is a $q$th power.

[In some larger field][^larger] $X^q - a$ is a product of linear factors, and each root $\alpha$ satisfies $\alpha^q = a$.

:::pause
Let $c$ be the product of the $d$ roots of $g$, each as often as it occurs in $g$. Why is $c$ in $K$? What is $c^q$? Now use that $d$ and $q$ have no common factor greater than $1$.
+++
Up to the sign, $c$ is the constant term of $g$. So it is in $K$. As each root has the $q$th power $a$, we get $c^q = a^d$.

If $a = 0$, it is a $q$th power. Otherwise [choose integers $x$ and $y$ with $xd + yq = 1$][^bezout]. Then
$$a = (a^d)^x(a^q)^y = (c^x)^q(a^y)^q = (c^xa^y)^q .$$
:::

[^larger]: One [adjoins a root](/read/dev.ring.quotient.kill.adjoin-root) $\alpha$ of an irreducible factor and divides by $X - \alpha$. Then one does the same with the quotient, until only linear factors are left. The roots need not be different.

[^bezout]: [Which numbers can be reached from two?](/read/dev.nt.division.linear-equation.reached-from-two)

So for a prime exponent only the first reason is possible.

## Take the root in two steps

Now take $X^9 - 2$ over the rational numbers. A root $\alpha$ is a ninth root of $2$. We take it [in two steps][^tower]: first $\beta$ with $\beta^3 = 2$, and then $\alpha$ with $\alpha^3 = \beta$.

[^tower]: ![tower]
  Each step multiplies the number of basis elements by $3$, if the polynomial of this step is irreducible.

Since $2$ is not a cube of a rational number, $X^3 - 2$ is irreducible. So [the numbers $r + s\beta + t\beta^2$ with rational $r$, $s$, $t$ form a field][^adjoin] $L$, and $1, \beta, \beta^2$ is a basis of it. If now $X^3 - \beta$ is irreducible over $L$, then the nine products $\beta^j\alpha^r$ with $j, r \le 2$ are linearly independent over the rational numbers. For let a sum of them with rational coefficients be $0$, and write it as $l_0 + l_1\alpha + l_2\alpha^2$ with $l_0, l_1, l_2$ in $L$. As $X^3 - \beta$ is irreducible over $L$, each $l_r$ is $0$. And as $1, \beta, \beta^2$ is a basis, all coefficients in $l_r$ are $0$.

[^adjoin]: [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

:::pause
Which powers of $\alpha$ are the nine products $\beta^j\alpha^r$? Why is $X^9 - 2$ irreducible if they are linearly independent?
+++
$\beta^j\alpha^r = \alpha^{3j + r}$. These are the powers $1, \alpha, \dots, \alpha^8$.

If they are linearly independent, $\alpha$ is a root of no polynomial of degree less than $9$, except $0$. If $X^9 - 2$ were a product of two polynomials of smaller degree, $\alpha$ would be a root of one of them.
:::

So everything depends on one question: *is $\beta$ a cube in the field $L$ that it generates?* The number $2$ was not a cube in the smaller field. But $L$ has more elements.

:::pause
Is this a real danger? Let $\beta = 2i$, a square root of $-4$. Is $-4$ a square of a rational number? Is $2i$ a square of a number $x + yi$ with rational $x$ and $y$?
+++
$-4$ is no square, since it is negative. But $(1 + i)^2 = 1 + 2i - 1 = 2i$. So the root $\beta$ is a square in the field that it generates.
:::

So it can happen, and it happens for $a = -4$. *This is why $X^4 + 4$ factors.*

## Where the number −4 comes from

Let us look at square roots in general. Let $a$ be no square in $K$, let $\beta^2 = a$, and suppose that $\beta$ is a square in the field of all $x + y\beta$.

:::pause
Let $\beta = (x + y\beta)^2$. Compare the coefficients, and calculate $a$.
+++
$(x + y\beta)^2 = x^2 + ay^2 + 2xy\beta$. So $x^2 + ay^2 = 0$ and $2xy = 1$. So $2$ and $x$ are not $0$ in $K$, and $y = \tfrac1{2x}$. Then
$$a = -\frac{x^2}{y^2} = -4x^4 .$$
Conversely let $a = -4x^4$ with $x$ in $K$. As $a$ is no square, $a \ne 0$, so $2x \ne 0$. With $y = \tfrac1{2x}$ both equations hold.
:::

*We did not guess the number $-4$. It was found by the calculation.* If $a$ is not of this form, $\beta$ is no square, and one can go on. Now try it over the rational numbers.

::live ring-factoring/own-root

:::pause
For the next step we also have to know that $\beta$ is not $-4\gamma^4$ with $\gamma$ in the larger field, if $a$ is not of the form $-4x^4$. Why is this so?
+++
If $\beta = -4\gamma^4$, then $-\beta = (2\gamma^2)^2$ is a square. So let $-\beta = (x + y\beta)^2$. The same calculation gives $x^2 + ay^2 = 0$ and $2xy = -1$. So again $a = -4x^4$.
:::

So if $a$ satisfies the two conditions of the theorem for $4$, then $\beta$ satisfies them in the larger field. We can take square roots again and again.

## Odd prime numbers

For odd exponents nothing like this happens. Let $q$ be an odd prime number, let $a$ be no $q$th power in $K$, let $\beta^q = a$, and let $L$ be the field with the basis $1, \beta, \dots, \beta^{q - 1}$ over $K$. We want to show that $\beta$ is no $q$th power in $L$. We need something that goes from $L$ back to $K$ and respects products.

Multiplication by an element $\gamma$ of $L$ is a linear map from $L$ to $L$. Let $N(\gamma)$ be its determinant. It is in $K$, and [$N(\gamma\delta) = N(\gamma)N(\delta)$][^det].

[^det]: Multiplying by $\gamma\delta$ means multiplying by $\delta$ and then by $\gamma$. [What does a linear map do to every volume?](/read/dev.lin.det.maps.same-factor)

:::pause
Calculate $N(\beta)$ for $q = 3$. What do you get for other odd $q$? Now suppose that $\beta = \gamma^q$.
+++
Multiplication by $\beta$ sends $1$ to $\beta$, $\beta$ to $\beta^2$, and $\beta^2$ to $\beta^3 = a$. So
$$N(\beta) = \det\begin{pmatrix} 0 & 0 & a \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix} = a .$$
In general the basis is moved around in a circle, and one gets $(-1)^{q - 1}a$, which is $a$ for odd $q$.

If $\beta = \gamma^q$, then $a = N(\beta) = N(\gamma)^q$ is a $q$th power in $K$. But this was excluded.
:::

So $\sqrt[3]2$ is not a cube in its field, and $X^9 - 2$ is irreducible.

The argument gives a little more. If $\beta = \gamma^r$ for any prime number $r$, then $a = N(\gamma)^r$ is an $r$th power in $K$.

:::pause
Is $\sqrt[3]4$ a square in the field that it generates over the rational numbers? What does the determinant say?
+++
Let $\beta = \sqrt[3]4$. The field contains $\tfrac{\beta^2}2 = \tfrac{2\sqrt[3]2}2 = \sqrt[3]2$, and $\bigl(\sqrt[3]2\bigr)^2 = \beta$. So it is a square.

If $\beta = \gamma^r$, then $4 = N(\gamma)^r$ is an $r$th power of a rational number. For $r = 2$ this is no contradiction, because $4 = 2^2$.
:::

:::recall guess
Compare with your guess. Was the second reason among yours?
:::

## Why for all fields at once

Now the theorem follows [step by step][^induction]. For $n = 1$ there is nothing to prove, and for a prime number $n$ we are done. For all other $n$ take out one prime number $q$ of $n$, an odd one if there is one. Adjoin $\beta$ with $\beta^q = a$. Then ask the same question for $X^{n/q} - \beta$ over the larger field. We have seen that $\beta$ inherits the conditions. The exponent becomes smaller with every step, until it is a prime number.

[^induction]: One proves it by induction on $n = qm$. By condition (a) $a$ is no $q$th power, so $X^q - a$ is irreducible, and $1, \beta, \dots, \beta^{q - 1}$ are linearly independent over $K$. Let $X^m - \beta$ be irreducible over the field $K(\beta)$ that $\beta$ generates over $K$, and let $\alpha^m = \beta$. Then the products $\beta^j\alpha^r$ with $0 \le j < q$ and $0 \le r < m$ are linearly independent over $K$, for the same reason as the nine products above. They are the powers $1, \alpha, \dots, \alpha^{n - 1}$. So $X^n - a$ is irreducible, as for $X^9 - 2$. For an odd $q$ and a number $m$ that is divisible by $4$, one also has to exclude $\beta = -4\gamma^4$. Then $4$ divides $n$, too, so $a$ is not of the form $-4b^4$. But taking determinants, $\beta = -4\gamma^4$ gives $a = (-4)^qN(\gamma)^4 = -4\bigl(2^{q - 1}\bigr)^2N(\gamma)^4$, and $2^{q - 1}$ is a square, since $q - 1$ is even.

With each step the field changes. So even if one wants to know the answer only for the rational numbers, this proof uses the theorem, for smaller exponents, over larger fields. *Here the more general statement is the easier one to prove.*

::drills roots

:::write whole-proof proof | In its field the new root is no power with the same odd prime exponent, from memory
Let $q$ be an odd prime number, $K$ a field, and let $a$ in $K$ be no $q$th power. You may use that then $X^q - a$ is irreducible, so that there is a larger field $L$ with an element $\beta$, where $\beta^q = a$ and $1, \beta, \dots, \beta^{q - 1}$ is a basis of $L$ over $K$. Prove that $\beta$ is no $q$th power in $L$.
+++ hint
Look at the determinant of the multiplication by an element of $L$.
+++
For $\gamma$ in $L$ let $N(\gamma)$ be the determinant of the $K$-linear map $L \to L$ that multiplies by $\gamma$. It is an element of $K$. Multiplication by $\gamma\delta$ is the composite of two such maps, so $N(\gamma\delta) = N(\gamma)N(\delta)$.

Multiplication by $\beta$ sends each of $1, \beta, \dots, \beta^{q - 2}$ to the next basis element, and $\beta^{q - 1}$ to $a \cdot 1$. In the matrix there is exactly one entry other than $0$ in each row and column, the entries are $1$ ($q - 1$ times) and $a$, and the permutation is a cycle of length $q$. As $q$ is odd, its sign is $1$. So $N(\beta) = a$.

If $\beta = \gamma^q$ with $\gamma$ in $L$, then $a = N(\gamma)^q$ would be a $q$th power in $K$, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $X^n - a$ factors if $a$ is a $q$th power for a prime number $q$ that divides $n$, or if $4$ divides $n$ and $a = -4b^4$. It factors for no other reason, over every field.
- Take a root in steps, one prime number at a time. Then ask whether the new root $\beta$ with $\beta^q = a$ is a power in the field that it generates.
- If $a$ is no square, its square root $\beta$ can be a square in the field that it generates, but only for $a = -4x^4$. If $q$ is an odd prime number and $a$ is no $q$th power, $\beta$ is no $q$th power in the field that it generates. The determinant shows this.
- The proof by steps uses the theorem for smaller exponents over larger fields.
:::

## Problems

:::write piano proof | No pure interval inside the octave
Let a piano be tuned in twelve exactly equal steps. Each key has a frequency that is $s$ times the frequency of the key before it, where $s^{12} = 2$ and $s > 0$. After twelve keys the frequency has doubled.

(a) Show that $X^{12} - 2$ is irreducible over the rational numbers.

(b) Two tones have a *pure* interval if the quotient of their frequencies is a rational number. For which numbers $k$ of steps is $s^k$ rational?

(c) Take the twelve tones from one key up to the eleventh key after it, with the frequencies $f, fs, \dots, fs^{11}$. Show that no equation $c_0f + c_1fs + \cdots + c_{11}fs^{11} = 0$ holds with rational numbers $c_k$, except if all $c_k$ are $0$.

(d) Someone divides the octave into $m$ equal steps instead of twelve, $m \ge 1$. Can one get a rational interval strictly inside the octave in this way?
+++ hint
In (a) use the theorem, or a prime number that divides the constant term only once.
+++
(a) The number $2$ is no square and no cube of a rational number, since the prime number $2$ occurs in it once. And $2$ is not $-4b^4$, as this is never positive. By the theorem with $n = 12$ the polynomial is irreducible.

(b) If $k$ is a multiple of $12$, then $s^k$ is a power of $2$. Otherwise write $k = 12m + r$ with $0 < r < 12$. If $s^k$ were rational, $s^r$ would be a rational number $c$, and $s$ would be a root of $X^r - c$. But $s$ is a root of the irreducible polynomial $X^{12} - 2$, so it is a root of no polynomial with rational coefficients of degree less than $12$, except $0$.

(c) Divide by $f$. Then $s$ is a root of the polynomial with the coefficients $c_0, \dots, c_{11}$, whose degree is less than $12$ if it is not $0$. By the same argument it is $0$.

(d) No. For every $m \ge 1$ the polynomial $X^m - 2$ is irreducible, by the same reasons as in (a): $2$ is no $q$th power for any prime number $q$, and it is not $-4b^4$. As in (b), the $m$th root of $2$ has no rational $r$th power for $0 < r < m$.
:::

::problem x.ring.factoring.sixty-four
