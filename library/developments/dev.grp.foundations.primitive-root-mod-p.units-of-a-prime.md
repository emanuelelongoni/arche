---
id: dev.grp.foundations.primitive-root-mod-p.units-of-a-prime
title: Why are the units modulo a prime cyclic?
status: draft
commission: units-prime in docs/proposals/levels/designs/cyclic.yaml
purpose: >-
  For a reader who knows that a finite group with few solutions of x^d = e is cyclic: why polynomials have few roots
  modulo a prime, why therefore the units modulo a prime have one generator, and where primality is used.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.foundations.cyclic-by-counting, capability: apply}
  - {atom: grp.foundations.generator-test, capability: apply}
  - {atom: grp.foundations.totient, capability: apply}
  - {atom: grp.zoo.units-mod-n, capability: apply}
---

Modulo $7$ the powers of $3$ are [$3, 2, 6, 4, 5, 1$][^powers]. Every residue except $0$ occurs. So multiplication of these residues is only addition in disguise: to multiply $3^a$ by $3^b$, add the exponents modulo $6$.

[^powers]: ![powers]
  The powers of $3$ modulo $7$. The number inside is the exponent.

Modulo $8$ there are the four units $1, 3, 5, 7$, and [the square of each of them is $1$][^eight]. So the powers of a unit are at most two different numbers. No unit gives all the others.

[^eight]: ![eight]
  The units modulo $8$. An arrow leads from a unit to its square. All squares are $1$.

What is so good about $7$?

:::write guess short | A guess
Which property of $7$ could be the reason? Say what you expect modulo $5$, $6$, $9$ and $12$: is there a unit such that every unit is one of its powers? Two or three trials are enough.
:::

## Too many solutions

A finite group with $n$ elements is cyclic if the equation $x^d = 1$ never has more than $d$ solutions, for every divisor $d$ of $n$. Modulo $8$ the equation $x^2 = 1$ has four solutions. Can this happen modulo $7$?

:::pause
Let $x^2 = 1$ modulo $7$. Show that $x$ is $1$ or $-1$. Then try the same modulo $8$, with $x = 3$.
+++
The number $x^2 - 1 = (x - 1)(x + 1)$ is divisible by $7$. As $7$ is prime, it divides one of the two factors. So $x = 1$ or $x = -1$ modulo $7$.

Modulo $8$ and for $x = 3$ we have $(3 - 1)(3 + 1) = 2 \cdot 4 = 8$. The product is divisible by $8$, but neither factor is.
:::

Here primality was used in one place: if a prime divides a product, it divides one of the factors. In other words, modulo a prime [a product is $0$ only if one of the factors is $0$][^zeros]. We now do the same for every polynomial.

[^zeros]: ![zeros]
  The products $xy$ modulo $7$ on the left and modulo $8$ on the right, without $x = 0$ and $y = 0$; $x$ goes to the right and $y$ downwards. A dark dot is a product that is $0$.

::drills squares-that-are-one

## Few roots

Let $f(X) = c_dX^d + \cdots + c_1X + c_0$ be a polynomial with integer coefficients. Let $p$ be a prime. We look for the residues $x$ modulo $p$ with $f(x) = 0$ modulo $p$. One has to be careful with the degree. All values of the polynomial $7X$ are $0$ modulo $7$, although its degree is $1$. So we first leave out the terms whose coefficients are $0$ modulo $p$.

:::atom grp.foundations.root-bound-mod-p | At most as many roots as the degree
Let $p$ be a prime, and let $f$ be a polynomial of degree $d$ whose leading coefficient is not divisible by $p$. Then at most $d$ residues $x$ modulo $p$ satisfy $f(x) = 0$ modulo $p$.
:::

:::atom grp.foundations.root-bound-mod-p.proof-split-off-one-root | Split off a root
We use induction on $d$. For $d = 0$ the polynomial is a constant that is not $0$ modulo $p$, and it has no roots.

Let $d \ge 1$. If $f$ has no root, there is nothing to show. Otherwise let $r$ be a root. For every $k \ge 1$

$$x^k - r^k = (x - r)(x^{k-1} + x^{k-2}r + \cdots + r^{k-1}) .$$

Multiply by the coefficient $c_k$ of $f$ and add over all $k$. This gives

$$f(x) - f(r) = (x - r)\,q(x)$$

with a polynomial $q$ of degree $d - 1$. It has the same leading coefficient as $f$.

Now let $x$ be another root. Then $(x - r)\,q(x) = 0$ modulo $p$, and $x - r$ is not $0$. As $p$ is prime, $q(x) = 0$. So all other roots of $f$ are roots of $q$. By induction there are at most $d - 1$ of them. Together with $r$ these are at most $d$.
:::

::live grp-foundations/own-roots

::drills few-roots

Now the rest is short.

:::atom grp.foundations.primitive-root-mod-p | The units modulo a prime
Let $p$ be a prime. The $p - 1$ units modulo $p$ form a cyclic group. A generator is called a *primitive root* modulo $p$, and there are $\varphi(p - 1)$ of them.
:::

:::pause
Prove that the group is cyclic.
+++
Let $d$ be a divisor of $p - 1$. The units with $x^d = 1$ are roots of the polynomial $X^d - 1$. Its degree is $d$ and its leading coefficient is $1$. So there are [at most $d$ of them][^solutions]. A finite group in which this holds for every divisor $d$ of the number of its elements is cyclic.
:::

[^solutions]: ![solutions]
  The units modulo $13$ with $x^d = 1$, one row for each divisor $d$ of $12$. In the row of $d$ there are $d$ dark dots and never more.

:::recall guess
Modulo $5$, $6$ and $9$ there is such a unit: $2$, $5$ and $2$. Modulo $12$ there is none, for all four squares are $1$. So a prime is always good, but some other numbers are good as well.
:::

The proof does not say which number is a primitive root. No simple formula for one is known. But a number that is given can be tested quickly, if one knows the primes that divide $p - 1$.

:::atom grp.foundations.eg-generators-mod-small-primes | Looking for a primitive root
To test a number $g$ that is not divisible by $p$, compute $g^{(p-1)/q}$ for the primes $q$ that divide $p - 1$. None of these powers may be $1$. This is enough: the order of $g$ divides $p - 1$, and a proper divisor of $p - 1$ divides one of the numbers $\frac{p-1}{q}$.

- Modulo $11$ the exponents are $5$ and $2$. We have $2^5 = 32 = 10$ and $2^2 = 4$. So $2$ is a primitive root.
- Modulo $17$ the only exponent is $8$. We have $2^4 = 16 = -1$, so $2^8 = 1$, and $2$ fails. But $3^4 = 81 = 13 = -4$, so $3^8 = 16 = -1$. So $3$ is a primitive root.
:::

:::pause
How many primitive roots are there modulo $11$? Find them all from the one that you know.
+++
There are $\varphi(10) = 4$. They are the powers $2^k$ for which $k$ has no common divisor with $10$ except $1$: $2^1 = 2$, $2^3 = 8$, $2^7 = 7$ and $2^9 = 6$.
:::

::live grp-foundations/own-generator first=19 others=4

::drills one-generates

With a primitive root, a question about products becomes a question about sums. For instance, which units modulo $p$ are squares? In the exponents, squaring is doubling. Two of the problems below begin here.

## Other number systems

What did we use about the residues modulo $p$? They can be added, subtracted and multiplied, with the usual laws. And a product is $0$ only if one of the factors is $0$. A system in which moreover $1 \neq 0$ and every element except $0$ has an inverse is called a *field*. The rational, the real and the complex numbers are fields, and so are the residues modulo a prime. In every field the bound on the roots holds, with the same proof.

:::atom grp.abelian.finite-subgroup-of-field-cyclic | Finite groups in a field
Let $F$ be a field, and let $G$ be a finite group whose elements are nonzero elements of $F$, with the multiplication of $F$. Then $G$ is cyclic.
:::

:::atom grp.abelian.finite-subgroup-of-field-cyclic.proof-count-solutions | The same proof
For every $d \ge 1$, the elements of $G$ with $x^d = 1$ are roots of $X^d - 1$. So there are at most $d$ of them, and $G$ is cyclic.
:::

:::atom grp.foundations.eg-units-of-the-field-with-nine-elements | A field with nine elements
Take all $a + bi$ with $a$ and $b$ modulo $3$, and compute with $i^2 = -1$. This is a field. If $a$ and $b$ are not both $0$, then $a^2 + b^2$ is $1$ or $2$ modulo $3$, for the square of $1$ or $2$ is $1$. So one can divide by $a + bi$ as with complex numbers.

The eight nonzero elements form a cyclic group. One generator is $1 + i$. Its powers run [through all eight][^nine]. For $(1 + i)^2 = 2i$ and $(1 + i)^4 = (2i)^2 = -4 = 2$, and this is not $1$. As $2$ is the only prime that divides $8$, no other power need be tested.
:::

[^nine]: ![nine]
  The field with nine elements, with $a$ to the right and $b$ upwards. Each nonzero element carries its exponent as a power of $1 + i$.

:::pause
Is $i$ a generator too? And $2 + i$? Use the picture.
+++
Here $i$ is the sixth power of $1 + i$, and $6$ and $8$ have the common divisor $2$. So $i$ is not a generator. Indeed $i^4 = 1$. But $2 + i$ is the seventh power, and $7$ and $8$ have no common divisor except $1$. So it is a generator.
:::

## Where the proof breaks

The proof used that a product is $0$ only if a factor is. In the identity for $x^k - r^k$ it used also that $xr = rx$. Without either the theorem can fail.

:::atom grp.foundations.false-units-mod-n-cyclic | Without the prime
*"The units modulo $n$ form a cyclic group for every $n$."*

This is true for $n = 1, \ldots, 7$, but not for $n = 8$. The proof breaks where one concludes from $(x - r)\,q(x) = 0$ that one of the factors is $0$.
:::

For $n = 4$ and $n = 6$ the same step is not allowed either, and yet the units form a cyclic group. When a proof fails, the statement may still be true.

:::atom grp.foundations.false-finite-subgroup-of-division-ring | Without the commutative law
*"If in a number system every element except $0$ has an inverse, then every finite group of nonzero elements is cyclic."*

The quaternions are the numbers $a + bi + cj + dk$ with real $a, b, c, d$, where $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$. Every element except $0$ has an inverse. But the group $\lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ is not cyclic, since $ij \neq ji$. The polynomial $X^2 + 1$ has six roots in it.
:::

:::pause
See how the identity fails for the quaternions. Take $f(X) = X^2 + 1$ and the root $r = i$, and put in $x = j$.
+++
The identity would say that $j^2 - i^2 = (j - i)(j + i)$. But

$$(j - i)(j + i) = j^2 + ji - ij - i^2 = ji - ij = -2k .$$

And $j^2 - i^2 = 0$.
:::

::drills must-be-cyclic

## What to take with you

- To show that a finite group is cyclic, it can be enough to show that some equations have few solutions. Look for something that bounds their number, such as the degree of a polynomial.
- Split off one root at a time. If numbers commute and a product is $0$ only when a factor is, a polynomial other than $0$ has at most as many roots as its degree.
- When a proof uses a hypothesis, find the exact line. Then try an example without the hypothesis, and see what happens in this line.

:::write whole-proof proof | Both steps from memory
Let $p$ be a prime.

(a) Let $f$ be a polynomial of degree $d$ with integer coefficients, whose leading coefficient is not divisible by $p$. Prove that $f(x) = 0$ modulo $p$ for at most $d$ residues $x$ modulo $p$.

(b) Prove that the units modulo $p$ form a cyclic group. You may use that a finite group with $n$ elements is cyclic if for every divisor $d$ of $n$ the equation $x^d = 1$ has at most $d$ solutions in it.
+++ hint
In (a) use induction on $d$. If $r$ is a root, write $f(x) - f(r)$ as a product with the factor $x - r$.
+++
(a) A constant that is not $0$ modulo $p$ has no root. Let $d \ge 1$, and let $r$ be a root; if there is none, we are done. Since $x^k - r^k$ is $x - r$ times a polynomial in $x$ of degree $k - 1$ with leading coefficient $1$, we get $f(x) - f(r) = (x - r)\,q(x)$, where $q$ has degree $d - 1$ and the same leading coefficient as $f$. Let $x$ be another root. Then $(x - r)\,q(x)$ is divisible by $p$, but $x - r$ is not. As $p$ is prime, $q(x) = 0$ modulo $p$. By induction $q$ has at most $d - 1$ roots. So $f$ has at most $d$.

(b) There are $p - 1$ units. Let $d$ be a divisor of $p - 1$. The units with $x^d = 1$ are roots of $X^d - 1$, whose leading coefficient is $1$. By (a) there are at most $d$ of them. So the group is cyclic.
:::

## Problems

::problem x.grp.foundations.cyclic-by-counting.10

::problem x.grp.foundations.cyclic-by-counting.11

::problem x.grp.foundations.cyclic-by-counting.13
