---
id: dev.ring.factoring.x-itself.two-sheets
title: Can X itself be a product?
status: draft
commission: the reading "x-itself" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.x-itself.two-sheets/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

$X$ is the simplest polynomial that is not a constant. It seems that nothing could be inside it. But multiply these two, and calculate with the coefficients modulo $6$:

$$\begin{aligned} (3X + 4)(4X + 3) &= 12X^2 + 25X + 12 \\ &= X . \end{aligned}$$

:::write guess line
Is this a real factorisation, or is one of the two factors only a hidden unit? One line.
:::

## Why it should be impossible

Let us try to prove that $X$ is not a product. We expect: *degrees add in products*. So if $X = fg$, one factor has degree $1$ and the other has degree $0$. The constant divides all coefficients of $X$, so it divides $1$, and it is a unit.

:::pause
Where does this fail modulo $6$?
+++
The factors have the degrees $1$ and $1$, and the product has degree $1$. The leading coefficients are $3$ and $4$, and their product is $12 = 0$. So the term with $X^2$ disappears.
:::

So the argument needs that a product of two elements other than $0$ is not $0$. In an *integral domain* this is true.

:::atom ring.poly.product-degree | Degrees add over an integral domain
Let $R$ be an integral domain. For all polynomials $f, g \ne 0$ with coefficients in $R$ the degree of $fg$ is the sum of the degrees of $f$ and $g$.
:::

So over an integral domain $X$ is no product of two nonunits. For the same reason [the units of $R[X]$ are the units of $R$][^units].

[^units]: If $fg = 1$, both degrees are $0$. Here $R[X]$ is the ring of the polynomials with coefficients in $R$.

Modulo $6$ we have to look more carefully. Is $3X + 4$ perhaps a unit?

:::pause
Calculate modulo $2$ and modulo $3$ instead of modulo $6$. What becomes of $3X + 4$ and of $4X + 3$? Is one of them a unit modulo $6$?
+++
Modulo $2$ they become $X$ and $1$. Modulo $3$ they become $1$ and $X$. If $3X + 4$ had an inverse modulo $6$, its remainder $X$ modulo $2$ would have an inverse, too. But modulo $2$ there is an integral domain, and $X$ is no unit. In the same way $4X + 3$ is no unit, by looking modulo $3$.
:::

So the factorisation is real. And now one sees [how it was made][^sheets]. A remainder modulo $6$ is a pair of a remainder modulo $2$ and one modulo $3$. So a polynomial modulo $6$ is [a pair of polynomials, one on each sheet][^crt].

[^sheets]: ![sheets]
  The polynomials on the two sheets. Multiply the two entries in each row. The product is $X$ on both sheets.

[^crt]: This is the Chinese remainder theorem, applied to each coefficient. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

$$(X, X) = (X, 1) \cdot (1, X) .$$

:::recall guess
Compare with your guess.
:::

::drills sheets

## A trace of the splitting

If a ring consists of two sheets, $X$ is a product. Is this the only way? Suppose that $X = fg$ over some commutative ring $R$ with $1 \ne 0$. We look for the sheets in the coefficients.

Two sheets can be recognised by an element that is $1$ on one of them and $0$ on the other. Such an element is equal to its own square. [An element $e$ with $e^2 = e$][^idem] is called *idempotent*. The elements $0$ and $1$ are always idempotent, and if $e$ is, so is $1 - e$.

:::aloud
$e^2 = e$ | e squared equals e
:::

[^idem]: [What inside a ring shows that it is a product?](/read/dev.ring.splitting.idempotent.one-element) If $e$ is idempotent, $R$ splits into the multiples of $e$ and the multiples of $1 - e$.

:::pause
Which remainders modulo $6$ are idempotent? Which are they on the two sheets?
+++
$0$, $1$, $3$ and $4$, since $9 = 3$ and $16 = 4$. On the sheets modulo $2$ and $3$ the number $3$ is $(1, 0)$ and $4$ is $(0, 1)$.
:::

Now let $X = fg$ with

$$\begin{aligned} f &= a + a'X + \cdots , \\ g &= b + b'X + \cdots . \end{aligned}$$

:::pause
Compare the constant terms and the coefficients of $X$. Then show that $e = ab'$ is idempotent.
+++
The constant terms give $ab = 0$. The coefficients of $X$ give $ab' + a'b = 1$. So $1 - e = a'b$, and $e(1 - e) = ab' \cdot a'b = 0$, because $ab = 0$. So $e^2 = e$.
:::

For $f = 3X + 4$ and $g = 4X + 3$ this is $e = 4 \cdot 4 = 16 = 4$.

What if $e$ is $1$? Then $ab' = 1$, so $a$ is a unit. From $ab = 0$ follows $b = 0$. So $g = Xg_1$ and $X = X \cdot fg_1$. Hence $fg_1 = 1$, and $f$ is a unit. If $e = 0$, then $1 - e = a'b = 1$, and by exchanging the two factors one sees that $g$ is a unit. So a real factorisation of $X$ gives an idempotent element other than $0$ and $1$.

:::pause
Now go back. Let $e$ be idempotent and not $0$ or $1$. Find a factorisation of $X$. *Hint:* on the sheet where $e = 1$ let the first factor be $X$ and the second $1$. On the other sheet exchange them.
+++
$$X = \bigl(eX + (1 - e)\bigr)\bigl((1 - e)X + e\bigr) .$$
Multiply out. The coefficients of $X^2$ and the constant term are $e(1 - e) = 0$. The coefficient of $X$ is $e^2 + (1 - e)^2 = e + (1 - e) = 1$.

The first factor is no unit: if $h$ were its inverse with the constant term $c$, then $(1 - e)c = 1$, and multiplying by $e$ gives $0 = e$. For the second factor one exchanges $e$ and $1 - e$.
:::

:::atom ring.factoring.x-itself | When X is irreducible
Let $R$ be a commutative ring with $1 \ne 0$. In $R[X]$ the element $X$ is irreducible, that is, not a product of two nonunits, if and only if $0$ and $1$ are the only elements $e$ of $R$ with $e^2 = e$.

And $X$ is prime in $R[X]$ if and only if $R$ is an integral domain.
:::

So *the simplest polynomial feels whether the ring of its coefficients splits.*

For the second part recall that $X$ is *prime* if it divides a product only when it divides one of the factors.

:::pause
When does $X$ divide a polynomial? Prove the second part of the box.
+++
$X$ divides $f$ exactly if the constant term of $f$ is $0$. The constant term of $fg$ is the product of the constant terms $a$ and $b$. So $X$ is prime exactly if $ab = 0$ implies $a = 0$ or $b = 0$, for all $a$ and $b$ in $R$. As $1 \ne 0$, this says that $R$ is an integral domain.
:::

## One sheet, and still not everything is well

Modulo $4$ the only idempotent elements are $0$ and $1$, since $2^2 = 0$ and $3^2 = 1$. So there $X$ is irreducible. Is everything as usual?

:::pause
Calculate $(X + 2)^2$ and $(1 + 2X)^2$ modulo $4$. What do you see?
+++
$(X + 2)^2 = X^2 + 4X + 4 = X^2$, and $(1 + 2X)^2 = 1 + 4X + 4X^2 = 1$.
:::

So $X \cdot X = (X + 2)(X + 2)$. Both $X$ and $X + 2$ are irreducible, because replacing $X$ by $X + 2$ respects sums and products and can be undone. And $X + 2$ is not a unit times $X$, because its constant term is not $0$. *So factorisation is not unique modulo $4$, although $X$ is irreducible.* And there is a unit that is not a constant.

:::atom ring.poly.involution | A unit with a letter in it
Modulo $4$ the polynomial $1 + 2X$ has degree $1$, and its square is $1$.
:::

Here the reason is not a second sheet. The element $2$ is not $0$, but its square is. On a sheet over an integral domain there is no such element.

:::pause
For which $n \ge 2$ is $X$ irreducible modulo $n$?
+++
Exactly if $n$ is a power of a prime number. If $n = km$ with coprime $k, m > 1$, the remainders modulo $n$ are pairs, and $(1, 0)$ is an idempotent element other than $0$ and $1$.

Let $n = p^r$ and $e^2 = e$ modulo $n$. Then $p^r$ divides $e(e - 1)$. Only one of the two neighbours $e$ and $e - 1$ can be divisible by $p$. So $p^r$ divides this one, and $e$ is $0$ or $1$ modulo $n$.
:::

::drills idempotents

::live ring-factoring/own-sheets

:::write whole-proof proof | The hidden idempotent, from memory
Let $R$ be a commutative ring with $1 \ne 0$, and suppose that $0$ and $1$ are the only elements $e$ of $R$ with $e^2 = e$. Prove that $X$ is not a product of two nonunits in $R[X]$.
+++ hint
Let $a$ and $b$ be the constant terms, and $a'$ and $b'$ the coefficients of $X$. Look at $ab'$.
+++
Let $X = fg$ with $f = a + a'X + \cdots$ and $g = b + b'X + \cdots$. Comparing coefficients gives $ab = 0$ and $ab' + a'b = 1$. Let $e = ab'$. Then $1 - e = a'b$ and $e(1 - e) = ab'a'b = (ab)a'b' = 0$. So $e^2 = e$, and $e$ is $0$ or $1$.

If $e = 1$, then $ab' = 1$. Multiplying $ab = 0$ by $b'$ gives $b = 0$. So $g = Xg_1$ with a polynomial $g_1$, and $X = Xfg_1$. Comparing coefficients gives $fg_1 = 1$. So $f$ is a unit.

If $e = 0$, then $a'b = 1$. Exchange the roles of $f$ and $g$: now $g$ is a unit.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Degrees add in products if the coefficients come from an integral domain. Otherwise the leading terms can cancel to $0$.
- Over a commutative ring with $1 \ne 0$ the polynomial $X$ is a product of two nonunits exactly if there is an element $e$ other than $0$ and $1$ with $e^2 = e$.
- $X$ is prime in $R[X]$ exactly if $R$ is an integral domain.
- Modulo $n \ge 2$ the polynomial $X$ is irreducible exactly if $n$ is a power of a prime number. Modulo $4$ factorisation is still not unique.
:::

## Problems

:::write connected proof | A polynomial that sees whether a space is in one piece
Let $S$ be a nonempty set of real numbers, and let $C(S)$ be the ring of all continuous functions from $S$ to the real numbers. One adds and multiplies the values.

(a) Which functions $e$ in $C(S)$ satisfy $e^2 = e$?

(b) Let $S = [0, 1]$. Show that $X$ is irreducible in the ring of polynomials with coefficients in $C(S)$. Is it prime?

(c) Let $S$ consist of the two intervals $[0, 1]$ and $[2, 3]$. Write $X$ as a product of two nonunits.

(d) For which sets $S$ is $X$ irreducible? Say it in words about $S$.
+++ hint
In (b) use the intermediate value theorem. For the question on prime look for two functions other than $0$ whose product is $0$.
+++
(a) For each $x$ the real number $e(x)$ satisfies $e(x)^2 = e(x)$, so it is $0$ or $1$. So these are the continuous functions with only the values $0$ and $1$.

(b) On an interval a continuous function that has the values $0$ and $1$ also has the value $\tfrac12$. So on $[0, 1]$ a function as in (a) is constant, and $0$ and $1$ are the only idempotent elements. So $X$ is irreducible. It is not prime. Let $u(x)$ be the greater one of $x - \tfrac12$ and $0$, and $v(x)$ the greater one of $\tfrac12 - x$ and $0$. Neither function is $0$, but $uv = 0$. So $C(S)$ is not an integral domain.

(c) Let $e$ be $1$ on $[0, 1]$ and $0$ on $[2, 3]$. This function is continuous on $S$. So $X = (eX + 1 - e)((1 - e)X + e)$, and neither factor is a unit. On the first interval the factors are $X$ and $1$, and on the second $1$ and $X$.

(d) $X$ is irreducible exactly if every continuous function on $S$ with only the values $0$ and $1$ is constant. This says that $S$ is *connected*: it cannot be divided into two nonempty parts such that no point of one part is a limit of points of the other. For sets of real numbers this means that $S$ is an interval, where a single point counts as an interval: if a number $c$ between two points of $S$ is missing, let $e$ be $0$ to the left of $c$ and $1$ to the right.
:::
