---
id: dev.ring.factoring.quartic.which-pairs
title: Which roots belong together?
status: draft
commission: the reading "which-roots-belong-together" of the inquiry "polynomials" in docs/proposals/levels/designs/polynomials.yaml (issue 1597)
mathematics: dev.ring.factoring.quartic.which-pairs/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The polynomial $X^4 + 4$ has no real root, because $x^4 + 4 \ge 4$ for every real number $x$. And yet

$$X^4 + 4 = (X^2 - 2X + 2)(X^2 + 2X + 2) .$$

Multiply out: the right side is $(X^2 + 2)^2 - (2X)^2$.

What about $X^4 + 1$? Is it a product of two polynomials of positive degree with rational coefficients?

:::write guess line
What do you think, and why? One line.
:::

## No root, no factor?

A root $r$ of a polynomial $f$ in a field [gives a factor $X - r$][^line]. Conversely, a factor $aX + b$ of degree $1$, with $a \ne 0$, has the root $-\tfrac ba$. So to have a root is to have a factor of degree $1$.

[^line]: Divide $f$ by $X - r$ with remainder. The remainder is a constant, and putting in $r$ shows that it is $f(r)$. A *field* is a commutative ring with $1 \ne 0$ in which one can divide by everything except $0$.

We say that a polynomial *splits* over a field if it is [a product of two polynomials of positive degree][^split] with coefficients from this field. If it has positive degree and does not split, it is called *irreducible*.

[^split]: Many books use the word only for a product of factors of degree $1$.

:::pause
Let $f$ have degree $2$ or $3$ and no root in the field $K$. Why is it irreducible over $K$? Where does the argument stop in degree $4$?
+++
If $f = gh$ and both degrees are positive, they add up to $2$ or $3$. So one of them is $1$, and $f$ has a root. But $4 = 2 + 2$. In degree $4$ there may be two factors of degree $2$, and none of them needs a root.

Conversely, if $f$ has a root $r$, it is $X - r$ times a polynomial of degree $1$ or $2$, so it splits.
:::

:::atom ring.reduction.quadratic | The root test in degree two
A polynomial of degree $2$ over a field is irreducible if and only if it has no root in this field.
:::

:::atom ring.reduction.cubic | The root test in degree three
A polynomial of degree $3$ over a field is irreducible if and only if it has no root in this field.
:::

Now $X^4 + 1$ has no real root either, since $x^4 + 1 \ge 1$. So we have to look for factors of degree $2$. But where?

## Draw the roots

Look at all complex roots at once. We use that [over the complex numbers every polynomial of positive degree is a constant times a product of factors $X - r$][^fund], where $r$ runs through the roots. A root may be repeated. Then all factorisations can be seen at once. If $f = gh$ over the complex numbers, then the factors $X - r$ of $f$ are divided between $g$ and $h$. [There is no other way to factor $f$][^unique], up to constants.

[^fund]: This is the [fundamental theorem of algebra](/atom/ana.complex.fundamental-algebra).

[^unique]: The factorisation of a polynomial over a field into irreducible ones is unique, up to order and constants. And the factors $X - r$ are irreducible. [Here is the reason](/read/dev.ring.factors.pid-unique.two-halves).

So, up to constants, *a factorisation is a grouping of the roots*. If a factor has rational coefficients, we may divide it by its leading coefficient. So the groups that are allowed over the rational numbers are those for which the product of the $X - r$ has rational coefficients.

The roots of $X^4 + 4$ are $1 + i$, $1 - i$, $-1 + i$ and $-1 - i$, since $(1 + i)^2 = 2i$ and $(2i)^2 = -4$. [They are the corners of a square][^square]. The four corners can be joined in two pairs in three ways.

[^square]: ![square]
  The four roots of $X^4 + 4$, joined in pairs in three ways. The grey lines are the real and the imaginary axis.

:::pause
Join $1 + i$ to each of the other three. Calculate $(X - r)(X - s)$ each time. One pairing gives the factorisation from the beginning. Which numbers that are not rational appear in the two others?
+++
- With $1 - i$: the sum is $2$ and the product is $2$. We get $X^2 - 2X + 2$.
- With $-1 + i$: the sum is $2i$ and the product is $(i + 1)(i - 1) = -2$. We get $X^2 - 2iX - 2$.
- With $-1 - i$: the sum is $0$ and the product is $-(1 + i)^2 = -2i$. We get $X^2 - 2i$.

The first is the one from the beginning. Its partner is $X^2 + 2X + 2$. The others need $i$.
:::

The roots of $X^4 + 1$ are $\tfrac1{\sqrt2}(\pm1 \pm i)$, since dividing $r$ by $\sqrt2$ divides $r^4$ by $4$. So the sums are divided by $\sqrt2$ and the products by $2$. The three pairings give

$$\begin{aligned} X^4 + 1 = {}&(X^2 - \sqrt2X + 1) \\ &\cdot (X^2 + \sqrt2X + 1) \\ = {}&(X^2 - \sqrt2\,iX - 1) \\ &\cdot (X^2 + \sqrt2\,iX - 1) \\ = {}&(X^2 - i)(X^2 + i) . \end{aligned}$$

The first needs $\sqrt2$, the second $\sqrt2\,i$, which is a square root of $-2$, and the third a square root of $-1$. None of these is a rational number. And no root is rational, which excludes groups of one and of three roots. So $X^4 + 1$ is irreducible over the rational numbers.

:::recall guess
Compare with your guess. In $X^4 + 4$ the roots are $\sqrt2$ times larger, and the sum of the first pair is $\sqrt2 \cdot \sqrt2 = 2$.
:::

::drills roots

::live ring-factoring/own-pairs show=roots

## Over any field

What about other fields, such as [$\mathbb{F}_7$][^fp]? There we cannot draw. But we can compare coefficients. Let $K$ be a field and $c$ in $K$. If $X^4 + c$ is a product of two polynomials of degree $2$, we may divide each by its leading coefficient, because the product of these two is $1$. So let

$$X^4 + c = (X^2 + uX + v)(X^2 + u'X + w)$$

with $u, u', v, w$ in $K$.

[^fp]: For a prime $p$ the remainders $0, 1, \dots, p - 1$ on division by $p$ form a field $\mathbb{F}_p$. A prime that divides a product divides a factor, so a product of two remainders other than $0$ is not $0$. [Why this is enough](/read/dev.fld.extensions.finite-domain.room-to-divide).

:::pause
Compare the coefficients at $X^3$, $X^2$, $X$ and $1$. What follows if $u = 0$, and what if $u \ne 0$?
+++
At $X^3$ stands $u + u' = 0$. So $u' = -u$, and then the others are
$$v + w = u^2, \quad u(w - v) = 0, \quad vw = c .$$
If $u = 0$, then $w = -v$, and $c = -v^2$. If $u \ne 0$, then $w = v$ and $2v = u^2$, and $c = v^2$.
:::

In the second case $2v = u^2 \ne 0$, so $2$ is not $0$ in $K$, and we can divide by it. Put $b = \tfrac u2$. Then $v = 2b^2$ and $c = 4b^4$. If the polynomial has a factor of degree $1$, it has a root $r$, and $c = -r^4 = -(r^2)^2$. This is the first case again.

:::atom ring.factoring.quartic | When does $X^4 + c$ split?
Let $K$ be a field and $c \in K$. The polynomial $X^4 + c$ is a product of two polynomials of positive degree with coefficients in $K$ if and only if

(a) $c = -s^2$ for some $s \in K$, and then $X^4 + c = (X^2 - s)(X^2 + s)$, or

(b) $c = 4b^4$ for some $b \in K$, and then $X^4 + c$ is the product of $X^2 - 2bX + 2b^2$ and $X^2 + 2bX + 2b^2$.

In particular $X^4 + 1$ splits over $K$ if and only if one of the elements $-1$, $2$, $-2$ is a square in $K$.
:::

For $c = 1$ the first case says that $-1$ is a square. In the second, $4b^4 = 1$ gives $2b^2 = \pm1$, and $(2b)^2$ is $2$ or $-2$. Conversely let $t^2$ be $2$ or $-2$. If $2 \ne 0$, take $b = \tfrac t2$. Then $4b^4 = \tfrac{t^4}4 = 1$. If $2 = 0$, then $-1 = 1$ is a square.

In the picture there were three pairings, and here are only two cases. Joining opposite corners is case (a). The two other pairings are both case (b). Over the complex numbers $(ib)^4 = b^4$. So one may pass from $b$ to $ib$, and this exchanges the two.

::proofs three-numbers

:::pause
Write $X^4 + 1$ as a product of two polynomials of degree $2$ over $\mathbb{F}_3$, over $\mathbb{F}_5$ and over $\mathbb{F}_7$. Which of $-1$, $2$, $-2$ is a square there? *Hint:* in case (b) the factors are $X^2 \pm tX + \tfrac{t^2}2$ with $t = 2b$.
+++
Over $\mathbb{F}_3$ we have $-2 = 1 = 1^2$, and $X^4 + 1 = (X^2 + X - 1)(X^2 - X - 1)$. Multiply out: $(X^2 - 1)^2 - X^2 = X^4 - 3X^2 + 1$.

Over $\mathbb{F}_5$ we have $-1 = 4 = 2^2$, and $X^4 + 1 = (X^2 - 2)(X^2 + 2)$, because $-4 = 1$.

Over $\mathbb{F}_7$ we have $2 = 3^2$, and $X^4 + 1 = (X^2 - 3X + 1)(X^2 + 3X + 1)$, because $(X^2 + 1)^2 - 9X^2 = X^4 - 7X^2 + 1$.

The squares other than $0$ are $1$ modulo $3$, then $1, 4$ modulo $5$, and $1, 2, 4$ modulo $7$. So each time only one of the three numbers is a square.
:::

It splits each time, though it does not over the rational numbers.

::drills fields

::live ring-factoring/own-pairs show=fields

:::write whole-proof proof | One polynomial, two fields, from memory
Prove that $X^4 + 1$ is not a product of two polynomials of positive degree with rational coefficients. Then find all ways to write it as a product of two such polynomials with real coefficients and leading coefficient $1$.
+++ hint
First exclude real roots. Then write down two factors of degree $2$ and compare coefficients.
+++
For real $x$ we have $x^4 + 1 \ge 1$. So there is no real root, and no real factor of degree $1$. By the degrees, two factors of positive degree both have degree $2$. We may divide by constants and take both with leading coefficient $1$:
$$X^4 + 1 = (X^2 + uX + v)(X^2 + u'X + w) .$$
The coefficient at $X^3$ gives $u' = -u$. The others give $v + w = u^2$ and $u(w - v) = 0$ and $vw = 1$.

If $u = 0$, then $w = -v$ and $-v^2 = 1$, which is impossible for real $v$. So $u \ne 0$, and $v = w$ with $v^2 = 1$ and $2v = u^2 > 0$. So $v = 1$ and $u = \pm\sqrt2$.

So with real coefficients there is only $(X^2 - \sqrt2X + 1)(X^2 + \sqrt2X + 1)$, up to the order. As $\sqrt2$ is not rational, there is no factorisation with rational coefficients.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In degree $2$ and $3$ a polynomial over a field without a root in this field cannot be split. In degree $4$ it may be a product of two polynomials of degree $2$.
- Over the complex numbers a factorisation is, up to constants, a grouping of the roots. The question is which groups have a product with coefficients in the given field.
- Whether a polynomial is irreducible depends on the field. $X^4 + 1$ splits over the real numbers and not over the rational ones.
- Where one cannot draw the roots, one can still compare coefficients.
:::

## Problems

:::write prime-values proof | Fourth powers and primes
For which whole numbers $n \ge 1$ is $n^4 + 4$ a prime number? For which $n \ge 1$ is $n^4 + 4^n$ a prime number?
+++ hint
Put $X = n$ into a factorisation. When is a factor equal to $1$?
+++ hint
For the second question let $n$ be odd. Then $4^n = 4 \cdot b^4$ for some whole number $b$.
+++
We have $n^4 + 4 = (n^2 - 2n + 2)(n^2 + 2n + 2) = \bigl((n - 1)^2 + 1\bigr)\bigl((n + 1)^2 + 1\bigr)$. The second factor is at least $5$. The first is $1$ only for $n = 1$. So for $n \ge 2$ the number is not prime, and for $n = 1$ it is $5$.

If $n$ is even, then $n^4 + 4^n$ is even and greater than $2$, so it is not prime. Let $n = 2k + 1$. Then $4^n = 4 \cdot 4^{2k} = 4b^4$ with $b = 2^k$. So
$$n^4 + 4^n = \bigl((n - b)^2 + b^2\bigr)\bigl((n + b)^2 + b^2\bigr) .$$
The second factor is greater than $1$. The first is $1$ only if $b = 1$ and $n = b$, so for $k = 0$ and $n = 1$. Then the number is $5$. So again only $n = 1$ gives a prime.
:::

:::write four-real-roots proof | Four roots on a line
Let $f = X^4 - 10X^2 + 1$. Show that its roots are the four real numbers $\pm\sqrt2 \pm \sqrt3$. Join them in pairs in three ways, write down the three factorisations, and decide whether $f$ is irreducible over the rational numbers. Over which of the fields $\mathbb{Q}(\sqrt2)$, $\mathbb{Q}(\sqrt3)$, $\mathbb{Q}(\sqrt5)$ does it split? Here $\mathbb{Q}(\sqrt d)$ is the field of all $x + y\sqrt d$ with rational $x$ and $y$.
+++ hint
$(\sqrt2 + \sqrt3)^2 = 5 + 2\sqrt6$.
+++
The square of $\pm\sqrt2 \pm \sqrt3$ is $5 + 2\sqrt6$ if the two signs agree, and otherwise $5 - 2\sqrt6$. These two numbers are the roots of $Y^2 - 10Y + 1$. So the four numbers are roots of $f$. They are different, and $f$ has at most four roots. So these are all. Let $r = \sqrt2 + \sqrt3$.

- $r$ with $\sqrt2 - \sqrt3$: the sum is $2\sqrt2$ and the product is $2 - 3 = -1$. This gives $(X^2 - 2\sqrt2X - 1)(X^2 + 2\sqrt2X - 1)$.
- $r$ with $-\sqrt2 + \sqrt3$: the sum is $2\sqrt3$ and the product is $1$. This gives $(X^2 - 2\sqrt3X + 1)(X^2 + 2\sqrt3X + 1)$.
- $r$ with $-r$: this gives $(X^2 - 5 - 2\sqrt6)(X^2 - 5 + 2\sqrt6)$.

No root is rational, since its square $5 \pm 2\sqrt6$ is not. And no pairing has rational coefficients. So $f$ is irreducible over the rational numbers.

Over $\mathbb{Q}(\sqrt2)$ the first pairing works, and over $\mathbb{Q}(\sqrt3)$ the second. Over $\mathbb{Q}(\sqrt5)$ none works, since $\sqrt2$, $\sqrt3$ and $\sqrt6$ do not lie in this field: if $(x + y\sqrt5)^2 = d$ with rational $x$ and $y$, then $xy = 0$, so $x^2 = d$ or $5y^2 = d$, and neither $d$ nor $\tfrac d5$ is the square of a rational number for $d = 2, 3, 6$. There is no root either, because the square of a root is $5 \pm 2\sqrt6$, and with it the field would contain $\sqrt6$. So $f$ stays irreducible there.
:::
