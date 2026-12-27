---
id: dev.ring.circle.gcd.odd-number
title: When does a greatest common divisor exist?
status: draft
commission: the reading "when-greatest-common-divisor-exist" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.circle.gcd.odd-number/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

To find the greatest common divisor of two things, one collects common factors until none is left. Let us do this in the ring $T$ of [all polynomials in $\cos t$ and $\sin t$ with real coefficients][^T], for

$$\begin{aligned} f &= \sin t \cos t , \\ g &= \sin t\,(\cos t + \sin t - 1) . \end{aligned}$$

[^T]: One may add, subtract and multiply. Each function in $T$ is a sum of a constant and terms $a \cos kt + b \sin kt$, and the largest $k$ that is needed is its *degree*. In products of functions other than $0$ degrees add up, and the units are the constants other than $0$. [More on this ring](/read/dev.ring.circle.degree.three-ways).

Both contain $\sin t$. What is left is $\cos t$ and $\cos t + \sin t - 1$. Both have degree $1$, and they are not proportional: at $t = 0$ one is $1$ and the other is $0$. So only constants divide both of them. We are finished, and the greatest common divisor is $\sin t$.

But $\cos t + \sin t - 1$ also divides both! It is a factor of $g$, and

$$\begin{aligned} \sin t \cos t = \tfrac12 &(\cos t + \sin t - 1) \\ &\cdot (\cos t + \sin t + 1) . \end{aligned}$$

And it does not divide $\sin t$. Had we begun with it, we would have ended somewhere else.

:::write guess line
Which of the two would you call the greatest common divisor? Is there a greater one that contains both? Or is there none? One line.
:::

## What should the word mean?

For whole numbers "greatest" can mean the size. In other rings there may be no size. But in the whole numbers the greatest common divisor has a better property: every common divisor divides it. The common divisors of $60$ and $72$ are $1, 2, 3, 4, 6, 12$ and their negatives, and all of them divide $12$.

:::atom ring.gcd.extrema | Greatest common divisor
Let $a$ and $b$ be elements of an integral domain. An element $d$ is a **greatest common divisor** of $a$ and $b$ if $d$ divides $a$ and $b$, and every common divisor of $a$ and $b$ divides $d$.
:::

If there are two such elements, they divide each other, so [they differ by a unit][^units].

[^units]: [When are two factorisations the same?](/read/dev.ring.factors.associates.forgetting-units) For $60$ and $72$ both $12$ and $-12$ are allowed.

:::pause
Suppose that $d$ is a greatest common divisor of the two functions $f$ and $g$ above. Then $\sin t$ and $\cos t + \sin t - 1$ divide $d$. What degree can $d$ have?
+++
$f$ has degree $2$, so $d$ has degree at most $2$. And $\sin t$ divides $d$, so the degree is at least $1$. If $d$ had degree $1$, both $\sin t$ and $\cos t + \sin t - 1$ would be constants times $d$. But they are not proportional. So $d$ would have degree $2$. Then $f$ and $g$ are constants times $d$, and $f$ and $g$ are proportional. But the quotient $\tfrac fg = \tfrac{\cos t}{\cos t + \sin t - 1}$ is not constant: it is $0$ at $\tfrac{3\pi}2$, and near $\pi$ it is near $\tfrac12$. So $d$ cannot have any degree. There is no such $d$.
:::

So these two functions have no greatest common divisor. This is a proof, but it does not tell the reason.

## Where factorisation is unique

First the good case. Let factorisation into irreducible elements be unique, as for whole numbers. Then the divisors of an element can be read off from its factors.

:::pause
$90 = 2 \cdot 3^2 \cdot 5$ and $84 = 2^2 \cdot 3 \cdot 7$. How do you recognise from the exponents that a number divides both? Which positive one is divided by all the others?
+++
Factorisation is unique. So a divisor of $90$ has only the primes $2$, $3$ and $5$, with exponents at most $1$, $2$ and $1$. A divisor of $84$ has only $2$, $3$ and $7$, with exponents at most $2$, $1$ and $1$. So a common divisor is $\pm2^i3^j$ with $i \le 1$ and $j \le 1$. All these divide $2 \cdot 3 = 6$.
:::

:::atom ring.factors.exponent-gcd | Take the smaller exponents
Let $R$ be an integral domain with unique factorisation. Let $p_1, \dots, p_n$ be irreducible elements, no two of which differ by a unit, and let $a = u\prod p_i^{e_i}$ and $b = v\prod p_i^{f_i}$ with units $u$ and $v$ and exponents $\ge 0$. Then $\prod p_i^{\min(e_i, f_i)}$ is a greatest common divisor of $a$ and $b$.
:::

:::aloud
$\prod p_i^{\min(e_i, f_i)}$ | the product of all p i to the smaller one of e i and f i
:::

So in $T$ unique factorisation must fail. Indeed we saw two different factorisations of $\sin t\cos t$ at the beginning. All four factors have degree $1$, so they are irreducible. But if one allows complex coefficients, every ideal has one generator, and [factorisation becomes unique][^complex]. Let us go there and look back.

[^complex]: [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves)

::drills common

## A function is a list of points

Put $u = e^{it}$. A sum $h = \sum c_ku^k$ with complex $c_k$, where $k$ may be negative, becomes a polynomial in $u$ if one multiplies it by a power of $u$. So it is a constant times a power of $u$ times factors $u - a$ with $a \ne 0$, if it is not $0$. We call these $a$ the [*zeros*][^order] of $h$, and count each as often as its factor occurs. The units are here the functions $cu^k$ with a constant $c \ne 0$ and an integer $k$. So up to units $h$ is a list of points of the plane without $0$.

[^order]: For $t$ real, $u = e^{it}$ lies on the unit circle. So the zeros of $h$ as a function of $t$ are only those zeros $a$ that lie on the circle.

When is such an $h$ real for all real $t$? Let $h^*$ be the function with the complex conjugate values. *Then $h$ is real exactly if $h^* = h$.* On the circle the conjugate of $u$ is $u^{-1}$. So

$$(u - a)^* = u^{-1} - \bar a = -\bar a\,u^{-1}\bigl(u - 1/\bar a\bigr) .$$

:::pause
Let $h^* = h$, and let $a$ be a zero of $h$. Which other zero must $h$ have? For which $a$ is it $a$ itself?
+++
If $u - a$ is a factor of $h$, then $(u - a)^*$ is a factor of $h^* = h$. Up to a unit this is $u - 1/\bar a$. So $1/\bar a$ is a zero too. The same holds for powers of $u - a$, and forming $h^*$ twice gives $h$ back. So both occur equally often. We have $1/\bar a = a$ exactly if $a\bar a = 1$, so if $a$ lies on the circle.
:::

:::aloud
$h^*$ | h star
$1/\bar a$ | one over a bar
:::

So the zeros of a function in $T$ that do not lie on the circle come in pairs. For example, $2 - \cos t$ is never $0$ for real $t$. With $\cos t = \tfrac12(u + u^{-1})$ it is $-\tfrac12u^{-1}(u^2 - 4u + 1)$, and its zeros are $2 + \sqrt3$ and $2 - \sqrt3$. Their product is $1$.

How many zeros are there together? If $h \ne 0$ is in $T$ and has degree $n$, then both $u^n$ and $u^{-n}$ occur in $h$, because their coefficients are conjugate to each other. So $u^nh$ is a polynomial of degree $2n$ in $u$, and $0$ is not a zero of it. Hence $h$ has $2n$ zeros. If we take away the pairs, an even number remains.

:::atom ring.circle.zeros | The zeros of a function in $T$
Let $f \ne 0$ be a function in $T$ of degree $n$. It has $2n$ zeros $a \ne 0$ in the complex plane, counted with multiplicity. The zeros $a$ and $1/\bar a$ occur equally often, and the number of zeros on the circle is even.

Conversely, each list of $2n$ numbers with these properties belongs to a function in $T$, which is unique up to a constant factor. And $f$ divides $g \ne 0$ in $T$ if and only if each zero of $f$ occurs in $g$ at least as often.
:::

That the number is even one can also understand without complex numbers. When $t$ has gone once around, the function is back at its old value, so it has changed its sign an even number of times. And it changes its sign exactly at those zeros that occur an odd number of times. So there is an even number of these, and the others add an even number, too.

:::pause
Let $f, g \ne 0$ be in $T$, and let each zero of $f$ occur in $g$ at least as often. Cancel the factors of $f$ in $g$. This gives $g = hf$, where $h = \sum c_ku^k$ has complex coefficients. Why is $h$ in $T$?
+++
$h^*f = h^*f^* = (hf)^* = g^* = g = hf$. Cancel $f \ne 0$: we get $h^* = h$. For the coefficients of $h$ this says that $c_{-k}$ is the conjugate of $c_k$. So $c_ku^k + c_{-k}u^{-k}$ is $a \cos kt + b \sin kt$ with real $a$ and $b$ for $k \ge 1$, and $c_0$ is real. Hence $h$ is in $T$.
:::

For the converse in the box one has to find a function for every list. Two points $e^{i\alpha}$ and $e^{i\beta}$ of the circle belong to $\cos\tfrac{\alpha - \beta}2 - \cos\bigl(t - \tfrac{\alpha + \beta}2\bigr)$, the function of [the line through them][^chord], or of the tangent if they are equal. A pair $a, 1/\bar a$ belongs to $1 + a\bar a - \bar au - au^{-1}$. Every list is made of such pairs, and one multiplies their functions.

[^chord]: The problem "Any four points" on [the page about primes](/read/dev.ring.circle.degree.three-ways) calculates this.

## Count the common zeros

Now return to $f = \sin t\cos t$ and $g = \sin t\,(\cos t + \sin t - 1)$. All their zeros lie on the circle. [Those of $f$ are at the angles $0, \tfrac\pi2, \pi, \tfrac{3\pi}2$. Those of $g$ are at $0$ twice, at $\tfrac\pi2$ and at $\pi$][^beads]. Common are $0$, $\tfrac\pi2$ and $\pi$.

[^beads]: ![beads]
  The zeros of $f$, the zeros of $g$, and those that are common, each as a bead on the circle. A double zero is drawn as two beads side by side.

:::pause
Which lists of points belong to common divisors of $f$ and $g$? Is there one that contains all the others?
+++
The list must be a part of the common list $0, \tfrac\pi2, \pi$, and it must have an even number of points. So it is empty, or it consists of two of the three points. The empty one belongs to the constants, and the three pairs belong to $\sin t$, $\cos t + \sin t - 1$ and $1 + \cos t - \sin t$. None of the three pairs contains the others. So up to constant factors there are three common divisors that cannot be enlarged, and there is no greatest one.
:::

This is the reason: *three points are common, a common divisor can take only two of them, and it matters which one is left out.*

:::atom ring.circle.gcd | When two functions on the circle have a greatest common divisor
Let $f, g \ne 0$ be in $T$, and let $m$ be the number of their common zeros on the circle, each counted with the smaller one of its two multiplicities.

- If $m$ is even, $f$ and $g$ have a greatest common divisor.
- If $m$ is odd and all common zeros on the circle are at one point, they have a greatest common divisor, too.
- If $m$ is odd and there are common zeros at two different points of the circle, they have none.
:::

:::pause
Prove the third statement. *Hint:* a greatest common divisor would belong to a list that contains the lists of all common divisors. Which point is missing in it?
+++
Common divisors belong to the parts of the common list in which $a$ and $1/\bar a$ occur equally often for each $a$ off the circle, and that have an even number of points on the circle. Suppose that one such part $E$ contains all the others. Since $m$ is odd, one point $p$ of the circle occurs in $E$ less often than in the common list. There is a common zero $q \ne p$ on the circle. Take the common list without one copy of $q$. This has an even number of points on the circle, and it contains $p$ as often as the common list. So it is not contained in $E$, a contradiction.
:::

In the first case one can take the whole common list. In the second one leaves out one copy of the only point there is. Every other allowed part is contained in what remains.

:::recall guess
Compare with your guess. Is there a third candidate that you did not think of?
:::

::drills zeros

::live ring-circle/own-zeros

## Greatest common divisor or combination?

For whole numbers the greatest common divisor of $a$ and $b$ is always [of the form $ax + by$](/read/dev.nt.division.linear-equation.reached-from-two). Is this part of the notion?

Take $\cos t$ and $\cos t + \sin t - 1$. Both have degree $1$, so they have two zeros each. All four lie on the circle, and only $\tfrac\pi2$ is common. So we are in the second case. A common divisor has an even number of zeros on the circle, so none at all, and the greatest common divisor is $1$.

:::pause
Is $1 = x \cos t + y\,(\cos t + \sin t - 1)$ possible with $x$ and $y$ in $T$?
+++
No. The right side is $0$ at $t = \tfrac\pi2$, whatever $x$ and $y$ are.
:::

So the two notions are different. If a common divisor $d$ is a combination $ax + by$, then it is a greatest common divisor, since whatever divides $a$ and $b$ divides $ax + by$. The converse fails here.

:::write whole-proof proof | No greatest common divisor, from memory
Let $f = \sin t \cos t$ and $g = \sin t\,(\cos t + \sin t - 1)$ in the ring $T$. Prove that they have no greatest common divisor in $T$. You may use that functions other than $0$ in $T$ have a degree, that degrees add up in products, that only constants have degree $0$, and that $f$ and $g$ have degree $2$.
+++ hint
Find two common divisors of degree $1$ that are not proportional.
+++
$\sin t$ divides both. And $p = \cos t + \sin t - 1$ divides $g$, and it divides $f$, because $p \cdot (\cos t + \sin t + 1) = (\cos t + \sin t)^2 - 1 = 2\sin t\cos t$.

Suppose that $d$ is a greatest common divisor. Then $\sin t$ and $p$ divide $d$, and $d$ divides $f$, so its degree is $1$ or $2$.

If it is $1$, then $d$ is a constant times $\sin t$ and also a constant times $p$. So $p$ is a constant times $\sin t$. But at $t = \pi$ the function $\sin t$ is $0$ and $p$ is $-2$.

If it is $2$, then $f$ and $g$ are both constants times $d$, and not $0$. So $f$ is a constant times $g$, and cancelling $\sin t$, $\cos t$ is a constant times $p$. But at $t = 0$ the function $p$ is $0$ and $\cos t$ is $1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A greatest common divisor is a common divisor that all common divisors divide. In an integral domain two elements may have none.
- If factorisation is unique, take the smaller exponents.
- A function in $T$ other than $0$ is known up to a constant by its complex zeros, each counted as often as it occurs. Those off the circle come in pairs $a, 1/\bar a$, and the number of those on the circle is even.
- Two functions in $T$ other than $0$ have no greatest common divisor exactly if the number of their common zeros on the circle, each counted with the smaller multiplicity, is odd and these are not all at one point.
- A greatest common divisor of $f$ and $g$ need not be a combination $xf + yg$.
:::

## Problems

:::write half-angles proof | Back with the opposite sign
Let $H$ be the set of all finite sums of terms $a \cos\tfrac{kt}2 + b \sin\tfrac{kt}2$ with real $a$, $b$ and *odd* $k \ge 1$. For example $\sin\tfrac t2$ is in $H$.

(a) What is the value of a function in $H$ after one turn, when $t$ has grown by $2\pi$? Show that the product of two functions in $H$ lies in $T$.

(b) Let $f \ne 0$ be in $H$. Show that $f$ has at least one zero on the circle. Then show that it has an odd number of them, if each zero is counted as often as in the function $f \cdot \sin\tfrac t2$, and one is taken away at $t = 0$.

(c) Find a function in $H$ whose zeros on the circle are exactly $0$, $\tfrac\pi2$ and $\pi$. What does it have to do with $f$ and $g$ from the opening?
+++ hint
For (a) use $2\cos x\cos y = \cos(x - y) + \cos(x + y)$ and its two companions.
+++
(a) As $k$ is odd, $\cos\tfrac{k(t + 2\pi)}2 = \cos\bigl(\tfrac{kt}2 + k\pi\bigr) = -\cos\tfrac{kt}2$, and the same holds for the sine. So $f(t + 2\pi) = -f(t)$. The product of two terms with odd $k$ and $l$ is a sum of cosines and sines of $\tfrac{k - l}2t$ and $\tfrac{k + l}2t$. As $k \pm l$ is even, these are whole multiples of $t$. So the product lies in $T$.

(b) $f(0)$ and $f(2\pi) = -f(0)$ are both $0$, or they have opposite signs, and then $f$ is $0$ somewhere in between. The function $f \cdot \sin\tfrac t2$ lies in $T$ and is not $0$, so it has an even number of zeros on the circle. The factor $\sin\tfrac t2$ has only the zero $t = 0$, and contributes one there. So $f$ contributes an odd number.

(c) Take $h = \sin\tfrac t2 \, \sin\tfrac{t - \pi/2}2 \, \sin\tfrac{t - \pi}2$. By the addition formula each factor is in $H$. A product of three functions in $H$ is in $H$, since the product of two is in $T$, and by the same formulas a function in $T$ times one in $H$ is in $H$. Its zeros are the common zeros of $f$ and $g$. The function $f$ is a constant times $h \cdot \sin\tfrac{t - 3\pi/2}2$, and $g$ is a constant times $h \cdot \sin\tfrac t2$. So $h$ is what is missing as a greatest common divisor in $T$. Functions that come back with the opposite sign can be drawn on [the Möbius strip][^moebius] and not on the circle.
:::

[^moebius]: Glue the ends of a strip of paper after half a twist. A function on its middle line whose values one draws across the strip comes back with the opposite sign.

::problem x.ring.circle.common-divisors
