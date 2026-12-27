---
id: dev.ring.circle.degree.three-ways
title: What is a prime, and what is only irreducible?
status: draft
commission: the reading "what-prime-what-only-irreducible" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.circle.degree.three-ways/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Everybody learns that $\sin 2t = 2 \sin t \cos t$. But it is also true that

$$\begin{aligned} \sin 2t = {}&(\cos t + \sin t - 1) \\ &\cdot (\cos t + \sin t + 1) , \\ \sin 2t = {}&(1 + \cos t - \sin t) \\ &\cdot (1 - \cos t + \sin t) . \end{aligned}$$

Multiply out and use $\cos^2t + \sin^2t = 1$. The first of these products, for example, is $(\cos t + \sin t)^2 - 1 = 2 \sin t \cos t$.

Three factorisations with six factors, if one does not count the constant $2$. Whole numbers do not do this. If one factorises $60$ in different ways, say $6 \cdot 10$ and $4 \cdot 15$, one can go on and compare the ends.

:::write guess line
Which is the case here? Do the three products come from one finer factorisation, is one of them the true one, or neither? One line.
:::

## What is allowed

To say that something cannot be split, one has to say what is allowed. We allow all functions that can be written with real numbers, $\cos t$, $\sin t$, addition, subtraction and multiplication. They form a [ring][^ring], which we call $T$.

[^ring]: One can add, subtract and multiply, and there is a $1$. Here the product is commutative. [What a ring is](/read/dev.mod.first.action.what-a-ring-does).

With complex numbers these functions become simple. Let $u = e^{it} = \cos t + i \sin t$. Then $u^{-1} = \cos t - i \sin t$, and

$$\begin{aligned} \cos t &= \tfrac12(u + u^{-1}) , \\ \sin t &= \tfrac1{2i}(u - u^{-1}) . \end{aligned}$$

So every function in $T$ is a finite sum of terms $c_ku^k$ with complex numbers $c_k$, where $k$ may be negative. As the function is real, [$c_{-k}$ is the complex conjugate of $c_k$][^real]. The largest $k$ with $c_k \ne 0$ is called the *degree* of the function. For example, $\sin t$ has degree $1$, and $\sin 2t = \tfrac1{2i}(u^2 - u^{-2})$ has degree $2$. A constant other than $0$ has degree $0$. The function $0$ has no degree.

:::aloud
$c_{-k}$ | c minus k
$\sum c_ku^k$ | the sum of all c k times u to the k
:::

[^real]: The conjugate of $\sum c_ku^k$ is $\sum \overline{c_k}u^{-k}$. If the function is real, both are equal, and then the coefficients are equal, as we shall see in a moment. Conversely, every such sum is in $T$, since it is a sum of terms $a \cos kt + b \sin kt$, and $\cos kt$ and $\sin kt$ can be written with $\cos t$ and $\sin t$: multiply out $(\cos t + i \sin t)^k$.

:::pause
This makes sense only if a function determines its coefficients. Suppose that $\sum c_ku^k$, from $k = -n$ to $n$, is $0$ for every $t$. Why are all $c_k$ zero?
+++
Multiply by $u^n$. Then the polynomial $c_{-n} + c_{-n + 1}X + \cdots + c_nX^{2n}$ has the zero $X = e^{it}$ for every $t$. These are infinitely many zeros. But [a polynomial other than $0$ has only finitely many](/read/dev.ring.free.values.do-values-decide).
:::

Now multiply two functions of degrees $n$ and $m$. The highest term is $c_nu^n \cdot d_mu^m$, and $c_nd_m \ne 0$. So the degrees add up. This says a lot about splitting. An element that is neither $0$ nor a [unit][^unit] is called *irreducible* if it cannot be split, except in the trivial way in which a unit comes off.

:::atom ring.circle.degree | Degrees add up
Let $f, g \ne 0$ be functions in $T$. Then $fg \ne 0$, and $\deg(fg) = \deg f + \deg g$. The units of $T$ are the constants other than $0$. Each function of degree $1$ is irreducible, and every function in $T$ that is neither $0$ nor a unit is a product of irreducible ones.
:::

[^unit]: A *unit* is an element with an inverse in the ring. A factorisation in which a unit comes off, as in $5 = (-1)(-5)$, tells nothing. [When are two factorisations the same?](/read/dev.ring.factors.associates.forgetting-units)

:::pause
Prove the claims about units, about degree $1$ and about products of irreducible functions, using that degrees add up.
+++
If $fg = 1$, then $\deg f + \deg g = 0$, so both have degree $0$. They are constants. Conversely a constant $c \ne 0$ has the inverse $\tfrac1c$. If $f$ has degree $1$, it is not a unit. If then $f = gh$, then one of $g$ and $h$ has degree $0$ and is a unit.

If a function can be split into $g$ and $h$, and neither is a unit, then both have degree at least $1$. So both have a smaller degree than the function. Go on with $g$ and $h$. As degrees are whole numbers, this comes to an end.
:::

So the six factors of $\sin 2t$ cannot be split. All of them have degree $1$. And no two of them differ by a unit, that is, by a constant. One sees this from their zeros, which are different for all six. Think of $t$ as the point $(x, y) = (\cos t, \sin t)$ of the unit circle. $\sin t$ vanishes at $0$ and $\pi$. The function $\cos t + \sin t - 1$ vanishes at $0$ and $\tfrac\pi2$, because the line $x + y = 1$ meets the circle there. [Each factor belongs to a line through two of four points][^square]. Four points can be joined in two pairs in three ways.

::live ring-circle/own-four show=pairs

[^square]: ![square]
  The function $\sin 2t$ vanishes at the four points. At the right is $t = 0$, and at the top $t = \tfrac\pi2$. The two diagonals are the lines of $\sin t$ and $\cos t$. Two opposite sides belong to the second factorisation, and the two others to the third.

:::recall guess
In $T$ there is no finer factorisation, and none of the three is truer than the others. Compare with your guess.
:::

::drills degree

## What the whole numbers have

So something that we know from whole numbers fails here. Which property is it?

One is tempted to say: since $\sin t$ cannot be split, it must occur in every factorisation of $\sin 2t$. But look at $\sin 2t = (\cos t + \sin t - 1)(\cos t + \sin t + 1)$. Does $\sin t$ divide $\cos t + \sin t - 1$? A multiple of $\sin t$ vanishes wherever $\sin t$ vanishes. At $t = \pi$ the function $\cos t + \sin t - 1$ is $-2$. Does it divide $\cos t + \sin t + 1$? At $t = 0$ this is $2$.

So $\sin t$ divides the product, and neither of the factors. With a prime number this cannot happen. If $7$ divides $xy$, then it divides $x$ or $y$. This is another property than that $7$ cannot be split, and we need another word for it.

::live ring-circle/own-four show=prime

:::atom ring.content.criteria | Irreducible and prime
Let $a$ be an element of an [integral domain][^domain] that is neither $0$ nor a unit.

- $a$ is **irreducible** if in every factorisation $a = bc$ one of the factors is a unit.
- $a$ is **prime** if, whenever $a$ divides a product $bc$, it divides $b$ or $c$.
:::

[^domain]: A commutative ring with $1 \ne 0$ in which $xy = 0$ only if $x = 0$ or $y = 0$. $T$ is one, since degrees add up.

For whole numbers [both words mean the same](/read/dev.nt.division.exponents.one-factorisation), and at school one learns the first as the definition and uses the second. In every integral domain at least one direction holds.

:::pause
Let $a$ be prime and $a = bc$. Why is $b$ or $c$ a unit? *Hint:* $a$ divides $bc$.
+++
As $a$ divides the product $bc$, it divides a factor, say $b = ad$. Then $a = bc = adc$. We cancel $a \ne 0$ and get $dc = 1$. So $c$ is a unit.
:::

:::atom ring.factors.prime-is-irreducible | Primes cannot be split
In an integral domain every prime element is irreducible.
:::

The converse need not hold: $\sin t$ is irreducible in $T$ and not prime. In fact, none of our six factors is prime, for the same reason.

Which of the two properties makes factorisation unique? Suppose that $p$ is prime and divides $q_1q_2 \cdots q_n$, where all $q_i$ are irreducible. Then $p$ divides some $q_i$, and as $q_i$ cannot be split and $p$ is not a unit, $p$ and $q_i$ differ only by a unit. So if a prime divides an element, it occurs, up to a unit, in every factorisation of this element into irreducible ones. If all irreducible elements are prime, one can take off one common factor after the other. So an element has at most one factorisation into irreducible ones, up to order and units.

::drills prime

## In the language of ideals

"$a$ divides $b$" means that $b$ lies in the [ideal $(a)$][^ideal] of all multiples of $a$. So we can translate. For an $a$ that is neither $0$ nor a unit, being prime means: if $bc$ is in $(a)$, then $b$ or $c$ is in $(a)$. An ideal with this property that is not the whole ring is called a [*prime ideal*][^prime].

[^ideal]: A subset that contains $0$, sums of its elements, and all multiples of its elements.

[^prime]: In a ring of functions with real values the functions that vanish at a chosen point form a prime ideal. [What is the value of a ring element at a point?](/read/dev.ring.points.first.what-is-a-value)

:::atom ring.factors.prime-ideal | Prime elements and prime ideals
Let $a \ne 0$ be an element of an integral domain. Then $a$ is prime if and only if $(a)$ is a prime ideal.
:::

Here one sees what is wrong with $\sin t$. The functions in $(\sin t)$ vanish at two points, $0$ and $\pi$. But if a product vanishes at both points, one factor may vanish at the first and the other at the second, as in our second factorisation. A function whose only zero on the circle is a simple one, at which it changes its sign, would do better. But $T$ has no such function: after one turn it would have the opposite sign, and a function of $T$ is then back at its old value.

:::write whole-proof proof | Irreducible and not prime, with nothing in front of you
Let $T$ be the ring of all functions that can be written with real numbers, $\cos t$, $\sin t$, addition, subtraction and multiplication. You may use that every function other than $0$ in $T$ has a degree $0, 1, 2, \dots$, that degrees add up in products, that the constants other than $0$ are the functions of degree $0$, and that $\cos t$ has degree $1$. Show that $\cos t$ is irreducible in $T$ and not prime.
+++ hint
For the second part write $\cos^2t$ as another product.
+++
If $fg = 1$, then the degrees of $f$ and $g$ add up to $0$, so units are constants. As $\cos t$ is not $0$ and has degree $1$, it is not a unit. If $\cos t = gh$, then the degrees of $g$ and $h$ add up to $1$. So one of them has degree $0$. It is a constant other than $0$ and has an inverse. So $\cos t$ is irreducible.

We have $\cos t \cdot \cos t = (1 - \sin t)(1 + \sin t)$. So $\cos t$ divides the product on the right. But every multiple of $\cos t$ vanishes at $t = \tfrac\pi2$ and at $t = -\tfrac\pi2$. The function $1 - \sin t$ has the value $2$ at $-\tfrac\pi2$, and $1 + \sin t$ has the value $2$ at $\tfrac\pi2$. So $\cos t$ divides neither factor, and it is not prime.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- *Irreducible* looks at the factors of $a$: it cannot be split. *Prime* looks at the multiples of $a$: it cannot divide a product without dividing a factor.
- For whole numbers the two words mean the same. If they do so in an integral domain where splitting always stops, then factorisation is unique.
- If degrees are $0, 1, 2, \dots$ and add up in products, and everything of degree $0$ is a unit, then elements of degree $1$ cannot be split.
- To show that $a$ is not prime, find a product that $a$ divides, and show that it divides neither factor. For functions, look at the zeros.
:::

## Problems

:::write four-points proof | Any four points
Let $\alpha \ne \beta$ be two points of the circle, given by angles with $0 \le \alpha, \beta < 2\pi$. Show that
$$g_{\alpha\beta}(t) = 2 \sin\frac{t - \alpha}2 \, \sin\frac{t - \beta}2$$
belongs to $T$ and has degree $1$, although $\sin\tfrac{t - \alpha}2$ does not belong to $T$. Deduce that four different points always give a function with three factorisations into irreducible factors, no two of which are the same up to units.

Then prove a theorem on circles: let $ABCD$ be a quadrilateral with its corners on a circle, and let $P$ be a point of the circle. Then the product of the distances of $P$ from the lines $AB$ and $CD$ is equal to the product of its distances from the lines $BC$ and $DA$.
+++ hint
$2 \sin x \sin y = \cos(x - y) - \cos(x + y)$.
+++ hint
Let the radius be $1$. The line through the points $\alpha$ and $\beta$ has the equation $x \cos\gamma + y \sin\gamma = \cos\delta$ with $\gamma = \tfrac{\alpha + \beta}2$ and $\delta = \tfrac{\alpha - \beta}2$.
+++
With $\gamma = \tfrac{\alpha + \beta}2$ and $\delta = \tfrac{\alpha - \beta}2$ the formula of the hint gives
$$g_{\alpha\beta}(t) = \cos\delta - \cos(t - \gamma) .$$
As $\cos(t - \gamma) = \cos\gamma\cos t + \sin\gamma\sin t$, this is in $T$, and it has degree $1$, because $\cos\gamma$ and $\sin\gamma$ are not both $0$. The function $\sin\tfrac{t - \alpha}2$ is not in $T$, because it changes its sign when $t$ grows by $2\pi$ and every function in $T$ has the period $2\pi$.

Now take four different points, numbered from $1$ to $4$, and write $g_{12}$ for the function that belongs to the first two of them, and so on. The three products $g_{12}g_{34}$, $g_{13}g_{24}$ and $g_{14}g_{23}$ are the same function, since each is $4$ times the product of the four sines. All factors have degree $1$ and are irreducible. The zeros of each factor on the circle are its two points. So no two of the six factors are proportional, and the three factorisations are different.

For the theorem let the circle have radius $1$ and centre $(0, 0)$, and let $P = (\cos t, \sin t)$. The line through the points $\alpha$ and $\beta$ is given by $x\cos\gamma + y\sin\gamma = \cos\delta$, with $\gamma$ and $\delta$ as at the beginning: both points satisfy this equation. The distance of $P$ from it is $\lvert \cos t\cos\gamma + \sin t\sin\gamma - \cos\delta \rvert = \lvert g_{\alpha\beta}(t) \rvert$. So the claim is that two of the three products have the same absolute value. It holds for the two diagonals as well. For another radius all products are multiplied by the same number.
:::
