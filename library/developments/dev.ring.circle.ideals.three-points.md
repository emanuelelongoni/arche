---
id: dev.ring.circle.ideals.three-points
title: What stands in the place of a missing divisor?
status: draft
commission: the reading "what-stands-for-missing-divisor" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml (issue 1597)
mathematics: dev.ring.circle.ideals.three-points/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Let $T$ be the ring of all polynomials in $\cos t$ and $\sin t$ with real coefficients. A function in $T$ other than $0$ [has an even number of zeros on the circle][^even], if one counts each as often as it occurs. So no function in $T$ has exactly the zeros $0$, $\tfrac\pi2$ and $\pi$, each once.

[^even]: [When does a greatest common divisor exist?](/read/dev.ring.circle.gcd.odd-number) There such a function is missing as a greatest common divisor of $\sin t\cos t$ and $\sin t\,(\cos t + \sin t - 1)$.

But there are many functions that are $0$ at these three points, and perhaps elsewhere. Two of them are

$$\begin{aligned} f &= \sin t \cos t , \\ g &= \sin t\,(\cos t + \sin t - 1) . \end{aligned}$$

All combinations $xf + yg$ with $x$ and $y$ in $T$ are $0$ at the three points, too.

:::write guess line
Does one get *every* function in $T$ that is $0$ at the three points as a combination of these two? One line.
:::

## A collection in the place of a function

Let us try one. The function $\sin t\,(1 - \sin t)$ is $0$ at the three points.

:::pause
Write $\sin t\,(1 - \sin t)$ as $xf + yg$.
+++
$g = \sin t\cos t - \sin t\,(1 - \sin t)$. So $\sin t\,(1 - \sin t) = f - g$.
:::

This was easy, but it is no proof. We want to know all functions of the form $xf + yg$. They form an [ideal][^ideal], and we write it $(f, g)$.

[^ideal]: A set of elements that contains $0$, contains with two elements their sum, and contains with an element all its multiples in the ring.

If there is a single function $d$ with $(f, g) = (d)$, then $d$ is a greatest common divisor of $f$ and $g$. Here there is none. But the ideal is there all the same. *So it can stand in the place of the missing divisor.* We only have to learn to read it.

On the other side there are the zeros. Let $D$ be a finite list of complex numbers $a \ne 0$. Numbers may be repeated, and the order does not matter. [Write a function in $T$ with $u = e^{it}$][^u]. Then it can also be $0$ at complex numbers $u \ne 0$ that do not lie on the circle, and we count these zeros too. Let $I_D$ be the set of all functions in $T$ that are $0$, or have each $a$ as a zero at least as often as it occurs in $D$.

[^u]: Then $\cos t = \tfrac12(u + u^{-1})$, and the points of the circle are the $u$ with $\lvert u \rvert = 1$. With $a$ also $1/\bar a$ is a zero of a function in $T$, equally often. On the circle $1/\bar a = a$.

So $I_D$ is an ideal as well. We shall see that every ideal other than $\{0\}$ has this form.

## Up to the complex functions

Let $A$ be the ring of the functions $x + iy$ with $x$ and $y$ in $T$. In $A$ life is easier: [every ideal has one generator][^pid], and up to units a function other than $0$ is the list of its zeros. So an ideal of $A$ other than $\{0\}$ consists of all functions in $A$ that have at least the zeros of a certain finite list, and $0$.

[^pid]: [Why does one generator for every ideal make factorisation unique?](/read/dev.ring.factors.pid-unique.two-halves) The units of $A$ are the powers of $u$ times complex numbers other than $0$.

So let us go up. Let $I$ be an ideal of $T$. Take all functions $x + iy$ with $x$ and $y$ in $I$, and call this set $I + iI$.

:::pause
Is $I + iI$ an ideal of $A$? What does one find if one keeps only those functions in it that lie in $T$? So is anything lost on the way up?
+++
It contains sums. For multiples take $x + iy$ with $x, y$ in $I$ and $v + iw$ with $v, w$ in $T$. The product is $(vx - wy) + i(vy + wx)$, and both parts are in $I$. So it is an ideal.

If $x + iy$ lies in $T$, it has real values for real $t$, so $y = 0$. So one finds exactly $I$ again. Nothing is lost.
:::

So an ideal $I$ of $T$ is determined by $I + iI$, and this is a list of points, with $\{0\}$ as the only exception. We come back down by looking at which functions of the list lie in $T$. In this way we get $I = I_D$.

Which lists occur? The conjugate of $x + iy$ is $x - iy$, and with $x + iy$ it lies in $I + iI$ too. Conjugation [exchanges the zeros $a$ and $1/\bar a$][^conj]. So if $h$ generates $I + iI$, its conjugate generates it as well, and both have the same zeros. So in the list $D$ of $h$ the numbers $a$ and $1/\bar a$ occur equally often. We call such a list *symmetric*.

[^conj]: On the circle $\bar u = u^{-1}$. So the conjugate of $u - a$ is $u^{-1} - \bar a = -\bar a\,u^{-1}(u - 1/\bar a)$, and $-\bar a\,u^{-1}$ is a unit of $A$.

:::atom ring.circle.ideals | Ideals are lists of points
For finite symmetric lists $D$ the sets $I_D$ are exactly the ideals of $T$ other than $\{0\}$, and different lists give different ideals.

If $f \ne 0$ is in $T$ and $D$ is the list of all zeros of $f$, then $(f) = I_D$. Moreover $I_D I_E = I_{D + E}$, where the two lists are put together, and $I_D + I_E = I_M$, where $M$ takes each point as often as it occurs in both lists.
:::

[Here $I_D + I_E$ is the ideal of all sums][^sums], and $I_DI_E$ the ideal of all sums of products of an element of $I_D$ and one of $I_E$.

[^sums]: So $(f, g) = (f) + (g)$. "As often as it occurs in both" means the smaller of the two numbers.

:::pause
Now answer the question from the beginning. Which list belongs to $(f, g)$?
+++
The zeros of $f = \sin t\cos t$ are $0, \tfrac\pi2, \pi, \tfrac{3\pi}2$. Those of $g$ are $0, 0, \tfrac\pi2, \pi$. All are on the circle. How often does each point occur in both lists? $0$, $\tfrac\pi2$ and $\pi$ occur once, and all other points not at all. So $(f, g)$ consists of *all* functions in $T$ that are $0$ at these three points.
:::

:::recall guess
Compare with your guess.
:::

The complex zeros must not be forgotten. Take $f = g = 2 - \cos t$. This function has no zero on the circle. So one might think that $(f, g)$ is the whole ring. But it contains only the multiples of $2 - \cos t$, and $1$ is not among them. The list consists of the two points $2 \pm \sqrt3$, which one does not see on the circle.

::drills lists

::live ring-circle/own-lists show=lists

## Factors again

Now look at the three factorisations

$$\begin{aligned} &\sin t\cos t \\ &\ = \tfrac12\,(\cos t + \sin t - 1)(\cos t + \sin t + 1) \\ &\ = -\tfrac12\,(\cos t - \sin t - 1) \\ &\qquad\ \ \cdot (\cos t - \sin t + 1) . \end{aligned}$$

The third one is the left side itself, $\sin t \cdot \cos t$. All factors have degree $1$ and are irreducible. So factorisation is not unique in $T$.

:::pause
Each factor has two zeros on the circle. Write them down for all six factors. [What happens here?][^pairs]
+++
- $\sin t$ has $0, \pi$, and $\cos t$ has $\tfrac\pi2, \tfrac{3\pi}2$.
- $\cos t + \sin t - 1$ has $0, \tfrac\pi2$, and $\cos t + \sin t + 1$ has $\pi, \tfrac{3\pi}2$.
- $\cos t - \sin t - 1$ has $0, \tfrac{3\pi}2$, and $\cos t - \sin t + 1$ has $\tfrac\pi2, \pi$.

The function has four zeros. One can put four points into pairs in three ways.
:::

[^pairs]: ![pairs]
  The four zeros of $\sin t\cos t$ on the circle, put into pairs in three ways. Each line is one of the factors.

So the functions were too coarse. The true pieces are the four single points, and each irreducible factor of $\sin t\cos t$ takes two of them. As ideals they can be seen one at a time.

:::pause
Let $P_a$ be the ideal of all functions in $T$ that are $0$ at a point $a$ of the circle. Why is it a prime ideal? And why does every ideal $I_D$ whose list lies on the circle factor into such ideals in only one way?
+++
If $xy$ is $0$ at $a$, then the real number $x(a)y(a)$ is $0$, so $x$ or $y$ is $0$ at $a$. And $1$ is not in $P_a$. So [$P_a$ is prime](/read/dev.ring.points.first.what-is-a-value).

Products of ideals put lists together. So $I_D$ is the product of the $P_a$ for all $a$ in the list, each as often as it occurs. Another product of such ideals has another list, so it is another ideal.
:::

If the list has points off the circle, they come in pairs $a, 1/\bar a$. Such a pair is one piece. Its ideal is prime as well, because a function in $T$ that is $0$ at $a$ is also $0$ at $1/\bar a$.

:::atom ring.circle.ideals | Unique factorisation of ideals
The prime ideals of $T$ other than $\{0\}$ belong to the lists that consist of one point of the circle, or of one pair $a \ne 1/\bar a$. Every ideal other than $\{0\}$ is a product of prime ideals, in only one way up to order.

An ideal $I_D$ has a single generator if and only if the number of points in $D$ that lie on the circle is even. So if two ideals have no single generator, their product has one.
:::

*In $T$ the elements do not always factor in only one way, but the ideals other than $\{0\}$ do.*

:::pause
Prove the second part of the box. You may use that every symmetric list with an even number of points on the circle is the list of zeros of a function in $T$.
+++
If $I_D = (f)$, then $D$ is the list of zeros of $f$, and it has an even number of points on the circle. If the number is even, there is a function $f$ in $T$ with the list $D$, and $(f) = I_D$.

If neither $I_D$ nor $I_E$ has a single generator, both numbers are odd. The list $D + E$ belongs to $I_DI_E$, and odd plus odd is even.
:::

So the ideals other than $\{0\}$ fall into two classes, the even and the odd ones. This is all that is wrong with factorisation in $T$: one bit.

::live ring-circle/own-lists show=one

## The same for numbers

The same way out helps in arithmetic. Among the numbers $a + b\sqrt{-5}$ with integers $a$ and $b$ we have $21 = 3 \cdot 7 = (1 + 2\sqrt{-5})(1 - 2\sqrt{-5})$, and none of the four factors can be split. [There, too, ideals help][^numbers]. One cannot draw them as points of a circle. But they multiply in the same way, and the ideal $(21)$ becomes a product of four prime ideals that can be put into pairs.

[^numbers]: [What does a prime split into if there is no number to divide it?](/read/dev.nt.whole.splitting.no-number-to-divide) There an ideal is a grid inside a grid.

::drills factors

:::write whole-proof proof | Every ideal is a list, from memory
Let $I \ne \{0\}$ be an ideal of $T$. Prove that there is a finite list $D$ of complex numbers $a \ne 0$ such that $I$ consists of $0$ and all functions in $T$ that have at least the zeros in $D$. You may use that every ideal of $A$ has one generator, and that a function in $A$ is divisible by $h \ne 0$ in $A$ exactly if it is $0$ or has at least the zeros of $h$.
+++ hint
Take $I + iI$, and show first that it is an ideal of $A$.
+++
Let $J$ be the set of all $x + iy$ with $x, y$ in $I$. Sums of elements of $J$ are in $J$. For $v, w$ in $T$ we have $(v + iw)(x + iy) = (vx - wy) + i(vy + wx)$, and since $I$ is an ideal of $T$, this is in $J$. So $J$ is an ideal of $A$, and $J \ne \{0\}$.

Hence $J = (h)$ with some $h \ne 0$ in $A$. Let $D$ be the list of the zeros of $h$. So $J$ consists of $0$ and the functions in $A$ that have at least the zeros in $D$.

A function in $T$ that lies in $I$ lies in $J$. Conversely let $z$ be in $T$ and in $J$, so $z = x + iy$ with $x, y$ in $I$. For real $t$ the values of $z$, $x$ and $y$ are real, so $y(t) = 0$ for all $t$, and $z = x$ is in $I$. So $I$ consists of exactly those elements of $J$ that lie in $T$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If two functions have no greatest common divisor, the ideal of their combinations takes its place.
- An ideal of $T$ other than $\{0\}$ is a finite symmetric list of points, the complex ones included. Multiplying ideals puts the lists together.
- In $T$ every ideal other than $\{0\}$ is a product of prime ideals in only one way, although functions can have several factorisations.
- An ideal of $T$ other than $\{0\}$ has a single generator exactly if its list has an even number of points on the circle.
:::

## Problems

:::write square-of-a-point proof | A square with one generator
Let $P$ be the ideal of all functions in $T$ that are $0$ at $t = 0$.

(a) Show directly, without lists, that $P = (\sin t,\ 1 - \cos t)$. *Hint:* every function in $T$ is a polynomial in $\cos t$ and $\sin t$.

(b) The ideal $P^2$ consists of all sums of products of two elements of $P$. Show by calculation that $P^2 = (1 - \cos t)$.

(c) Which functions in $T$ lie in $P^2$? Describe them by their value and their derivative at $t = 0$.
+++ hint
For (b) calculate $\sin^2t + (1 - \cos t)^2$.
+++
(a) Both functions are $0$ at $t = 0$, so $(\sin t, 1 - \cos t)$ is contained in $P$. Conversely let $z$ be in $P$. Write it as a polynomial in $\cos t$ and $\sin t$, and replace $\cos t$ by $1 - (1 - \cos t)$. Then $z$ is a polynomial in $1 - \cos t$ and $\sin t$. Its constant term is the value at $t = 0$, so it is $0$. All other terms are multiples of $1 - \cos t$ or of $\sin t$.

(b) $P^2$ consists of the combinations of $\sin^2t$, $\sin t\,(1 - \cos t)$ and $(1 - \cos t)^2$. All three are multiples of $1 - \cos t$, since $\sin^2t = (1 - \cos t)(1 + \cos t)$. Conversely
$$\begin{aligned} &\sin^2t + (1 - \cos t)^2 \\ &\quad = 2 - 2\cos t = 2(1 - \cos t) . \end{aligned}$$
So $1 - \cos t$ is in $P^2$.

(c) By the product rule a product of two functions in $P$ has the value $0$ and the derivative $0$ at $t = 0$. So the same holds for all functions in $P^2$. Conversely let $z$ be in $T$ with $z(0) = 0$ and $z'(0) = 0$. By (a) $z = x \sin t + y\,(1 - \cos t)$ with $x, y$ in $T$. The derivative at $0$ is $x(0)$. So $x(0) = 0$, and $x$ is in $P$. Hence $x \sin t$ is in $P^2$, and $y\,(1 - \cos t)$ is in $P^2$ by (b). So $P^2$ consists of the functions whose graph meets the axis at $t = 0$ and has a horizontal tangent there, and one function, $1 - \cos t$, divides them all.
:::

::problem x.ring.circle.two-generators
