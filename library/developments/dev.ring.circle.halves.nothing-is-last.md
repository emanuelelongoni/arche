---
id: dev.ring.circle.halves.nothing-is-last
title: Which domains have elements that never finish factoring?
status: draft
commission: the reading "which-domains-have-elements-never" of the inquiry "unique-factorisation" in docs/proposals/levels/designs/unique-factorisation.yaml
mathematics: dev.ring.circle.halves.nothing-is-last/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

$$\begin{aligned} \sin t &= 2 \sin\tfrac t2 \cos\tfrac t2 \\ &= 4 \sin\tfrac t4 \cos\tfrac t4 \cos\tfrac t2 \\ &= 8 \sin\tfrac t8 \cos\tfrac t8 \cos\tfrac t4 \cos\tfrac t2 \end{aligned}$$

and so on without end. With whole numbers this cannot happen. Whoever splits $360$ into factors, and these again, arrives at prime numbers after a few steps.

:::write guess line
What must be true of a ring in which some element can be split for ever?
:::

## Admit half the angle

First say which functions are allowed. Let $T$ be the ring of all functions that one can write with real numbers, $\cos t$ and $\sin t$, by adding and multiplying. In $T$ the first line above is no factorisation, for $\sin\frac t2$ is not in $T$. It is $1$ at $\pi$ and $-1$ at $3\pi$, but all functions in $T$ have the period $2\pi$.

In $T$ every function has [a degree][^degree], and degrees add up when one multiplies. The constants other than $0$ are the units, and they have the degree $0$. So each splitting makes the degree smaller, and it must come to an end. In $T$ [the elements of degree $1$ are exactly the irreducible ones](/atom/ring.circle.primes), and $\sin t$ is one of them. For a function of degree $n \ge 2$ has $2n$ zeros, if one also admits complex values of $u = e^{it}$. Two of them, both on the circle or a pair $a$ and $1/\bar a$, are the zeros of a function of degree $1$, and this one divides it.

[^degree]: The largest $k$ for which $\cos kt$ or $\sin kt$ is needed, if one writes the function as a sum of such terms and a constant.

Now admit more. Let $T_1$ be the ring made in the same way from $\cos\frac t2$ and $\sin\frac t2$, let $T_2$ be the one with $\frac t4$, and so on. As $\sin t = 2\sin\frac t2\cos\frac t2$ and $\cos t = \cos^2\frac t2 - \sin^2\frac t2$, each ring lies in the next:

$$T = T_0 \subset T_1 \subset T_2 \subset \dots$$

Let $T_\infty$ be all of them together. Two of its elements always lie in a common $T_k$, so they can be added and multiplied, and a product is $0$ only if a factor is. Each single $T_k$ is only a copy of $T$, with another name for the angle.

:::pause
Let $f$ in $T$ have the degree $n$. Which degree has it in $T_1$? Conclude that no element of $T_\infty$ is irreducible.
+++
With $s = \frac t2$ the function $\cos kt$ becomes $\cos 2ks$. So the degree doubles. Let $f$ in $T_\infty$ be neither $0$ nor a unit. It lies in some $T_k$ and is not constant, so its degree there is at least $1$. In $T_{k+1}$ it is at least $2$. The irreducible elements of $T_{k+1}$ have the degree $1$. So $f$ is a product of two functions in $T_{k+1}$ that are not constant, and these are no units in $T_\infty$ either.
:::

*In $T_\infty$ nothing is irreducible, and so nothing ever finishes.* No element except the units is a product of irreducible ones, for there are none.

There are [other rings with elements that never finish][^leaves]. But this one has a second surprise.

[^leaves]: One is made of polynomials over a field [with fractions as exponents](/atom/ring.factors.no-atoms), where $x = x^{1/2} \cdot x^{1/2}$ and so on. In another one [a variable has a square root, and this has one](/atom/ring.factors.square-tower), again and again. There at least the variable never finishes.

## Is this ring worse than the first?

It looks like it. In $T$ each element other than $0$ at least is a product of irreducible ones and a unit, though not always in only one way. In $T_\infty$ even this is lost.

But $T$ has a defect that has nothing to do with this. The functions

$$\begin{aligned} f &= \sin t\cos t , \\ g &= \sin t\,(\cos t + \sin t - 1) \end{aligned}$$

have [no greatest common divisor in $T$](/read/dev.ring.circle.gcd.odd-number). They vanish together at the three points $0, \frac\pi2, \pi$, once each. A function in $T$ that is not $0$ has an even number of zeros on the circle, if one counts them as often as they occur. So no function in $T$ has these three zeros and no others.

:::pause
How many common zeros have $f$ and $g$ on the circle of $s = \frac t2$?
+++
Six. For $t$ and $t + 2\pi$ are the same point of the old circle, but $s$ and $s + \pi$ are two points of the new one. So [each old point has two points above it][^twice]. The common zeros are $s = 0, \pi$, then $\frac\pi4, \frac{5\pi}4$, and $\frac\pi2, \frac{3\pi}2$.
:::

[^twice]: ![twice]
  Outside the circle of $s$, wound twice around the circle of $t$. The three common zeros become six.

Six is even. So here is hope for a function with exactly these zeros. The zeros $0, \pi, \frac\pi2, \frac{3\pi}2$ belong to $\sin s\cos s$, and $\frac\pi4, \frac{5\pi}4$ to $\cos s - \sin s$. Take the product

$$d = \sin t\,\bigl(\cos\tfrac t2 - \sin\tfrac t2\bigr) .$$

:::pause
Show that $d$ divides $f$ and $g$ in $T_1$. Then write $d$ as a combination of $f$ and $g$. (With $p = \cos\frac t2$ and $q = \sin\frac t2$ we have $\cos t = p^2 - q^2$, $\sin t = 2pq$ and $1 = p^2 + q^2$.)
+++
$\cos t = (p - q)(p + q)$, so $f = d \cdot (p + q)$. And
$$\begin{aligned} \cos t + \sin t - 1 &= 2pq - 2q^2 \\ &= 2q\,(p - q) , \end{aligned}$$
so $g = d \cdot 2q$. The two other factors have the combinations
$$q = \tfrac12 \cdot 2q , \qquad p = (p + q) - q ,$$
and $p \cdot p + q \cdot q = 1$. So $1$ is a combination of $p + q$ and $2q$, and $d$ is one of $f$ and $g$.
:::

*The divisor that was missing in $T$ is there as soon as half the angle is admitted.* This happens always. Whatever functions one takes, if not all of them are $0$, then after one halving the number of their common zeros on the circle, counted with multiplicity, is even.

:::atom ring.circle.half-angles | Nothing irreducible, but common divisors
$T_\infty$ is an integral domain, and its units are the constants other than $0$.

(a) No element of $T_\infty$ is irreducible.

(b) Every ideal of $T_\infty$ with finitely many generators has a single generator. So any two elements have a greatest common divisor, and it is a combination of them.

(c) The ideal that is generated by all $\sin\frac t{2^k}$ with $k \ge 0$ has no single generator.
:::

:::pause
Prove (b) for functions $f_1, \dots, f_r$ that are not $0$. You may use that an ideal of $T$ other than $0$ [is the list of its zeros][^list], and that it has a single generator exactly if the number of those on the circle is even.
+++
All $f_i$ lie in some $T_k$. In $T_{k+1}$ each common zero on the circle has become two, with the same multiplicity. So their number is even, and the ideal of the $f_i$ in $T_{k+1}$ has a generator $d$. So $d$ is a combination of the $f_i$, and each $f_i$ is a multiple of $d$. Both remain true in $T_\infty$.
:::

[^list]: [What stands in the place of a missing divisor?](/read/dev.ring.circle.ideals.three-points) The zeros are counted in $u = e^{it}$, complex ones included. If $f$ has a zero of order $m$ at $u = a$, then as a function of $v$ with $v^2 = u$ it has zeros of order $m$ at both square roots of $a$. They lie on the circle exactly if $a$ does.

::live ring-circle/halves

::drills halves

## An ideal without end

So in $T_\infty$ every ideal with finitely many generators has a single one. If this were so for *all* ideals, $T_\infty$ would be a principal ideal domain, and there [every element finishes](/read/dev.ring.factors.pid-unique.two-halves). So some ideal must need infinitely many generators. Where is it? The unending line at the beginning shows it:

$$\sin t , \quad \sin\tfrac t2 , \quad \sin\tfrac t4 , \quad \sin\tfrac t8 , \ \dots$$

Each is a multiple of the next. Let $J$ be the ideal that they generate.

:::pause
Suppose that $J$ is generated by finitely many of its elements. Show that then a single $\sin\frac t{2^k}$ generates it. Why is this impossible? Look at the point $t = 2^k\pi$.
+++
Each of the finitely many elements is a combination of finitely many of the sines. Let $\sin\frac t{2^k}$ be the last sine that is used. All the others are multiples of it. So all of $J$ consists of its multiples, also $\sin\frac t{2^{k+1}}$. But at $t = 2^k\pi$ the function $\sin\frac t{2^k}$ is $\sin\pi = 0$, and $\sin\frac t{2^{k+1}}$ is $\sin\frac\pi2 = 1$.
:::

Such [a staircase][^stairs] of ever larger ideals stands behind every element that never finishes.

[^stairs]: ![stairs]
  The multiples of $\sin t$, of $\sin\frac t2$, of $\sin\frac t4$, and so on. Each set contains the one before, and none is the last.

:::pause
Let $R$ be an integral domain and $a$ an element that is neither $0$ nor a unit and is no product of irreducible elements. Find an infinite chain of divisors, $a = a_0, a_1, a_2, \dots$, such that $a_{i+1}$ divides $a_i$, but $a_i$ does not divide $a_{i+1}$.
+++
$a$ is not irreducible itself, so $a = bc$ with two factors that are no units. If both were products of irreducible elements, $a$ would be one. So one of them is not, and we call it $a_1$. It is neither $0$ nor a unit. Go on with it in the same way. If $a_i$ divided $a_{i+1}$, then $a_i = a_{i+1}e$ and $a_{i+1} = a_ie'$ give $ee' = 1$, and the other factor $e$ would be a unit.
:::

The ideals $(a_0) \subset (a_1) \subset (a_2) \subset \dots$ grow without end. *So where no such chain exists, every element finishes.* This holds for $\mathbb{Z}$, for polynomials over a field in any number of variables, and for $T$.

## Functions on the plane

In $T_\infty$ no element finishes that is neither $0$ nor a unit. There are also rings in which some do and some do not. Let $E$ be the ring of all functions from $\mathbb{C}$ to $\mathbb{C}$ that are complex differentiable everywhere, for example the polynomials, $e^z$ and $\sin \pi z$.

[Such a function is rigid](/read/dev.ana.complex.identity.halving-each-time). If it is $0$ at $a$ and is not the function $0$, then near $a$ it has no other zeros, and one can divide by $z - a$ as often as the zero counts, and stays in $E$.

:::pause
Which elements of $E$ are units? And which are irreducible?
+++
If $fg = 1$, then $f$ has no zeros, and if $f$ has none, then $\frac1f$ is differentiable everywhere. So the units are the functions without zeros, such as $e^z$. If $f$ is irreducible, it is not a unit, so it has a zero $a$, and $f = (z - a)g$. As $z - a$ is no unit, $g$ is one. Conversely $z - a$ is irreducible, and even prime: if it divides $gh$, then $g(a)h(a) = 0$, so it divides $g$ or $h$.
:::

So up to units the irreducible elements are the $z - a$, one for each point of the plane. A product of $n$ of them and a unit has $n$ zeros, if they are counted with multiplicity.

:::atom ring.factors.entire | Finitely many zeros
In the ring $E$ of the functions that are complex differentiable on the whole plane an element that is neither $0$ nor a unit is a product of irreducible elements if and only if it has only finitely many zeros. In this case the factorisation is unique up to order and units.
:::

The function $\sin \pi z$ has a zero at every whole number. One can split off $z$, then $z - 1$, then $z + 1$, and never comes to an end. [One can, however, write it as an infinite product][^euler], but this is no longer algebra.

[^euler]: Euler found $\sin \pi z = \pi z\,\bigl(1 - \frac{z^2}1\bigr)\bigl(1 - \frac{z^2}4\bigr)\bigl(1 - \frac{z^2}9\bigr)\cdots$. In [the ring $E$](/atom/ring.factors.entire) only products with finitely many factors are allowed.

Two things can go wrong with factorisation, and neither brings the other with it. In $T$ every element finishes, but some in two different ways. In $E$ some never finish, but whatever does finish does so in only one way.

::drills finish

:::recall guess
There must be an infinite chain of divisors, each a proper divisor of the one before. So the ideals of their multiples grow without end.
:::

:::write whole-proof proof | Nothing is last
Let $T_\infty$ be as above. You may use that the irreducible elements of each $T_k$ are the elements of degree $1$ in $T_k$. Prove without looking back:

(a) $T_\infty$ has no irreducible elements.

(b) The ideal $J$ generated by all $\sin\frac t{2^k}$ with $k \ge 0$ cannot be generated by finitely many elements.
+++ hint
(a) What happens to the degree if $\frac t2$ is admitted? (b) Which sine is the last one that is used?
+++
(a) Let $f$ in $T_\infty$ be neither $0$ nor a unit. Then $f$ is not constant. It lies in some $T_k$ and has a degree $n \ge 1$ there. In $T_{k+1}$ its degree is $2n \ge 2$, because $\cos\frac{jt}{2^k} = \cos\frac{2jt}{2^{k+1}}$, and the same for sine. So $f$ is not irreducible in $T_{k+1}$, and it is neither $0$ nor a unit there. So it is a product of two elements that are no units of $T_{k+1}$. They are not constant, so they are no units of $T_\infty$: if $gh = 1$ in $T_\infty$, then this holds in some $T_m$, where only constants are units.

(b) Suppose that finitely many elements generate $J$. Each is a combination of finitely many of the sines. So there is a $k$ such that only $\sin t, \dots, \sin\frac t{2^k}$ are used. By $\sin 2x = 2\sin x\cos x$ they are all multiples of $\sin\frac t{2^k}$. So $\sin\frac t{2^{k+1}}$ would be a multiple of $\sin\frac t{2^k}$. At $t = 2^k\pi$ the first is $1$ and the second $0$, a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Factorisation can fail in two ways. There may be two different factorisations, or none at all.
- If an element never finishes, there is an infinite chain of divisors, and their ideals grow without end.
- If all half angles are admitted, nothing is irreducible. But any two functions have a greatest common divisor, because the number of common zeros on the circle has become even.
- Among the functions that are differentiable on the whole complex plane, those with infinitely many zeros never finish, except the function $0$, which is no candidate. The others have only one factorisation, up to units and order.
:::

## Problems

:::write one-halving proof | How often must one halve?
Let $f$ and $g$ be functions in $T$, both not $0$.

(a) Show that they have a greatest common divisor in $T_1$ that is a combination of them.

(b) Let $f$ and $g$ have a greatest common divisor $d$ in $T$ that is a combination of them. Is it one in $T_1$ too?

(c) Find a greatest common divisor of $1 - \cos t$ and $\sin t$ in $T_1$. Have they one in $T$ that is a combination of them?
+++ hint
(c) Write both functions with $\frac t2$.
+++
(a) The number of common zeros of $f$ and $g$ on the circle, counted with multiplicity, is twice as large in $T_1$ as in $T$, so it is even. So the ideal of $f$ and $g$ in $T_1$ has a single generator.

(b) Yes. $f$ and $g$ are multiples of $d$ in $T_1$ as well, and $d = xf + yg$. So whatever divides $f$ and $g$ in $T_1$ divides $d$.

(c) $1 - \cos t = 2\sin^2\frac t2$ and $\sin t = 2\sin\frac t2\cos\frac t2$. So $\sin\frac t2$ divides both, and
$$\sin\tfrac t2 = \sin\tfrac t2 \cdot \tfrac12(1 - \cos t) + \cos\tfrac t2 \cdot \tfrac12\sin t .$$
In $T$ the common zeros are one single point, $t = 0$, once. This is an odd number. So the ideal of the two functions in $T$ has no single generator, and no common divisor is a combination of them.
:::

:::write no-finite-list proof | An ideal of functions on the plane
Let $J$ be the set of all functions $f$ in $E$ for which there is an $N$ such that $f(n) = 0$ for all whole numbers $n \ge N$. The $N$ may depend on $f$.

(a) Show that $J$ is an ideal of $E$ and is not all of $E$.

(b) Show that $J$ cannot be generated by finitely many elements.
+++ hint
(b) Divide $\sin \pi z$ by some $z - N$.
+++
(a) If $f(n) = 0$ for $n \ge N$ and $g(n) = 0$ for $n \ge N'$, then $f + g$ vanishes at all $n$ that are at least as large as both, and $hf$ at all $n \ge N$. The function $0$ belongs to $J$, and $1$ does not.

(b) Suppose that $f_1, \dots, f_r$ generate $J$. Let $N$ be so large that all $f_i$ vanish at all $n \ge N$. Then every function in $J$ vanishes at $N$. But $\frac{\sin \pi z}{z - N}$ is in $E$, and it vanishes at all whole $n \ge N + 1$. So it is in $J$. At $N$ it has the value of the derivative of $\sin \pi z$ there, $\pi\cos \pi N$, which is $\pi$ or $-\pi$ and not $0$.
:::

:::write never-ending-numbers proof | Numbers that never finish
Let $R$ be the set of all sums of products of rational whole numbers and of the numbers $\sqrt2, \sqrt[4]2, \sqrt[8]2, \dots$

(a) Show that $R$ is a ring, and that $2$ is no unit in $R$. You may use that a fraction which satisfies an equation $x^n + c_{n-1}x^{n-1} + \dots + c_0 = 0$ with whole $c_i$ is a whole number, and that every element of $R$ satisfies such an equation.

(b) Show that $R$ has an infinite chain of divisors as in the text.
+++
(a) Sums and products of such sums are again such sums, and $0$ and $1$ are among them. If $2$ were a unit in $R$, then $\frac12$ would be in $R$. It would satisfy such an equation, so it would be a whole number.

(b) Let $a_k$ be the positive number with $a_k^{2^k} = 2$, so $a_0 = 2$ and $a_k = a_{k+1}^2$. So $a_{k+1}$ divides $a_k$. If $a_k$ divided $a_{k+1}$, then $a_{k+1} = a_{k+1}^2e$ with $e$ in $R$, so $a_{k+1}e = 1$, and $a_{k+1}$ would be a unit. Then its power $2$ would be a unit, against (a).
:::
