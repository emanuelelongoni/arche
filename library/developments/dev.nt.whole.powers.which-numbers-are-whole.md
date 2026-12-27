---
id: dev.nt.whole.powers.which-numbers-are-whole
title: Which numbers deserve to be called whole?
status: draft
commission: the reading "which-numbers-are-whole" of the inquiry "whole-numbers" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.whole.powers.which-numbers-are-whole/checks/
mathematics: dev.nt.whole.powers.which-numbers-are-whole/mathematics.yaml
raised: 2026-12-27
assumes:
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: fld.extensions.minimal-polynomial, capability: read}
---

Take a calculator and multiply the number $\varphi = \frac{1 + \sqrt5}2 = 1.618\dots$ by itself, again and again. After a while something strange happens:

$$\begin{aligned} \varphi^{10} &= 122.9918\dots\\ \varphi^{20} &= 15126.99993\dots\\ \varphi^{30} &= 1860497.9999994\dots \end{aligned}$$

The powers come closer and closer to integers. Now try $\beta = \frac{1 + \sqrt3}2 = 1.366\dots$ It looks like a close relative. But $\beta^{10} = 22.624\dots$, $\beta^{20} = 511.888\dots$, $\beta^{30} = 11581.459\dots$, and no pattern appears.

Without a calculator one sees a difference, too. We have $\varphi^2 = \varphi + 1$. So $\varphi^3 = \varphi^2 + \varphi = 2\varphi + 1$, and

$$\varphi^4 = 3\varphi + 2, \qquad \varphi^5 = 5\varphi + 3, \qquad \varphi^6 = 8\varphi + 5, \quad \dots$$

However long we go on, [no fraction appears][^powers]. For the second number $\beta^2 = \beta + \frac12$, and

:::aloud
$\varphi^{10}$ | phi to the ten
$\sqrt[3]{10}$ | the third root of ten
:::

$$\begin{aligned} \beta^3 &= \tfrac32\beta + \tfrac12, & \beta^4 &= 2\beta + \tfrac34,\\ \beta^5 &= \tfrac{11}4\beta + 1, & \beta^6 &= \tfrac{15}4\beta + \tfrac{11}8, \quad \dots \end{aligned}$$

The denominators grow: $2, 2, 4, 4, 8, \dots$ Both numbers are written as halves. But if one multiplies, the first behaves as if there were nothing to halve.

[^powers]: ![powers]
  The point $(x, y)$ stands for $x + y\varphi$ at the left and for $x + y\beta$ at the right. Across: $x$. Upwards: $y$. The points are the first powers, with the exponents $0$ to $5$. At the left they stay on the grid. At the right they leave it, and we shall see that they leave every finer grid too.

:::write guess line
Which numbers would you call whole, beside $0, \pm1, \pm2, \dots$? Look for one condition that all these and $\sqrt2$ and $\varphi$ satisfy, and $\frac12$ and $\beta$ do not.
:::

## An equation that never divides

If a number is a root of a polynomial with rational coefficients, other than $0$, then it is a root of one with integer coefficients. One multiplies by a common denominator. For $\frac23$ take $3X - 2$. So this alone does not make a number whole.

But look at what the equation of $\varphi$ does. It says $\varphi^2 = \varphi + 1$: the highest power is an integer combination of the lower ones. With it we replaced high powers by lower ones, and we never had to divide. With $3X - 2$ we would have to divide by $3$. What matters is the coefficient in front.

:::atom grp.chars.integers | Whole numbers
A complex number is an *algebraic integer* if it is a root of a polynomial with integer coefficients and leading coefficient $1$.
:::

We shall also say that such a number is *whole*. Many books say *integral over $\mathbb Z$*. All three mean the same. The numbers $0, \pm1, \pm2, \dots$ will be called *integers*, as always. They are whole, because $n$ is a root of $X - n$.

:::pause
Show that these numbers are whole: $\sqrt[3]{10}$, $\ i$, $\ \varphi$, $\ \sqrt{2 + \sqrt3}$.
+++
They are roots of $X^3 - 10$, $X^2 + 1$, $X^2 - X - 1$. For the last one let $x = \sqrt{2 + \sqrt3}$. Then $(x^2 - 2)^2 = 3$, so $x$ is a root of $X^4 - 4X^2 + 1$.
:::

To show that a number is whole, one equation is enough. To show that it is *not* whole, one must exclude all of them. Perhaps $\beta$ is a root of some polynomial of this kind, of degree $100$?

::drills equation

## What we may ask of the word

If the word is good, three things should be true. The first: among the fractions nothing new should be whole.

:::atom grp.chars.integers | Nothing new among the fractions
A rational number that is an algebraic integer is an integer.
:::

*Why.* Let $\frac ab$ be a root of $X^n + c_{n-1}X^{n-1} + \dots + c_0$, where $a$ and $b \ge 1$ are integers without a common prime factor and all $c_i$ are integers. Put it in and multiply by $b^n$:

$$a^n = -b\,\big(c_{n-1}a^{n-1} + c_{n-2}a^{n-2}b + \dots + c_0b^{n-1}\big) .$$

So $b$ divides $a^n$. A prime factor of $b$ would divide $a^n$, and [so it would divide $a$][^prime]. Hence $b$ has no prime factor, and $b = 1$.

[^prime]: If a prime number divides a product, it divides one of the factors. [Why can a number not be factored in two ways?](/read/dev.nt.division.exponents.one-factorisation) There this showed that the square root of an integer $\ge 0$ is an integer or irrational. Here we have the same for the real roots of every polynomial with integer coefficients and leading coefficient $1$.

The second: sums and products of whole numbers should be whole. Is $\sqrt[3]{10} + \varphi$ whole? An equation for it is hard to guess. So we look for a condition that is easier to use.

Take $\alpha = \sqrt2 + \sqrt3$ and the list $1, \sqrt2, \sqrt3, \sqrt6$. [Multiply each of them][^square] by $\alpha$:

$$\begin{aligned} \alpha \cdot 1 &= \sqrt2 + \sqrt3, & \alpha \cdot \sqrt2 &= 2 + \sqrt6,\\ \alpha \cdot \sqrt3 &= 3 + \sqrt6, & \alpha \cdot \sqrt6 &= 3\sqrt2 + 2\sqrt3 . \end{aligned}$$

Only integer combinations of the list come out.

[^square]: ![square]
  Times $\sqrt2$ is a step along the solid lines, times $\sqrt3$ along the dashed ones. A step back gives the factor $2$ or $3$. So one never leaves the integer combinations of the four numbers.

:::atom grp.chars.integers | The test with a list
A complex number $\alpha$ is an algebraic integer if and only if it is an eigenvalue of a square matrix with integer entries.

In other words: $\alpha$ is an algebraic integer if and only if there is a finite list of complex numbers $v_1, \dots, v_r$, not all $0$, such that each product $\alpha v_i$ is a combination of $v_1, \dots, v_r$ with integer coefficients.
:::

The two sentences say the same. Write the coefficients of $\alpha v_i$ into the row $i$ of a matrix $M$, and the list as a column $v \ne 0$. Then $Mv = \alpha v$.

*Why.* If $\alpha$ is a root of $X^n + c_{n-1}X^{n-1} + \dots + c_0$ with integers $c_i$, take the list $1, \alpha, \dots, \alpha^{n-1}$. All products except the last are in the list again. The last one is $\alpha^n$, and the equation makes it an integer combination. Conversely, let $Mv = \alpha v$ with $v \ne 0$. Then $\det(\alpha I - M) = 0$. So $\alpha$ is a root of $\det(XI - M)$. This polynomial has integer coefficients, because a determinant is made by adding and multiplying, and its leading coefficient is $1$.

:::atom grp.chars.integers | Sums and products
Sums and products of algebraic integers are algebraic integers.
:::

*Why.* Let $1, \alpha, \dots, \alpha^{n-1}$ be the list for $\alpha$ and $1, \gamma, \dots, \gamma^{m-1}$ the one for $\gamma$. Take all products $\alpha^i\gamma^j$ of a number from the first list and one from the second. Multiplication by $\alpha$ sends each of them to an integer combination of them, and so does multiplication by $\gamma$. Hence $\alpha + \gamma$ and $\alpha\gamma$ do so too. As $1$ is in the list, not all are $0$.

This is [an argument that we know][^second] from sums of algebraic numbers. There the coefficients were rational. Now we see that no denominators come in on the way.

[^second]: [Why does the sum of two roots satisfy an equation too?](/read/dev.fld.extensions.algebraic-elements.sum-of-two-roots) There were two proofs, and one of them kept an eye on the coefficients. This is the one.

:::pause
Back to the calculator. Why is $\varphi^{20} = 15126.99993\dots$ so close to an integer? Use the number $\psi = \frac{1 - \sqrt5}2 = -0.618\dots$
+++
The number $\psi$ is the other root of $X^2 - X - 1$, so it is whole. Then $s = \varphi^{20} + \psi^{20}$ is whole. And it is rational: if $\varphi^{20} = x + y\sqrt5$ with rational $x$ and $y$, then $\psi^{20} = x - y\sqrt5$, since one calculates in the same way with $-\sqrt5$ in the place of $\sqrt5$. So $s = 2x$, and $s$ is an integer.

But $\psi^{20}$ is tiny, about $0.00007$. So $\varphi^{20}$ is almost the integer $s = 15127$. In the same way $\varphi^k$ differs from the integer $\varphi^k + \psi^k$ only by $\psi^k$, and this tends to $0$.
:::

::live nt-whole/own-powers show=near

:::atom nt.whole.number-field | Number fields and their whole numbers
A *number field* is a field $K$ with $\mathbb Q \subseteq K \subseteq \mathbb C$ that has finite dimension over $\mathbb Q$. The algebraic integers in $K$ form a ring. It is called the *ring of integers* of $K$ and is written $\mathcal O_K$.
:::

That they form a *ring* means that sums, differences and products of whole numbers in $K$ are again whole numbers in $K$, and that $0$ and $1$ are among them. This is what we have just shown, since $-1$ is whole. And what we know about fractions says $\mathcal O_K \cap \mathbb Q = \mathbb Z$.

:::aloud
$\mathcal O_K$ | O K, or: the ring of integers of K
$\mathbb Q(\sqrt d)$ | Q adjoin the root of d
:::

## One polynomial decides

Now we return to $\beta$. It is a root of $X^2 - X - \frac12$, and this is its [minimal polynomial][^minimal], because $\beta$ is not rational. But is it enough to look at this one?

[^minimal]: The *minimal polynomial* of an algebraic number is the polynomial of least degree among those with rational coefficients and leading coefficient $1$ that vanish at it. All other rational polynomials that vanish there are multiples of it. [What can one new element satisfy?](/read/dev.fld.extensions.one-element.one-equation-or-none)

:::atom nt.whole.minimal | One polynomial decides whether a number is whole
Let $\alpha$ be an algebraic number, and let $m$ be its minimal polynomial over $\mathbb Q$. Then $\alpha$ is an algebraic integer if and only if all coefficients of $m$ are integers. In this case all complex roots of $m$ are algebraic integers.
:::

*Why.* If the coefficients are integers, $m$ is an equation of the right kind, for $\alpha$ and for all other roots.

Now let $\alpha$ be whole, a root of some $f$ with integer coefficients and leading coefficient $1$. We know nothing else about $f$. But $m$ divides $f$. So *every* root $\alpha_1, \dots, \alpha_n$ of $m$ is a root of $f$, and is whole. Multiply out:

$$m = (X - \alpha_1)(X - \alpha_2)\cdots(X - \alpha_n) .$$

Each coefficient of $m$ is made from the roots and $-1$ by adding and multiplying. So it is whole. It is also rational. So it is an integer.

We needed both facts here, the one on fractions and the one on sums and products. And $\beta$ is settled: the coefficient $-\frac12$ is not an integer, so there is no suitable polynomial, not of degree $100$ either.

:::pause
Let $d$ be an integer that is not a square. When is $\frac{1 + \sqrt d}2$ whole?
+++
It is a root of $X^2 - X + \frac{1 - d}4$, and this is the minimal polynomial, because the number is not rational. So it is whole exactly if $4$ divides $d - 1$. This holds for $5$ and $21$, and for $-3$, but not for $3$ or $11$.
:::

::drills minimal

## What the powers say

The third thing that we may ask is what we saw at the beginning: powers of a whole number should need no denominators. This is true, and it is even more than a wish. It decides.

Let $\alpha$ be algebraic of degree $n$, that is, let its minimal polynomial have degree $n$. Then every power of $\alpha$ is $x_0 + x_1\alpha + \dots + x_{n-1}\alpha^{n-1}$ with [exactly one list][^coordinates] of rational coefficients. We call them its *coordinates*.

[^coordinates]: Divide $X^k$ by the minimal polynomial $m$. The remainder has the same value at $\alpha$, and a degree below $n$. If there were two lists, their difference would be a polynomial of degree below $n$ that vanishes at $\alpha$, against the choice of $m$.

:::atom nt.whole.powers | Powers with a common denominator
Let $\alpha$ be an algebraic number of degree $n$.

(a) There is an integer $c \ge 1$ such that $c\alpha$ is an algebraic integer.

(b) If there is an integer $N \ge 1$ such that $N$ times every coordinate of every power $\alpha^k$, $k \ge 0$, is an integer, then $\alpha$ is an algebraic integer. Conversely, if $\alpha$ is an algebraic integer, then all these coordinates are integers, so $N = 1$ is enough.
:::

So there is nothing in between. Either the powers need no denominator at all, or no denominator is enough for all of them.

*Why (a).* For $\beta$ we have $2\beta^2 - 2\beta - 1 = 0$. Multiply by $2$, and you can read this as $(2\beta)^2 - 2\,(2\beta) - 2 = 0$. In general let $c\,\alpha^n + c_{n-1}\alpha^{n-1} + \dots + c_0 = 0$ with integers and $c \ge 1$. Multiply by $c^{n-1}$:

$$(c\alpha)^n + c_{n-1}(c\alpha)^{n-1} + c\,c_{n-2}(c\alpha)^{n-2} + \dots + c^{n-1}c_0 = 0 .$$

So every algebraic number is a whole number divided by a positive integer.

*Why (b).* If $\alpha$ is whole, its minimal polynomial has integer coefficients. So $\alpha^n$ is an integer combination of lower powers. Each further multiplication by $\alpha$ produces at most one $\alpha^n$, which we replace. No denominator can appear.

Conversely, let one denominator $N$ be enough. Let $A$ be the set of all integer combinations of the powers $1, \alpha, \alpha^2, \dots$ of $\alpha$, however high. In coordinates $A$ lies in the grid of the points whose coordinates are integers divided by $N$. It contains sums and differences of its elements, so it is a subgroup of this grid. And a subgroup of such a grid consists of the integer combinations of [finitely many of its elements][^grid], say $g_1, \dots, g_r$. They are not all $0$, since $1$ is in $A$. And multiplication by $\alpha$ sends $A$ into itself. So $g_1, \dots, g_r$ is a list as in the test, and $\alpha$ is whole.

[^grid]: *A fact that we use.* Every subgroup of $\mathbb Z^n$ is generated by at most $n$ elements. Multiplication by $N$ turns our grid into $\mathbb Z^n$. For $n = 1$ this is the page [on the subgroups of $\mathbb Z$](/read/dev.grp.foundations.subgroups-of-z.least-element). In general it is [a theorem on groups with a basis](/atom/grp.abelian.subgroups-of-free-abelian).

:::pause
Where does this proof break down for $\frac12$?
+++
No $N$ is enough, so $A$ does not lie in such a grid. And $A$ is not generated by finitely many elements: it consists of all fractions whose denominator is a power of $2$. Finitely many of them have a largest denominator, and their integer combinations never need a larger one. So they do not give all of $A$.
:::

:::recall guess
Did your condition look at one equation, or at the powers, or at something else?
:::

::drills powers

::live nt-whole/own-powers show=denominators

## What one does not see

If $\theta$ is whole, then so are all integer combinations of its powers. These are the numbers one can see. Are there others in the field $\mathbb Q(\theta)$, the smallest field that contains $\theta$? For $\theta = \sqrt d$ it consists of all $x + y\sqrt d$ with rational $x$ and $y$.

:::pause no
Let $\theta = \sqrt5$. Is every whole number of $\mathbb Q(\sqrt5)$ of the form $a + b\sqrt5$ with integers $a$ and $b$?
+++
No. The number $\varphi = \frac12 + \frac12\sqrt5$ is whole, and [it is not of this form][^missed].
:::

[^missed]: ![missed]
  The point $(x, y)$ is $x + y\sqrt5$. The dark points are the numbers $a + b\sqrt5$. The light ones are whole as well.

So the powers of $\sqrt5$ miss some whole numbers. This does not happen only with halves. Let $\theta = \sqrt[3]{10}$ and $\alpha = \frac{1 + \theta + \theta^2}3$. From $(\theta - 1)(1 + \theta + \theta^2) = \theta^3 - 1 = 9$ we get $\theta = 1 + \frac3\alpha$. Put this into $\theta^3 = 10$ and simplify:

$$\alpha^3 - \alpha^2 - 3\alpha - 3 = 0 .$$

So this third is whole too. The way a number is written does not show it.

For square roots we can find all whole numbers. A field $\mathbb Q(\sqrt d)$ is called *quadratic* if $d$ is an integer that is not a square. Let $d \ne 1$ be an integer that is not divisible by a square greater than $1$, and let $\alpha = x + y\sqrt d$ with rational $x$ and $y$. It is a root of

$$X^2 - 2x\,X + (x^2 - dy^2) .$$

If $y \ne 0$, then $\alpha$ is not rational, because $d$ is not a square, and this is the minimal polynomial. So $\alpha$ is whole exactly if $2x$ and $x^2 - dy^2$ are integers. For $y = 0$ this is true as well: a fraction whose square is an integer is an integer.

:::atom nt.ideals.integers | The whole numbers of a quadratic field
Let $d \ne 0, 1$ be an integer that no square greater than $1$ divides. The whole numbers of the field $\mathbb Q(\sqrt d)$ are

- the numbers $a + b\,\dfrac{1 + \sqrt d}2$ with integers $a$ and $b$, if $d \equiv 1 \pmod 4$;
- the numbers $a + b\sqrt d$ with integers $a$ and $b$, if $d \equiv 2$ or $3 \pmod 4$.
:::

*Why.* Let $u = 2x$ and $k = x^2 - dy^2$ be integers, and put $v = 2y$. Then $dv^2 = u^2 - 4k$ is an integer. If a prime number divided the denominator of $v$, its square would have to divide $d$. So $v$ is an integer, and $u^2 - dv^2 = 4k$ is divisible by $4$.

Squares have [the remainders $0$ and $1$ modulo $4$][^squares], for even and for odd numbers. If $d \equiv 1$, then $u$ and $v$ are both even or both odd, and so $\frac{u + v\sqrt d}2 = \frac{u - v}2 + v\,\frac{1 + \sqrt d}2$ is of the first form. If $d \equiv 2$ or $3$, then $v$ is even, so $4$ divides $u^2$, and $u$ is even too. Conversely, for a number of the second form $2x$ and $x^2 - dy^2$ are integers. For one of the first form they are $2a + b$ and $a^2 + ab + \frac{1 - d}4\,b^2$, and these are integers too.

[^squares]: Remainders can be multiplied. [What can one still do when only remainders are kept?](/read/dev.nt.division.linear-congruence.what-remainders-keep) If $v$ is odd, $u^2 \equiv dv^2 \equiv d$, and this must be $0$ or $1$.

So here two numbers, $1$ and one more, generate everything. For larger fields it is harder to be sure that nothing is missing, and in some fields [the powers of one number are never enough](/atom/nt.frobenius.false-monogenic), however one chooses it.

::drills missed

::live nt-whole/missed

## What carried the proofs

:::pause
Two facts were used again and again to prove the others. Which ones?
+++
*A list that is sent into its own integer combinations.* It proved that sums and products are whole, and that a number is whole if one denominator is enough for its powers.

*Whole and rational means integer.* It made the coefficients of the minimal polynomial integers, and the sum $\varphi^{20} + \psi^{20}$ too. To show that something is an integer, show that it is whole, and show separately that it is rational.
:::

::proofs one-list

The test with a list still works if $\mathbb Z$ is replaced by [another commutative ring](/atom/ring.comm.integral) and $\mathbb C$ by a field that contains it. For example, one may begin with the polynomials in one variable. (A *commutative ring* is a system in which one can add, subtract and multiply by the usual rules.)

:::write whole-proof proof | One polynomial decides, with nothing in front of you
Let $\alpha$ be a complex number that is a root of a polynomial with integer coefficients and leading coefficient $1$. Prove that the minimal polynomial of $\alpha$ over $\mathbb Q$ has integer coefficients.

You may use three facts. Sums and products of algebraic integers are algebraic integers. A rational algebraic integer is an integer. The minimal polynomial divides every polynomial with rational coefficients that vanishes at $\alpha$.
+++ hint
Look at all roots of the minimal polynomial, not only at $\alpha$.
+++
Let $f$ be a polynomial with integer coefficients and leading coefficient $1$ such that $f(\alpha) = 0$, and let $m$ be the minimal polynomial. Then $f = mg$ for some polynomial $g$ with rational coefficients. If $\alpha'$ is a complex root of $m$, then $f(\alpha') = m(\alpha')\,g(\alpha') = 0$. So all complex roots of $m$ are algebraic integers.

Over $\mathbb C$ we have $m = (X - \alpha_1)\cdots(X - \alpha_n)$ with these roots. Multiply out. Each coefficient is a sum of products of the numbers $-\alpha_i$, or it is $1$. And $-\alpha_i = (-1)\cdot\alpha_i$ is an algebraic integer. So each coefficient is an algebraic integer.

The coefficients are also rational, by the definition of $m$. So they are integers.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A fraction bar in the way a number is written says little. Ask what happens when one multiplies.
- To see that a number is whole, look for a finite list of numbers, not all $0$, that it sends into the integer combinations of this list.
- To show that a number is an integer, show that it is whole and that it is rational.
- To exclude all polynomials at once, look at the minimal one.
- Before you say that you have found all whole numbers of a field, try fractions of those you know.
:::

## Problems

::problem x.nt.whole.angles

:::write crystals proof | Why no flat crystal repeats after a fifth of a turn
A *grid* in the plane consists of all points $ka + lb$ with integers $k$ and $l$, where $a$ and $b$ are two arrows that do not lie on one line through $0$. The shifts that send a flat crystal into itself form such a grid. If the crystal also looks the same after a turn about some point, then the turn about $0$ through the same angle sends this grid into itself.

(a) A rotation about $0$ through the angle $t$ sends a grid into itself. Show that $2\cos t$ is an integer, and list the possible angles. Is $72^\circ$, a fifth of a turn, among them?

(b) Let $\zeta = \cos72^\circ + i\sin72^\circ$, and let $A$ be the set of all integer combinations of $1, \zeta, \zeta^2, \zeta^3$ in the plane of complex numbers. Show that the rotation through $72^\circ$ sends $A$ into itself.

(c) So $A$ cannot be a grid. Show this directly: find points of $A$ other than $0$ that are as close to $0$ as you like. You may use that $2\cos72^\circ = \frac{\sqrt5 - 1}2$.
+++ hint
For (a): write the rotation as a matrix, once with the arrows $a, b$ as basis and once with two perpendicular arrows of length $1$. The trace is the same.
+++ hint
For (b): $\zeta^5 = 1$ and $\zeta \ne 1$, so $1 + \zeta + \zeta^2 + \zeta^3 + \zeta^4 = 0$.
+++
(a) The rotation sends $a$ and $b$ to integer combinations of $a$ and $b$. So in this basis its matrix has integer entries, and its trace is an integer. In a basis of two perpendicular arrows of length $1$ the matrix is $\begin{pmatrix}\cos t & -\sin t\\ \sin t & \cos t\end{pmatrix}$, with the trace $2\cos t$. The trace, the sum of the entries on the diagonal, does not depend on the basis. So $2\cos t$ is one of $-2, -1, 0, 1, 2$, and $t$ is a multiple of $60^\circ$ or of $90^\circ$. All these angles occur, for a grid of equilateral triangles and for a grid of squares. The angle $72^\circ$ is not among them.

(b) The rotation is multiplication by $\zeta$. It sends $1, \zeta, \zeta^2$ to the next number of the list, and $\zeta^3$ to $\zeta^4 = -1 - \zeta - \zeta^2 - \zeta^3$. So it sends integer combinations to integer combinations.

(c) By (b) all powers of $\zeta$ are in $A$, so products of elements of $A$ are in $A$. The number $w = \zeta + \zeta^4 = 2\cos72^\circ = \frac{\sqrt5 - 1}2 = 0.618\dots$ is in $A$, and so are $w^2, w^3, \dots$ They are not $0$, and they tend to $0$. In a grid this is impossible, because only finitely many of its points lie within a given distance from $0$, and so one of those other than $0$ is nearest.

A grid needs just two arrows, and so the trace of its integer matrix is the trace $2\cos t$ of the rotation of the plane. The set $A$ needs four. There the matrix also has integer entries, but its trace is $-1$ and not $2\cos72^\circ$. In 1984 real materials were reported whose patterns look the same after a fifth of a turn. They have no grid of shifts, and they are called quasicrystals.
:::

:::write circle proof | When all roots stay on the circle
Let $\alpha$ be an algebraic integer, and suppose that *all* complex roots of its minimal polynomial have the absolute value $1$. Show that $\alpha^k = 1$ for some $k \ge 1$.

Show also that this is false for algebraic numbers that are not whole. Try $\frac{3 + 4i}5$.
+++ hint
Let $\alpha_1, \dots, \alpha_n$ be the roots of the minimal polynomial, and look at the polynomials $(X - \alpha_1^k)\cdots(X - \alpha_n^k)$ for $k = 1, 2, 3, \dots$ You may use that their coefficients are rational.
+++ hint
How large can the coefficients be? How many such polynomials are there?
+++
Let $f_k = (X - \alpha_1^k)\cdots(X - \alpha_n^k)$. Its coefficients do not change if the $\alpha_i$ are permuted. So they are rational: by the theorem on symmetric polynomials a symmetric expression in the roots can be written with the coefficients of the minimal polynomial. They are made from whole numbers by adding and multiplying, so they are whole. Hence they are integers.

The coefficient of $X^{n-j}$ is, up to the sign, a sum of $\binom nj$ products of absolute value $1$. So its absolute value is at most $\binom nj$. There are only finitely many polynomials of degree $n$ with integer coefficients within these bounds, and together they have finitely many roots. All the powers $\alpha, \alpha^2, \alpha^3, \dots$ are among these roots. So two of them are equal, $\alpha^k = \alpha^l$ with $k < l$. As $\alpha \ne 0$, we get $\alpha^{l - k} = 1$.

The number $\frac{3 + 4i}5$ has the minimal polynomial $X^2 - \frac65X + 1$, with the roots $\frac{3 \pm 4i}5$ of absolute value $1$. It is not whole. If a power were $1$, it would be a root of $X^k - 1$ and so whole. The first step breaks down: the coefficients of $f_k$ are rational, but they need not be integers, and so there may be infinitely many such polynomials.
:::
