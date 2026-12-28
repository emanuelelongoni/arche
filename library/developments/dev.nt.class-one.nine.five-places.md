---
id: dev.nt.class-one.nine.five-places
title: Why does the list end at 163?
status: draft
commission: docs/commissions/trust-2026-12/20-the-last-one.md
checks: dev.nt.class-one.nine.five-places/checks/
mathematics: dev.nt.class-one.nine.five-places/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A calculator with enough digits says

$$e^{\pi\sqrt{163}} = 262537412640768743.99999999999925\ldots$$

Twelve nines after the point. There is no reason why this number should come so near to an integer.

And here is something that Leonhard Euler noticed. For $n = 0, 1, 2, \dots, 39$ all the numbers $n^2 + n + 41$ are prime. Now $4 \cdot 41 - 1 = 163$.

Both have the same cause. Take the numbers $x + y\omega$ with integers $x, y$ and $\omega = \frac{1 + \sqrt{-163}}2$. One can add and multiply them, and factor them, and [each has only one factorisation][^one]. This is rare. For the square roots of $-d$ it is known to happen for

$$d = 1,\ 2,\ 3,\ 7,\ 11,\ 19,\ 43,\ 67,\ 163 .$$

[^one]: Up to the order and up to units. For such rings this is the same as: every ideal consists of the multiples of one element. If $d$ leaves the remainder $3$ on division by $4$ one takes $\omega = \frac{1 + \sqrt{-d}}2$, otherwise $\omega = \sqrt{-d}$. [What does a prime split into if there is no number to divide it?](/read/dev.nt.whole.splitting.no-number-to-divide)

One can test the next $d$, and the next. Nobody ever found a tenth. In 1801 Carl Friedrich Gauss published [tables of this kind][^gauss], and he supposed that such lists end. But a search never ends.

[^gauss]: *Disquisitiones arithmeticae*, article 303, for quadratic forms $ax^2 + 2bxy + cy^2$. The middle coefficient is even there, so his tables count a little differently.

:::write guess line
How could anybody ever know that there is no tenth? What kind of argument could rule out infinitely many $d$ at once?
:::

## One shape

Draw the numbers $x + y\omega$ in the plane. They form a lattice. Call it $\mathcal O$. An ideal is a smaller lattice in it, which is mapped into itself if one multiplies by $\omega$.

The multiples of one number $\alpha$ form such an ideal, $\alpha\mathcal O$. To multiply by $\alpha$ is to turn the plane and to stretch it. So $\alpha\mathcal O$ is [the whole lattice again][^turned], turned and stretched. It has the same *shape*.

[^turned]: ![turned]
  For $d = 11$: the lattice $\mathcal O$, and in it the multiples of $\omega$.

:::pause
Suppose that an ideal $I$ has the same shape as $\mathcal O$. So $I = \alpha\mathcal O$ with some complex number $\alpha$. Why does $\alpha$ belong to $\mathcal O$?
+++
Because $1$ belongs to $\mathcal O$, and so $\alpha = \alpha \cdot 1$ belongs to $I$. So the ideals with the shape of $\mathcal O$ are exactly those that consist of the multiples of one element.
:::

So the question is: for which $d$ do all ideals have one shape? There are always only [finitely many shapes](/atom/nt.ideals.class-finite). A mirror image counts as another shape if it cannot be reached by turning.

::live nt-class-one/shapes

Most of the numbers $d$ can be sent away at once. If two different primes divide the discriminant, there are [at least two shapes](/atom/nt.genus.classes). What remains is $1$, $2$ and the primes $p$ that leave the remainder $3$ on division by $4$. If $p$ even leaves the remainder $7$ on division by $8$, then $2$ splits, and there is an ideal of norm $2$.

:::pause
Let $p$ leave the remainder $7$ on division by $8$, and suppose that there is only one shape. Show that $p = 7$.
+++
The ideal of norm $2$ consists of the multiples of some $\frac{x + y\sqrt{-p}}2$ with integers $x$ and $y$. Its norm is $\frac{x^2 + py^2}4 = 2$. So $x^2 + py^2 = 8$. As $8$ is not a square, $y \ne 0$. So $p \le 8$.
:::

So we are left with the primes $p > 3$ that leave the remainder $3$ on division by $8$. There are infinitely many: $11, 19, 43, 59, 67, 83, \dots$ We have to find out which of them have only one shape.

## A number for every shape

Is there a number that one can calculate from a lattice and that depends only on its shape? One takes sums over all points $\lambda \ne 0$ of the lattice $\Lambda$:

$$g_2 = 60\sum\frac1{\lambda^4}, \qquad g_3 = 140\sum\frac1{\lambda^6} .$$

If one stretches and turns $\Lambda$ by $\mu$, then $g_2$ is divided by $\mu^4$ and $g_3$ by $\mu^6$. In the quotient

$$j = 1728\,\frac{g_2^3}{g_2^3 - 27g_3^2}$$

the factor $\mu$ disappears.

:::atom nt.class-one.lattices | The number of a shape
Two lattices have the same $j$ if and only if they have the same shape. Two numbers $g_2$ and $g_3$ with $g_2^3 \ne 27g_3^2$ belong to exactly one lattice.
:::

How large is $j$? For the lattice with the points $x + yz$, where $z$ lies in the upper half plane, put $q = e^{2\pi iz}$. Then $j$ is $\frac1q + 744$ and a rest that is [very small](/atom/nt.modforms.j-size) if $z$ is high up. For $z = \omega = \frac{1 + \sqrt{-163}}2$ we get $q = -e^{-\pi\sqrt{163}}$, and so

$$j(\mathcal O) \approx -e^{\pi\sqrt{163}} + 744 .$$

The error is less than $10^{-12}$. So the riddle of the many nines is solved as soon as we know that $j(\mathcal O)$ is an integer.

::live nt-class-one/shapes show=j

:::atom nt.class-one.integer | One shape makes an integer
If all ideals of $\mathcal O$ have the same shape, then $j(\mathcal O)$ is an integer.
:::

One half of this comes from a smaller copy. The ideal $\sqrt{-p}\,\mathcal O$ has the shape of $\mathcal O$, and it is one of the $p + 1$ sublattices of index $p$ in $\mathcal O$. From this one gets [an equation for $j(\mathcal O)$](/atom/nt.class-one.whole) with integer coefficients and leading coefficient $1$ or $-1$. So if $j(\mathcal O)$ is a fraction at all, it is an integer. But why should it be a fraction?

## A symmetry that tears the plane

A number that satisfies an equation with rational coefficients is called algebraic. The field $\overline{\mathbb Q}$ of all these numbers has very many symmetries, that is, bijections $\sigma$ with $\sigma(a + b) = \sigma(a) + \sigma(b)$ and $\sigma(ab) = \sigma(a)\sigma(b)$. The rational numbers are [exactly those](/atom/fld.infinite-galois.krull) that no symmetry moves. So we have to show that no $\sigma$ moves $j(\mathcal O)$.

It is tempting to apply $\sigma$ to the points of the lattice.

:::pause
Why does this lead nowhere?
+++
The numbers $g_2$ and $g_3$ are infinite sums, and $\sigma$ respects finite sums only. Except for the identity and one other, these symmetries are not continuous: they tear the plane to pieces. And $\sigma$ is not even defined on numbers that are not algebraic.
:::

But a lattice is also given by two numbers, $g_2$ and $g_3$. We can choose the size of the lattice such that both are algebraic. Then we let $\sigma$ act on these two numbers. They belong to a lattice again, which we call $\Lambda^\sigma$. What does it have in common with $\Lambda$?

Weierstrass's [function $\wp$][^wp] of the lattice helps. Suppose that $\alpha\Lambda$ is contained in $\Lambda$. Then $\wp(\alpha z)$ has all points of $\Lambda$ as periods, like $\wp(z)$ itself, and it is even. So it is a rational function of $\wp(z)$,

$$\wp(\alpha z) = R(\wp(z)) .$$

[^wp]: $\wp(z) = \frac1{z^2} + \sum\bigl(\frac1{(z - \lambda)^2} - \frac1{\lambda^2}\bigr)$, summed over all $\lambda \ne 0$ in $\Lambda$. It has the points of $\Lambda$ as periods and as poles, and it satisfies $\wp'^2 = 4\wp^3 - g_2\wp - g_3$. [Every even function](/atom/ana.elliptic.field) with these periods that has only poles is a rational function of it.

:::pause
Let $\Lambda = \mathbb Z[i]$. Which rational function belongs to $\alpha = i$?
+++
If one puts $iz$ in the place of $z$ in the series, and also $i\lambda$ in the place of $\lambda$, which only changes the order of the points, each square gets the factor $i^2 = -1$. So $\wp(iz) = -\wp(z)$, and $R(X) = -X$.
:::

The coefficients of $R$ are made of $g_2$, $g_3$ and $\alpha$ by the four operations. And that $R$ belongs to a multiplication can be said by [one equation](/atom/nt.class-one.multiplication) between rational functions, without a single point of the lattice. To such an equation one may apply $\sigma$.

:::atom nt.class-one.conjugate | The multiplications travel along
If $\alpha\Lambda$ is contained in $\Lambda$, then $\sigma(\alpha)\Lambda^\sigma$ is contained in $\Lambda^\sigma$.
:::

Now everything fits together. Let $\Lambda$ be $\mathcal O$ in a suitable size. It is mapped into itself by $\omega$. So $\Lambda^\sigma$ is mapped into itself by $\sigma(\omega)$, and this is $\omega$ or $1 - \omega$. So it is mapped into itself by all of $\mathcal O$. Up to turning and stretching such a lattice is an ideal. But there is only one shape! So $\Lambda^\sigma$ has the shape of $\Lambda$, and $\sigma$ does not move $j(\mathcal O)$. It has nowhere to go.

:::pause
Suppose that there are three shapes. What does the same argument say about $j(\mathcal O)$?
+++
Each $\sigma$ takes $j(\mathcal O)$ to the number of one of the three shapes. So it can take at most three values, and $j(\mathcal O)$ satisfies an equation of degree at most three with rational coefficients.
:::

::drills symmetry

## Points of order three

For some primes with a single shape one can calculate $j(\mathcal O)$ so exactly that only one integer is possible:

$$\begin{aligned}p &= 11: & j &= -32768 = -32^3\\ p &= 19: & j &= -884736 = -96^3\\ p &= 43: & j &= -884736000 = -960^3\\ p &= 67: & j &= -147197952000 = -5280^3\end{aligned}$$

All of them are cubes. This is no accident.

Divide the lattice by three. Up to the points of $\Lambda$ there are eight points $z \ne 0$ for which $3z$ lies in $\Lambda$. As $\wp$ is even, $z$ and $-z$ give the same value. So there are four values $x_1, x_2, x_3, x_4$. One can calculate that

$$g_2^3 - 27g_3^2 = \Bigl(-3(x_1x_2 + x_3x_4) - \frac{g_2}2\Bigr)^3 .$$

So the denominator of $j$ is a cube, and the numerator $1728g_2^3 = (12g_2)^3$ is one too. But a cube of what? One has to divide the four values into two couples, and this can be done in three ways. They give the three cube roots, and in general a symmetry may exchange them.

Here we have something that chooses one of the three ways. Choose the size of the lattice such that $g_2$ and $g_3$ are rational. Multiplication by $\delta = \sqrt{-p}$ moves the eight points. As $\delta^2 = -p$ is $1$ or $-1$ modulo $3$, doing it twice changes nothing but a sign. So on the four values it is an exchange, and it [divides them into two couples][^couples].

[^couples]: ![couples]
  The nine points modulo $\Lambda$, if $p$ leaves the remainder $1$ on division by $3$. Each line through $0$ carries one pair $\{z, -z\}$, so one value. Multiplication by $\delta$ exchanges the two full lines, and it exchanges the two dotted ones.

And the symmetries respect the couples. For let $\sigma$ be a symmetry that fixes $\sqrt{-p}$. It takes $\wp(z)$ to $\wp(s(z))$, where $s$ permutes the eight points. Because $\sigma$ can be applied to the rational functions $R$, we have $s(\alpha z) = \alpha s(z)$ for all $\alpha$ in $\mathcal O$. All eight points are multiples of one of them. So $s$ is known as soon as one knows what it does to this one, and it is itself a multiplication.

:::atom nt.class-one.torsion | Symmetries multiply
Let $n \ge 2$. On the points $z$ with $nz \in \Lambda$ each symmetry that fixes $\sqrt{-p}$ acts as the multiplication by one number $u$ of $\mathcal O$.
:::

But two multiplications can be exchanged, $u\delta = \delta u$. So $\sigma$ takes couples to couples, and it fixes $x_1x_2 + x_3x_4$. So the cube root of $g_2^3 - 27g_3^2$ lies in the field $\mathbb Q(\sqrt{-p})$.

:::write rational proof | Down to the rational numbers
Let $p > 3$, and let $\kappa \ne 0$ be a number of the field $\mathbb Q(\sqrt{-p})$ whose cube is rational. Show that $\kappa$ is rational.
+++ hint
Compare $\kappa$ with its complex conjugate.
+++
We have $\bar\kappa^3 = \overline{\kappa^3} = \kappa^3$. So $\zeta = \frac{\bar\kappa}\kappa$ lies in the field, and $\zeta^3 = 1$. If $\zeta$ were not $1$, it would be $\frac{-1 \pm \sqrt{-3}}2$, and $\sqrt{-3}$ would lie in the field. This is only so for $p = 3$. So $\bar\kappa = \kappa$. The real numbers in the field are the rational ones.
:::

:::atom nt.class-one.cube | A cube
Let $p > 3$ be a prime that leaves the remainder $3$ on division by $4$. If there is only one shape, then $j(\mathcal O) = \gamma^3$ with an integer $\gamma \ne 0$.
:::

::drills thirds

## Points of order eight

One cube does not help much. There are infinitely many cubes. We need a second fact of the same kind, and it comes from the points that one gets by halving three times.

The points with $2z \in \Lambda$ give three values $e_1, e_2, e_3$ of $\wp$. Write $d_1 = e_2 - e_3$, $d_2 = e_3 - e_1$ and $d_3 = e_1 - e_2$. One can calculate that the three numbers

$$\frac{16\,d_1^2}{d_2d_3}, \qquad \frac{16\,d_2^2}{d_1d_3}, \qquad \frac{16\,d_3^2}{d_1d_2}$$

are the solutions of the equation

$$(X - 16)^3 = j\,X .$$

For our lattices $j$ is a large negative number. Then exactly one solution $t$ is real, and it lies between $0$ and $1$. It is no rational number, and $\mathbb Q(t)$ is a field of degree three.

Now watch the square roots. There is a number whose square is $d_1$, and it can be calculated from a point of order four. The same holds for $d_2$ and $d_3$. A symmetry that fixes $e_1, e_2, e_3$ can change the sign of each square root. If it could choose the three signs freely, all would be lost. But it acts on all these points as the multiplication by *one* number $u$. And this forces the [three signs to be equal][^signs].

[^signs]: Here one needs that $p$ leaves the remainder $3$ on division by $8$. Then $1, \omega, \omega^2$ are the three classes modulo $2$ that are not $0$, and multiplication by $\omega$ turns $e_1, e_2, e_3$ into each other in a circle. What $u$ does at one of them it does at all.

So the quotient of two such square roots is not moved. It belongs already to the field that $e_1, e_2, e_3$ and $\sqrt{-p}$ generate. One more halving, with points of order eight, gives a square root once more, and again $u$ is not free enough to spoil it.

:::atom nt.class-one.fourth-power | A fourth root that needs no new field
Let $p > 3$ be a prime that leaves the remainder $3$ on division by $8$, and let there be only one shape. The real solution $t$ of $(X - 16)^3 = j(\mathcal O)X$ is $w^4$ with a number $w$ of the field $\mathbb Q(t)$.
:::

Kurt Heegner published a proof along this way in 1952. He built on theorems of Heinrich Weber, and it was said that there was a gap. He died in 1965. Then two other proofs came almost at the same time, by [Alan Baker and by Harold Stark][^others]. In 1969 Stark went through Heegner's paper again and found that what was missing could be filled in easily.

[^others]: Baker 1966, with logarithms of algebraic numbers, a quite different way. Stark 1967. The paper of 1969 is "On the 'gap' in a theorem of Heegner", *Journal of Number Theory* 1, 16–27.

## Two integers

We know two things: $j(\mathcal O) = \gamma^3$, and $t = w^4$. Put them together. Let $s = \frac{t - 16}\gamma$. Then $s$ lies in $\mathbb Q(t)$, and $s^3 = t$.

:::pause
So $t$ is a third power and a fourth power in this field. Show that it is a twelfth power.
+++
Let $x = \frac{w^3}{s^2}$. Then $x^{12} = \frac{w^{36}}{s^{24}} = \frac{t^9}{t^8} = t$. One even has $x^3 = \frac{w^9}{s^6} = \frac{w^9}{w^8} = w$ and $x^4 = x \cdot w = \frac{w^4}{s^2} = s$.
:::

This $x$ is a solution of a cubic equation with *integer* coefficients, say

$$X^3 - aX^2 + bX - c = 0 .$$

Its three solutions have the fourth powers that satisfy the equation for $s$. And from $\gamma s = s^3 - 16$ we read off this equation: it is $X^3 - \gamma X - 16 = 0$. It has no term with $X^2$. So the fourth powers of the three solutions have the sum $0$, and their product is $16$.

The product says $c^4 = 16$. So $c$ is $2$ or $-2$, and if we replace $x$ by $-x$ we may take $c = 2$. The sum is a condition on $a$ and $b$.

:::pause
Let $x_1, x_2, x_3$ be the solutions of $X^3 - aX^2 + bX - 2 = 0$. Express $x_1^4 + x_2^4 + x_3^4$ by $a$ and $b$. It helps to square twice.
+++
The squares have the sum $a' = a^2 - 2b$, and the products of two of them have the sum $b' = b^2 - 4a$. In the same way the fourth powers have the sum $a'^2 - 2b'$. This is

$$(a^2 - 2b)^2 - 2(b^2 - 4a) = 2(b - a^2)^2 - a^4 + 8a .$$
:::

So the infinitely many $p$ have disappeared. There is one curve, $2(b - a^2)^2 = a^4 - 8a$, and each $p$ with a single shape gives a point with integer coordinates on it.

::live nt-class-one/places

On this curve $a$ is even, $a = -2u$, and $b - a^2 = 2y$. This gives a simpler form of the same question.

:::atom nt.class-one.quartic | Six points
The integers $u, y$ with $y^2 = 2u(u^3 + 1)$ are $(-1, 0)$, $(0, 0)$, $(1, \pm2)$ and $(2, \pm6)$.
:::

Why no others? The factors $u$ and $u^3 + 1$ have no common divisor. So up to a sign and a factor $2$ each of them is a square, and one arrives at a few equations with a sixth power in them. Here is one of them.

:::write squares proof | Between two squares
Let $m$ and $s$ be integers with $m^6 + 1 = 2s^2$. Show that $m^2 = 1$.
+++ hint
$m^6 + 1 = (m^2 + 1)(m^4 - m^2 + 1)$. Can the two factors have a common divisor? Then compare the second factor with $(m^2 - 1)^2$ and with $m^4$.
+++
The number $m$ is odd. A common divisor of the two factors divides $m^4 - m^2 + 1 - (m^2 + 1)(m^2 - 2) = 3$. But $m^2 + 1$ is never divisible by $3$. So $\frac{m^2 + 1}2$ and $m^4 - m^2 + 1$ have no common divisor, and their product is $s^2$. So both are squares. If $m^2 > 1$, then

$$(m^2 - 1)^2 < m^4 - m^2 + 1 < (m^2)^2 .$$

Between the squares of two consecutive integers there is no square. So $m^2 = 1$.
:::

## Five places, five guests

The six points give [six values of $\gamma$](/atom/nt.class-one.six-values):

$$0, \quad -32, \quad -96, \quad -960, \quad -5280, \quad -640320 .$$

We know that $\gamma$ is not $0$. So five places are left. Two different $p$ cannot sit on the same place, because $j(\mathcal O) = \gamma^3$ determines the shape of $\mathcal O$, and the shape determines $\mathcal O$ itself.

:::pause
Why does the shape of $\mathcal O$ determine $\mathcal O$?
+++
Take all complex numbers $\alpha$ for which $\alpha\Lambda$ is contained in $\Lambda$. If one turns and stretches $\Lambda$, they stay the same. For $\Lambda = \mathcal O$ they are the elements of $\mathcal O$, since $1$ belongs to $\mathcal O$.
:::

And we know [five guests][^guests]: $11, 19, 43, 67$ and $163$. For each of them one checks by a small calculation that there is only one shape. All places are taken.

[^guests]: ![places]
  The proof does not say who sits where. It only counts the chairs.

:::atom nt.class-one.nine | The number 163 is the last
Let $d$ be a positive integer that no square greater than $1$ divides. In the ring of integers of $\mathbb Q(\sqrt{-d})$ every ideal consists of the multiples of one element if and only if $d$ is one of the numbers $1, 2, 3, 7, 11, 19, 43, 67, 163$.
:::

:::recall guess
Nobody had to look at large $d$. Each candidate leaves an integer point on one fixed curve, and there are few such points. The proof would have failed if there had been one more point on the curve. Then nobody could tell from this argument whether a tenth ring exists.
:::

::drills places

## The calculator again

Now read it all backwards. Who sits on $-640320$? The larger $p$ is, the larger is $e^{\pi\sqrt p}$. So [the order of the guests](/atom/nt.class-one.near-integer) is the order of the chairs, and $j(\mathcal O) = -640320^3$ for $p = 163$. So

$$e^{\pi\sqrt{163}} = 640320^3 + 744 - \varepsilon, \qquad 0 < \varepsilon < 10^{-12} .$$

Charles Hermite knew this near miss in 1859. It has smaller sisters:

$$\begin{aligned}e^{\pi\sqrt{43}} &= 884736743.99977\ldots\\ e^{\pi\sqrt{67}} &= 147197952743.9999986\ldots\end{aligned}$$

But the family ends with $163$, since there is no guest after it.

And Euler's primes? If $q \ge 2$ and all numbers $n^2 + n + q$ with $0 \le n \le q - 2$ are prime, then in the ring for $4q - 1$ [there is only one shape](/atom/nt.ideals.rabinowitsch), and conversely.

:::pause
For which $q \ge 2$ are all these numbers prime?
+++
$4q - 1$ must be one of $7, 11, 19, 43, 67, 163$. This gives $q = 2, 3, 5, 11, 17, 41$. One has to check before that no square divides $4q - 1$, and [this follows too](/atom/nt.class-one.prime-runs). So no polynomial of this kind does better than Euler's.
:::

And behind the large number stands a small equation. For $p = 163$ the point on the curve is $a = -4$, $b = 28$. [Solve](/atom/nt.class-one.eg-cubics) $X^3 + 4X^2 + 28X - 2 = 0$. The real solution is $x = 0.0707\ldots$, and

$$\frac{2^{12}}{x^{12}} - 24 = 262537412640768743.99999999999925\ldots$$

These are the digits from the beginning. The two numbers are not equal, but they differ only in the fifteenth place after the point.

With a positive number under the root everything is different. The ring is no lattice in the plane, and nobody knows whether the list of rings with only one kind of ideal ends. One supposes that it does not.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To rule out infinitely many cases, let each case leave a trace in one place where there is little room.
- A number that has nowhere to go under any symmetry is rational.
- One cannot apply such a symmetry to infinitely many points, but one can apply it to an equation.
- Symmetries that are multiplications can be exchanged with each other. So they cannot choose signs and couples freely.
- Sometimes it is enough to count the chairs and the guests.
:::

## Problems

:::write rounding proof | A value of j by rounding
For $p = 19$ there is only one shape. A calculator gives $e^{\pi\sqrt{19}} = 885479.78$, rounded to two places. For the lattice of the points $x + yz$ with $\operatorname{Im}z \ge 1$ and $q = e^{2\pi iz}$ one knows that $j$ differs from $\frac1q + 744$ by at most $492^2|q|$.

Find $j(\mathcal O)$. Do you need that it is a cube?
+++ hint
$q$ is negative here. How large is $492^2|q|$?
+++
For $z = \frac{1 + \sqrt{-19}}2$ we have $q = -e^{-\pi\sqrt{19}}$, so $\frac1q + 744 = -884735.78$, up to $0.005$. The error is at most $\frac{242064}{885479} < 0.28$. So $j(\mathcal O)$ lies between $-884736.07$ and $-884735.49$. It is an integer, so it is $-884736$. One does not need that it is a cube, but it is a good check: $884736 = 96^3$.
:::

:::write no-cube proof | What if one forgets the cube?
Suppose that we only knew that $j(\mathcal O)$ is an integer and that $t = w^4$ with $w$ in $\mathbb Q(t)$. Then $w$, or $-w$, is a solution of $X^3 - aX^2 + bX - 8 = 0$ with integers $a$ and $b$, and the fourth powers of the three solutions have the sum $48$.

1. Show that this means $2(b - a^2)^2 = (a - 2)^2(a^2 + 4a + 12)$.
2. Show that $a = 4l - 2$, $b = a^2 + 2(a - 2)k$ is a solution for all integers $k, l$ with $k^2 - 2l^2 = 1$.
3. There are infinitely many such $k$ and $l$. What does this say about the proof?
+++ hint
For the first part use the sum of the fourth powers with $c$ in the place of $2$: it is $(a^2 - 2b)^2 - 2(b^2 - 2ac)$.
+++
1. With $c = 8$ the sum is $a^4 - 4a^2b + 2b^2 + 32a = 48$. So $2(b - a^2)^2 = a^4 - 32a + 48$. Multiply out $(a - 2)^2(a^2 + 4a + 12)$, and you get the same.
2. $a^2 + 4a + 12 = (a + 2)^2 + 8 = 16l^2 + 8 = 8k^2$, and $2 \cdot 4(a - 2)^2k^2 = (a - 2)^2 \cdot 8k^2$.
3. There would be infinitely many chairs. The equation in integers would not bound the number of rings. So the proof needs that $j(\mathcal O)$ is a cube. This turns a curve with infinitely many integer points into one with six.
:::
