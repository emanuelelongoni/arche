---
id: dev.ana.complex.residue-paths.beside-the-line
title: Which definite integrals fall to residues?
status: draft
commission: the reading "which-definite-integrals-fall-residues" of the inquiry "residues" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.residue-paths.beside-the-line/checks/
mathematics: dev.ana.complex.residue-paths.beside-the-line/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

What is the area under $\dfrac1{1 + x^4}$ over the whole line? It lies between $1$ and $2.7$. [One can say so at once.][^rough] An antiderivative exists, and it is long: a logarithm and two arcus tangents.

[^rough]: Between $-1$ and $1$ the function is at most $1$, and outside it is at most $\frac1{x^4}$. So the area is at most $2 + \frac23$. Between $-1$ and $1$ it is at least $\frac12$, so the area is more than $1$.

There is another way. Take the two points

$$\frac{1 + i}{\sqrt2} \qquad\text{and}\qquad \frac{-1 + i}{\sqrt2} ,$$

change their signs, divide them by $4$, and add. The result is $-\frac{i\sqrt2}4$. Multiply it by $2\pi i$. This is $\frac\pi{\sqrt2} \approx 2.22$, and it is the area.

:::write guess line
The two points do not lie on the line. How can they know the area under the graph? Which property of these two points could matter?
:::

## Close the line

The two points are zeros of $1 + z^4$, so they are poles of the function $\frac1{1 + z^4}$. A residue tells what a *round trip* about a pole costs. But the line does not go round anything. So let us close it.

Go from $-R$ to $R$ on the line, and then back on a [large half circle][^half] above it. The way along the line gives, for large $R$, the area that we want. The round trip gives $2\pi i$ times the residues inside. What remains is the way back.

[^half]: ![half]
  The way for $\frac1{1 + z^4}$. There are four poles. Two of them lie inside.

:::pause
How much can the half circle contribute at most? (The absolute value of an integral is at most the length of the way times the greatest absolute value of the function on it.) What happens for $R \to \infty$?
+++
The half circle has the length $\pi R$. On it $|1 + z^4| \ge R^4 - 1$. So its part has at most the absolute value $\frac{\pi R}{R^4 - 1}$, and this tends to $0$. The way back is long, but it is almost free.
:::

So the area is $2\pi i$ times the sum of the residues above the line. At a zero $a$ of $1 + z^4$ the residue is [one divided by the slope][^slope], $\frac1{4a^3}$.

[^slope]: At a zero $a$ of order $1$ of $q$ the residue of $\frac pq$ is $\frac{p(a)}{q'(a)}$. [What happens near a hole?](/read/dev.ana.complex.removable.mended-by-a-square)

:::pause
Simplify $\frac1{4a^3}$ with $a^4 = -1$, and find the area.
+++
$\frac1{4a^3} = \frac a{4a^4} = -\frac a4$. These are the numbers of the beginning. With $a = \frac{\pm1 + i}{\sqrt2}$ the sum is $-\frac14 \cdot \frac{2i}{\sqrt2} = -\frac{i\sqrt2}4$. Times $2\pi i$ this is $\frac{\pi\sqrt2}2 = \frac\pi{\sqrt2}$.
:::

We have proved the residue theorem only for the edge of a disc. A half disc needs a word more. As for the disc, take the negative powers at the poles away. What is left has an antiderivative on the whole of a set $U$ like a half plane, so every closed path costs nothing. The powers $\frac1{(z - a)^m}$ with $m \ge 2$ cost nothing either. Only $\frac c{z - a}$ is left, and the price is $2\pi i\,c$ times the number of times that the path goes round $a$.

:::atom ana.complex.residue-paths | The residue theorem for closed paths
Let $U$ be an open set in the plane with a point $c$ such that for every $z$ in $U$ the segment from $c$ to $z$ lies in $U$. Let $f$ be holomorphic on $U$ but for finitely many different points $a_1, \dots, a_n$ of $U$, with at most a pole at each of them. Let $\gamma$ be a [closed path][^closed] in $U$ that meets none of these points. Then

$$\int_\gamma f(z)\,dz = 2\pi i\sum_{j = 1}^nn(\gamma, a_j)\operatorname{Res}_{a_j}f .$$

Here $n(\gamma, a) = \frac1{2\pi i}\int_\gamma\frac{dz}{z - a}$. This is a whole number.
:::

[^closed]: It is made of finitely many smooth pieces.

For the edge of a half disc, a rectangle or a piece of a cake, run through once counterclockwise, $n(\gamma, a)$ is $1$ for the points inside and $0$ for those outside. Why it is always whole is a story of its own: [How can an integral take only whole numbers as values?](/read/dev.ana.complex.winding.never-a-half)

:::recall guess
The points are the poles of the function above the line. The large way back costs nothing, so the line alone pays for the round trip. So the function on the line is bound to what happens beside the line.
:::

:::pause
For which quotients $\frac{p(x)}{q(x)}$ of polynomials does the same calculation work?
+++
First cancel all common factors. The line must not meet a pole, so then $q$ has no real zeros. And our estimate must show that the half circle is free: the length $\pi R$ times the greatest size must tend to $0$. For $p \ne 0$ this is so exactly if the degree of $q$ is larger than that of $p$ by at least $2$. This is also what one needs for the area between the graph and the line to be finite.
:::

::drills line

## The wrong function

Now let us find

$$\int_{-\infty}^\infty\frac{\cos x}{1 + x^2}\,dx .$$

Before we begin: as $|\cos x| \le 1$, the result is at most $\int\frac{dx}{1 + x^2} = \pi$.

Take $\frac{\cos z}{1 + z^2}$ and the half circle. The only pole above the line is $i$. The residue is $\frac{\cos i}{2i}$, and $\cos i = \frac{e^{-1} + e}2 \approx 1.543$. So the integral is $\pi\cos i \approx 4.85$.

:::pause
This is more than $\pi$, so it is wrong. Where is the mistake?
+++
In the way back. On the line the cosine is at most $1$, but at $z = iy$ it is $\frac{e^{-y} + e^y}2$. At the top of the half circle the function has the size $\frac{e^R + e^{-R}}{2(R^2 - 1)}$, and this grows without bound. So our estimate says nothing. And the way back is indeed not free. For every $R > 1$ the round trip costs about $4.85$, and the line gives at most $\pi$. So more than $1.7$ always remains for the way back.
:::

The cosine is the sum of $\frac12e^{iz}$ and $\frac12e^{-iz}$. One of them grows above the line and the other falls. We take the one that falls. For $z = x + iy$ we have $|e^{iz}| = e^{-y}$, and this is at most $1$ above the line.

:::write cosine short | The right function
Find $\displaystyle\int_{-\infty}^\infty\frac{e^{ix}}{1 + x^2}\,dx$, and with it the integral with the cosine.
+++ hint
What is the residue of $\frac{e^{iz}}{1 + z^2}$ at $i$? And what does the half circle cost at most?
+++
On the half circle the function has at most the size $\frac1{R^2 - 1}$, so its part has at most the absolute value $\frac{\pi R}{R^2 - 1}$, which tends to $0$. The residue at $i$ is $\frac{e^{i \cdot i}}{2i} = \frac{e^{-1}}{2i}$. So the integral is $\frac\pi e \approx 1.16$. The cosine is the real part of $e^{ix}$, and the result is real, so the integral with the cosine is $\frac\pi e$, too.
:::

::live ana-complex/back

In the same way one gets $\pi e^{-t}$ for $\frac{\cos tx}{1 + x^2}$, if $t \ge 0$. The faster the wave, the smaller the integral, and it falls like an exponential function. The $1$ in the exponent $-1 \cdot t$ is the distance of the pole from the line. So the poles beside the line decide [how much of a fast wave there is in a function on the line](/read/dev.ana.transform.inversion.four-times-back).

::drills wave

## A piece of the cake

For $\int_0^\infty\frac{dx}{1 + x^3}$ the half circle does not help. We want only half of the line, and the other half has other values, even a pole at $-1$. But $z^3$ does not change if one turns $z$ by a third of a round. So go out on the line, along an arc, and [come back on the ray][^sector] with the angle $\frac{2\pi}3$.

[^sector]: ![sector]
  The way for $\frac1{1 + z^3}$. On both straight sides the function has the same values.

:::pause
Let $I$ be the integral that we want, and $\zeta = e^{2\pi i/3}$. What does the way back on the ray give? What does the round trip give? The pole inside is $a = e^{\pi i/3}$, and $a^2 = \zeta$.
+++
On the ray $z = \zeta x$, so $z^3 = x^3$ and $dz = \zeta\,dx$. The way back gives $-\zeta I$. The arc is free in the limit. The residue at $a$ is $\frac1{3a^2} = -\frac a3$, since $a^3 = -1$. So

$$(1 - a^2)I = -\frac{2\pi i}3a .$$

Divide by $a$. As $\frac1a - a = -2i\sin\frac\pi3$, we get $I = \dfrac{\pi/3}{\sin(\pi/3)} \approx 1.21$.
:::

The way back was *not* free here. It cost a known multiple of what we were looking for. That is just as good.

The same trick works even if the function comes back with another value. If one goes once round $0$, a power $z^s$ is multiplied by $e^{2\pi is}$. So one can go out on one side of the half line and come back on the other. [This way is called the keyhole.](/atom/ana.complex.eg-keyhole) One result of this kind is

:::atom ana.gamma.reflection | An integral of a power
For $0 < s < 1$

$$\int_0^\infty\frac{x^{s - 1}}{1 + x}\,dx = \frac\pi{\sin\pi s} .$$
:::

(The same number is $\Gamma(s)\Gamma(1 - s)$, with the gamma function.) In the first problem below you can find it without the keyhole.

## Sums as round trips

Poles can also be put where one wants them. The function $\pi\cot\pi z = \pi\frac{\cos\pi z}{\sin\pi z}$ has a pole at every whole number.

:::pause
What is the residue of $\pi\cot\pi z$ at the whole number $n$? What is the residue of $f(z)\pi\cot\pi z$ there, if $f$ is holomorphic near $n$?
+++
The slope of $\sin\pi z$ at $n$ is $\pi\cos\pi n$, so the residue is $\frac{\pi\cos\pi n}{\pi\cos\pi n} = 1$. With the factor $f$ it is $f(n)$.
:::

So a sum $\sum f(n)$ over all whole numbers is a sum of residues. Take [a very large circle][^circle]. Let $f$ be holomorphic on the plane except for finitely many poles, none of them at a whole number, and let the integrals of $f(z)\pi\cot\pi z$ over the circles $|z| = N + \frac12$ tend to $0$. Then the sum of the $f(n)$ from $-N$ to $N$ tends to minus the sum of the few other residues of $f(z)\pi\cot\pi z$, those at the poles of $f$. If the series converges absolutely, this is its sum.

[^circle]: ![circle]
  The poles of $\frac{\pi\cot\pi z}{1 + z^2}$: the whole numbers, and $\pm i$ (open points). The circle passes between two whole numbers.

:::write sum proof | One over $n^2 + 1$
Find $\displaystyle\sum_{n = -\infty}^\infty\frac1{n^2 + 1}$. You may use [the fact](/atom/ana.complex.eg-integer-sum) that there is a number $M$ with $|\cot\pi z| \le M$ on all circles $|z| = N + \frac12$ with a whole number $N \ge 2$.
+++ hint
First say roughly how large it is. Then find the residues of $\frac{\pi\cot\pi z}{1 + z^2}$ at $i$ and $-i$.
+++
The term for $n = 0$ is $1$, those for $n = \pm1$ are $\frac12$, those for $n = \pm2$ are $\frac15$. So the sum is more than $2.4$.

On the circle with the radius $r = N + \frac12$ the absolute value of the integral is at most $2\pi r \cdot \frac{\pi M}{r^2 - 1}$, which tends to $0$. So the sum over all $n$ plus the residues at $\pm i$ is $0$. The residue at $i$ is $\frac{\pi\cot\pi i}{2i}$, and

$$\cot\pi i = i\,\frac{e^{-\pi} + e^\pi}{e^{-\pi} - e^\pi} = -i\,\frac{e^\pi + e^{-\pi}}{e^\pi - e^{-\pi}} .$$

So it is $-\frac\pi2 \cdot \frac{e^\pi + e^{-\pi}}{e^\pi - e^{-\pi}}$. At $-i$ it is the same, because $\cot$ and $2z$ both change their sign. Hence

$$\sum_{n = -\infty}^\infty\frac1{n^2 + 1} = \pi\,\frac{e^\pi + e^{-\pi}}{e^\pi - e^{-\pi}} \approx 3.153 .$$
:::

This is almost $\pi$, which is the integral of $\frac1{1 + x^2}$. The fraction differs from $1$ by about $2e^{-2\pi}$. [Here is why sum and integral can be so close.](/read/dev.ana.transform.poisson.almost-ten)

::drills sums

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find an integral over a line, close the line. The way back must be free, or cost a known multiple of what you want.
- Choose the function so that it is small on the way back: $e^{iz}$ above the line, not $\cos z$.
- Look for a ray on which the function repeats itself.
- A sum over all whole numbers is a round trip for $\pi\cot\pi z$ times a function.
- Say first how large the result can be. A mistake on the way back then shows at once.
:::

In all this the number of times that a path goes round a point was whole. It is an integral, and nobody has rounded it. [How can an integral take only whole numbers as values?](/read/dev.ana.complex.winding.never-a-half)

## Problems

:::write wedge proof | All fractions at once
Let $m$ and $n$ be whole numbers with $0 < m < n$.

1. Show that $\displaystyle\int_0^\infty\frac{x^{m - 1}}{1 + x^n}\,dx = \frac{\pi/n}{\sin(\pi m/n)}$.
2. What happens for $m = 1$ and $n \to \infty$? Explain the limit with the graph.
3. Derive $\displaystyle\int_0^\infty\frac{x^{s - 1}}{1 + x}\,dx = \frac\pi{\sin\pi s}$ for $s = \frac mn$. Why does it hold for all $s$ with $0 < s < 1$?
+++ hint
Go back on the ray with the angle $\frac{2\pi}n$. For the third part substitute $u = x^n$. You may use that the integral depends continuously on $s$.
+++
1. Let $a = e^{\pi i/n}$, the only pole in the sector, and let $I$ be the integral. On the ray $z = a^2x$ we have $z^{m - 1}dz = a^{2m}x^{m - 1}dx$ and $z^n = x^n$. The arc has the length $\frac{2\pi R}n$, and the function has there at most the size $\frac{R^{m - 1}}{R^n - 1}$. As $m < n$, the product tends to $0$. The residue at $a$ is $\frac{a^{m - 1}}{na^{n - 1}} = \frac{a^m}{na^n} = -\frac{a^m}n$. So

   $$(1 - a^{2m})I = -\frac{2\pi i}na^m .$$

   Divide by $a^m$. As $a^{-m} - a^m = -2i\sin\frac{\pi m}n$, we get $I = \frac{\pi/n}{\sin(\pi m/n)}$.

2. As $\frac{\sin u}u \to 1$ for $u \to 0$, the limit is $1$. For large $n$ the function $\frac1{1 + x^n}$ is almost $1$ for $x < 1$ and almost $0$ for $x > 1$. The graph approaches a square with the side $1$.
3. With $u = x^n$ we have $dx = \frac1nu^{1/n - 1}du$, so $x^{m - 1}dx = \frac1nu^{m/n - 1}du$. Multiply the first result by $n$. This proves the formula for all fractions between $0$ and $1$. Both sides are continuous in $s$, and near every $s$ there are fractions.
:::

:::write reciprocity proof | Two sums that know each other
Let $h$ and $k$ be positive whole numbers without a common divisor except $1$. Let

$$\begin{aligned}A &= \frac1k\sum_{j = 1}^{k - 1}\cot\frac{\pi j}k\cot\frac{\pi hj}k,\\B &= \frac1h\sum_{j = 1}^{h - 1}\cot\frac{\pi j}h\cot\frac{\pi kj}h .\end{aligned}$$

1. Show that $A + B = -1 + \dfrac{1 + h^2 + k^2}{3hk}$.
2. Let $h = 1$. What is the sum of all $\cot^2\frac{\pi j}k$ for $j = 1, \dots, k - 1$?
+++ hint
Take $f(z) = \cot\pi z\cot\pi hz\cot\pi kz$. It has the period $1$. Go round a rectangle of width $1$ that is very high and very deep, so that the two vertical sides cancel. For $z = x + iy$ the cotangent of $\pi z$ tends to $-i$ if $y \to \infty$, and to $i$ if $y \to -\infty$. Near $0$ one has $\cot u = \frac1u - \frac u3 - \cdots$
+++
1. Let the vertical sides pass through $-\delta$ and $1 - \delta$ with $\delta > 0$ smaller than $\frac1h$ and $\frac1k$, so that no pole lies on them. They cancel. Below we go to the right, and $f$ tends to $i^3 = -i$. Above we go to the left, and $f$ tends to $(-i)^3 = i$. So for a rectangle of growing height the round trip tends to $-i - i = -2i$. As the residues inside do not change, their sum is $\frac{-2i}{2\pi i} = -\frac1\pi$.

   Inside there can be poles only at $0$, at the $\frac jk$ with $0 < j < k$ and at the $\frac jh$ with $0 < j < h$. As $h$ and $k$ have no common divisor except $1$, no two of these points are equal, and at each of them but $0$ only one of the three factors has a pole. At $\frac jk$ it is $\cot\pi kz$, with the residue $\frac1{\pi k}$, and the residue of $f$ is this number times the values of the other two factors. (If one of them is $0$, there is no pole, and the residue is $0$.) So these points contribute $\frac A\pi$ together, and the $\frac jh$ contribute $\frac B\pi$. At $0$

   $$\begin{aligned}f(z) = \frac1{\pi^3hkz^3}&\Bigl(1 - \frac{\pi^2z^2}3 - \cdots\Bigr)\\\cdot&\Bigl(1 - \frac{\pi^2h^2z^2}3 - \cdots\Bigr)\\\cdot&\Bigl(1 - \frac{\pi^2k^2z^2}3 - \cdots\Bigr) ,\end{aligned}$$

   and the coefficient of $\frac1z$ is $-\frac{1 + h^2 + k^2}{3\pi hk}$. Add up and multiply by $\pi$.

2. For $h = 1$ the sum $B$ has no terms. So the sum is $k\bigl(-1 + \frac{2 + k^2}{3k}\bigr) = \frac{(k - 1)(k - 2)}3$.

The first sum belongs to counting with remainders modulo $k$, the second to remainders modulo $h$. One would not expect them to have anything to do with each other. They meet in the poles of one function.
:::
