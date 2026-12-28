---
id: dev.ana.complex.removable.mended-by-a-square
title: What happens near a hole?
status: draft
commission: the reading "what-happens-near-hole" of the inquiry "residues" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.removable.mended-by-a-square/checks/
mathematics: dev.ana.complex.removable.mended-by-a-square/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

The function $\sin\frac1x$ lives on the line without $0$. It stays between $-1$ and $1$, and near $0$ it swings to and fro, faster and faster. You may give it any value at $0$ that you like. It will not become continuous. There is a hole in it, and the hole cannot be mended.

Now a hole in the plane. Let $f$ be holomorphic for $0 < |z| < 1$, and let $|f| \le 1000$ there. Nothing is said about $0$.

:::write guess line
Can $f$ be as bad near $0$ as $\sin\frac1x$ on the line? Say what you expect. What does the function $\sin\frac1z$ do, for complex $z$?
:::

## Two factors too many

We know one strong fact: a function with a complex derivative at *every* point of a disc [is a power series there][^series]. Our $f$ has no derivative at $0$, for it has no value there.

[^series]: One complex derivative at each point is enough, nothing has to be known about how the derivative varies. [What does a circle know about its inside?](/read/dev.ana.complex.cauchy-formula.four-points)

So make a new function that has one. Multiply by $z$, and give the product the value $0$ at $0$. As $f$ is bounded, $zf(z)$ is continuous at $0$. Is there a derivative? The quotient is $\frac{zf(z) - 0}z = f(z)$, and we do not know if it has a limit.

:::pause
One factor was not enough. Try two. Let $h(z) = z^2f(z)$ for $z \ne 0$ and $h(0) = 0$. What is $h'(0)$? What does the power series of $h$ look like? And what does it say about $f$?
+++
$\frac{h(z) - h(0)}z = zf(z)$, and this tends to $0$, for $|zf(z)| \le 1000|z|$. So $h'(0) = 0$. At the other points $h$ is a product of holomorphic functions. So $h$ is holomorphic on the whole disc, and it is a power series. As $h(0) = h'(0) = 0$, the first two terms are missing:

$$h(z) = a_2z^2 + a_3z^3 + a_4z^4 + \cdots$$

Divide by $z^2$. For $z \ne 0$ we get $f(z) = a_2 + a_3z + a_4z^2 + \cdots$ So $f$ was a power series all the time, and only its value $a_2$ at $0$ was missing.
:::

We multiplied by something that is very small near the hole, applied a theorem, and divided it out again. The hole is gone.

:::atom ana.complex.removable | A bounded hole is no hole
Let $U$ be an open set in the plane and $a$ a point of $U$. Let $f$ be holomorphic on $U$ without the point $a$, and bounded near $a$. Then $f$ has a limit at $a$, and with this value at $a$ it is holomorphic on $U$.
:::

This proof seems to be too short. So try it where the conclusion is false.

:::pause
Take $f(x) = \sin\frac1x$ on the line, and $h(x) = x^2\sin\frac1x$ with $h(0) = 0$. How far does the proof go?
+++
As before $h'(0) = 0$, and $h$ has a derivative at every other point, too. So $h$ has a slope at every point of the line. But on the line this is not enough for a power series. If $h$ were one near $0$, one could divide by $x^2$, and $\sin\frac1x$ would have a limit. So the only step that fails is the one from *a derivative at each point* to *a power series*. This is where the plane is needed.
:::

:::recall guess
No: a bounded holomorphic function has a limit at the hole. And $\sin\frac1z$ is not bounded. On the line it stays bounded, but at $z = iy$ with a small $y > 0$ its absolute value is $\frac{e^{1/y} - e^{-1/y}}2$, which is huge.
:::

So if you walk along the line to $0$, the function $\sin\frac1z$ looks tame. But on every other straight way into $0$ its absolute value tends to infinity: the imaginary part $b$ of $\frac1z$ tends to $\infty$ or to $-\infty$, and $|\sin(a + ib)| \ge \frac{e^{|b|} - e^{-|b|}}2$ for all real $a$ and $b$. Whether a hole is harmless depends on *all* the ways in.

::drills mend

## Large, but in order

What if $f$ is not bounded? Take $\frac{\cos z}{z^3}$. It becomes infinite at $0$, but it does so in an orderly way. If one multiplies by $z^3$, all is well.

Suppose that this is so in general: for some whole number $k \ge 1$ the function $(z - a)^kf(z)$ is bounded near $a$. Then it can be mended, and it is a power series. Divide by $(z - a)^k$. The first $k$ terms become negative powers:

$$\begin{aligned}f(z) = {}&\frac{c_k}{(z - a)^k} + \cdots + \frac{c_1}{z - a}\\&+ h(z) ,\end{aligned}$$

where $h$ is holomorphic near $a$, also at $a$. If $k$ is the smallest number that is enough, then $f$ has a *pole* of order $k$ at $a$.

:::pause
Let $k \ge 1$ be the smallest number that is enough. Why is $c_k \ne 0$? What does $|f(z)|$ do for $z \to a$?
+++
The mended function $g(z) = (z - a)^kf(z)$ has the value $c_k$ at $a$. If this were $0$, one could take out one factor $z - a$ from its power series, and $(z - a)^{k - 1}f(z)$ would be bounded, too. So $c_k \ne 0$. Then $|g(z)|$ is at least $\frac12|c_k|$ near $a$, and $|f(z)| \ge \frac{|c_k|}{2|z - a|^k}$. This tends to infinity, from every side.
:::

## Everywhere at once

There remain the holes that no power of $z - a$ can calm. An example is $e^{1/z}$ at $0$. For small positive $z$ it is huge. For small negative $z$ it is nearly $0$. And [on the way round][^circles] from one to the other?

[^circles]: ![circles]
  The curves on which $|e^{1/z}|$ is constant, for the values $e^{\pm1}$, $e^{\pm2}$, $e^{\pm4}$. They are circles without the point $0$, and with it each of them would touch the vertical line there. To the right (dark) the function is large, to the left (red) it is small. Every disc around $0$, however small, meets all of them.

:::pause
Let $c \ne 0$. Find points $z$ close to $0$ with $e^{1/z} = c$. How many are there with $|z| < \frac1{1000}$?
+++
Let $w$ be one number with $e^w = c$. Then $e^{1/z} = c$ if $\frac1z = w + 2\pi ik$ with a whole number $k$. So $z = \frac1{w + 2\pi ik}$, wherever the denominator is not $0$. For large $|k|$ this is as small as we like. So there are infinitely many in every disc around $0$.
:::

This function takes every value but $0$, and near $0$ it does so again and again. For all other holes of this kind something weaker is easy to show: the function comes as near as one likes to every number.

:::atom ana.complex.removable | Casorati and Weierstrass
Let $U$ be an open set in the plane and $a$ a point of $U$. Let $f$ be holomorphic on $U$ without the point $a$, and let there be no whole number $k \ge 0$ for which $(z - a)^kf(z)$ is bounded near $a$. Then for every complex number $c$, on every disc around $a$, however small, there are points $z \ne a$ where $f(z)$ is as near to $c$ as one likes.
:::

:::write weierstrass proof | Nobody can keep away
Suppose that $f$ keeps away from some number $c$: there is an $\varepsilon > 0$ with $|f(z) - c| \ge \varepsilon$ for all $z \ne a$ near $a$. Show that $(z - a)^kf(z)$ is bounded near $a$ for some whole number $k \ge 0$.
+++ hint
Which function is bounded now? [What does a holomorphic function look like near a zero?](/read/dev.ana.complex.identity.halving-each-time)
+++
The function $h = \frac1{f - c}$ is holomorphic near $a$, but for the point $a$, and $|h| \le \frac1\varepsilon$. So it can be mended. The mended $h$ is not $0$ at the points $z \ne a$. So near $a$ we have $h(z) = (z - a)^kg(z)$ with a whole number $k \ge 0$ and a holomorphic $g$ with $g(a) \ne 0$. For $z \ne a$

$$f(z) = c + \frac1{h(z)} = c + \frac1{(z - a)^kg(z)} .$$

So $(z - a)^kf(z) = c(z - a)^k + \frac1{g(z)}$, and this is bounded near $a$.
:::

So there are three kinds of holes, and nothing in between:

- $f$ is bounded near $a$. Then there is no hole.
- $f$ has a pole. Then $|f|$ tends to infinity from every side, like a power of $\frac1{|z - a|}$.
- $f$ comes near every number, however close to $a$ one looks. One calls this an *essential* singularity.

On the line there is no such list. The function $\sin\frac1x$ is bounded, and its hole is a real one.

::live ana-complex/way-in

::drills kinds

## What a round trip costs

Go once round a pole, counterclockwise, on a small circle. What does the integral of $f$ give?

Look at the formula for $f$ near $a$. It has only finitely many negative powers, and we can go through them one by one.

:::pause
Which of the terms $\frac{c_k}{(z - a)^k}, \dots, \frac{c_2}{(z - a)^2}, \frac{c_1}{z - a}$ and $h(z)$ [cost nothing][^free]? What does the rest cost?
+++
For $m \ge 2$ the function $\frac1{(z - a)^m}$ has the antiderivative $-\frac1{(m - 1)(z - a)^{m - 1}}$ on the plane without $a$. So it costs nothing. The function $h$ is holomorphic on the whole small disc, so it costs nothing either. And $\frac1{z - a}$ costs $2\pi i$. The result is $2\pi i\,c_1$.
:::

[^free]: If a continuous function has an antiderivative along the way, only the two ends count. And on a disc every holomorphic function has one. [When does a round trip cost nothing?](/read/dev.ana.complex.goursat.round-trip)

Of the whole function only *one number* is left. It is called the *residue* of $f$ at $a$, that which remains, and one writes $\operatorname{Res}_af = c_1$. The pole may be as strong as it likes. If $c_1 = 0$, the round trip is free. At a hole that can be mended the residue is $0$.

:::aloud
$\operatorname{Res}_af$ | the residue of f at a
:::

And if [several poles][^disc] lie inside the circle?

[^disc]: ![disc]
  A large circle with three poles inside. It costs as much as the three small circles together.

:::atom ana.complex.residue | The residue theorem for a disc
Let $f$ be holomorphic on an open set that contains a closed disc, but for finitely many different points $a_1, \dots, a_n$ inside the disc, none of them on its edge, and let $f$ have at most a pole at each of them. Then the integral over the edge of the disc, once round counterclockwise, is

$$\int f(z)\,dz = 2\pi i\sum_{j = 1}^n\operatorname{Res}_{a_j}f .$$
:::

:::write several proof | Take the poles away
Prove it. Let $s_j(z)$ be the sum of the negative powers of $z - a_j$ in the formula for $f$ near $a_j$. Look at $f - s_1 - \dots - s_n$.
+++ hint
What does this function do near $a_1$? Do $s_2, \dots, s_n$ disturb it there?
+++
Near $a_1$ the function $f - s_1$ is bounded, and $s_2, \dots, s_n$ are bounded there, since their poles are elsewhere. So $f - s_1 - \dots - s_n$ is bounded near $a_1$, and in the same way near every $a_j$. All its holes can be mended. It becomes a holomorphic function on the open set, and its integral over the edge of the disc is $0$. So $f$ costs as much as the sum of the $s_j$. In $s_j$ the powers with exponents $-2, -3, \dots$ cost nothing, and $\frac{c}{z - a_j}$ costs $2\pi i\,c$, for $a_j$ lies inside. Here $c$ is the residue at $a_j$.
:::

The formula of Cauchy is a special case. The function $\frac{f(w)}{w - z}$ has its only hole at $z$. If $f(z) \ne 0$, this is a pole of order $1$ with the residue $f(z)$. If $f(z) = 0$, it can be mended, and the residue is $0$, so again $f(z)$.

How does one find a residue? One looks for the coefficient of $\frac1{z - a}$, by any means.

- At a pole of order $1$ it is the limit of $(z - a)f(z)$.
- If $f = \frac pq$ with $p$ and $q$ holomorphic near $a$, where $q$ has a zero of order $1$ at $a$, it is [$\frac{p(a)}{q'(a)}$][^quotient].
- Else write down the beginning of the power series and read. For $\frac{e^z}{z^3} = \frac1{z^3} + \frac1{z^2} + \frac1{2z} + \cdots$ the residue at $0$ is $\frac12$.

[^quotient]: Because $(z - a)\frac{p(z)}{q(z)} = p(z) : \frac{q(z) - q(a)}{z - a}$, and the second factor tends to $q'(a)$, which is not $0$.

::drills residue

## An integral without integrating

What is the area under $\frac1{2 + \cos t}$ over one round, for $0 \le t \le 2\pi$? The function lies between $\frac13$ and $1$, so the area is between $\frac{2\pi}3 \approx 2.09$ and $2\pi \approx 6.28$. [An antiderivative is not easy to guess.][^cosine]

[^cosine]: ![cosine]
  The function $\frac1{2 + \cos t}$ for $0 \le t \le 2\pi$, and its average $\frac1{\sqrt3} \approx 0.58$ (dashed), which we are about to find.

But the interval is a round trip. Put $z = e^{it}$.

:::write cosine proof | Once round the circle
Write the integral as an integral over the circle $|z| = 1$, and find its value.
+++ hint
$\cos t = \frac12\bigl(z + \frac1z\bigr)$, and $dz = iz\,dt$. Which poles lie inside the circle?
+++
We get

$$\begin{aligned}\int_0^{2\pi}\frac{dt}{2 + \cos t} &= \int\frac1{2 + \frac12(z + \frac1z)}\cdot\frac{dz}{iz}\\&= \frac2i\int\frac{dz}{z^2 + 4z + 1} .\end{aligned}$$

The denominator is $0$ at $-2 + \sqrt3 \approx -0.27$ and at $-2 - \sqrt3 \approx -3.73$. Only the first lies inside. There the derivative $2z + 4$ of the denominator is $2\sqrt3$. So the residue is $\frac1{2\sqrt3}$, and the integral is

$$\frac2i \cdot 2\pi i \cdot \frac1{2\sqrt3} = \frac{2\pi}{\sqrt3} \approx 3.63 .$$
:::

The result lies between the two rough bounds, as it must. It is good to have such bounds before one begins. A lost factor or a forgotten pole often shows at once.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a function is bad at a point, multiply it by something small, use what you know, and divide again.
- A holomorphic function that is bounded near a hole has no hole there.
- There are three kinds of holes: harmless, pole, and near every number.
- A small circle about a pole $a$, run through once counterclockwise and with no other pole inside or on it, costs $2\pi i$ times the coefficient of $\frac1{z - a}$, and nothing else.
- Before computing an integral, say roughly how large it is.
:::

If $f$ has a zero of order $m \ge 1$ at $a$, then $\frac{f'}f$ has a pole there, and the residue is $m$, a whole number. So integrals can count: [How does an integral count zeros?](/read/dev.ana.complex.argument.dog-on-a-leash)

## Problems

:::write polygon proof | Why few points are enough
Find the average of $\frac1{2 + \cos t}$ over one round as a beginner would: take the values at the $n$ points $t = \frac{2\pi j}n$, and take their average $A_n$. It should be near the true average $\frac1{\sqrt3}$.

1. Let $q = -2 + \sqrt3$. Show that

$$\frac1{2 + \cos t} = \frac1{\sqrt3}\sum_{k = -\infty}^\infty q^{|k|}e^{ikt} .$$

2. Find $A_n$ exactly.
3. How many points are enough for $\bigl|A_n - \frac1{\sqrt3}\bigr| < 10^{-6}$?
+++ hint
The two halves of the sum are geometric series. Note that $q^2 + 4q + 1 = 0$. For the second part: what is the average of $e^{ikt}$ over the $n$ points?
+++
1. We have $|q| < 1$. Let $z = e^{it}$. The sum over $k \ge 0$ is $\frac1{1 - qz}$, and the one over $k < 0$ is $\frac{q\bar z}{1 - q\bar z}$. Together they are

   $$\frac{1 - q^2}{(1 - qz)(1 - q\bar z)} = \frac{1 - q^2}{1 + q^2 - 2q\cos t} .$$

   As $1 + q^2 = -4q$, this is $\frac{1 - q^2}{-2q(2 + \cos t)}$. And $q^2 = 7 - 4\sqrt3$, so $1 - q^2 = 4\sqrt3 - 6 = -2q\sqrt3$. So the sum is $\frac{\sqrt3}{2 + \cos t}$.

2. The average of $e^{ikt}$ over the points is $1$ if $n$ divides $k$, and $0$ otherwise. So

   $$\begin{aligned}A_n &= \frac1{\sqrt3}\bigl(1 + 2q^n + 2q^{2n} + \cdots\bigr)\\&= \frac1{\sqrt3} \cdot \frac{1 + q^n}{1 - q^n} .\end{aligned}$$

3. We have $A_n - \frac1{\sqrt3} = \frac{2q^n}{\sqrt3(1 - q^n)}$. For $n = 10$ the absolute value is about $2.2$ millionths, and for $n = 11$ about $0.6$ millionths. So $11$ points are enough. The pole at $q$ is what decides: the farther it is from the circle, the fewer points one needs.
:::

:::write coins proof | Coins of value one, two and three
Let $a_n$ be the number of ways to pay the amount $n$ with coins of the values $1$, $2$ and $3$. The order does not matter, so $a_3 = 3$. As one sees by multiplying out three geometric series,

$$\sum_{n \ge 0}a_nz^n = \frac1{(1 - z)(1 - z^2)(1 - z^3)}$$

for $|z| < 1$. Call the right side $F(z)$.

1. Show that $a_n$ is the residue of $\frac{F(z)}{z^{n + 1}}$ at $0$, and also minus the sum of its residues at the other poles.
2. The other poles are $1$, $-1$, and the two numbers $\omega \ne 1$ with $\omega^3 = 1$. Show that the residue at $1$ is minus a polynomial in $n$ of degree $2$. Find the residues at the other three.
3. Conclude that $a_n$ is the whole number nearest to $\frac{(n + 3)^2}{12}$.
+++ hint
For the first part take the integral over a very large circle. For the third part find the polynomial from $a_0$, $a_1$ and $a_2$.
+++
1. Near $0$ the function is $\frac{a_0}{z^{n + 1}} + \cdots + \frac{a_n}z + \cdots$. On the circle $|z| = R$ with a large $R$ its size is at most $\frac{2}{R^{n + 7}}$, and the length is $2\pi R$. So the integral tends to $0$ for $R \to \infty$. But for all $R > 1$ it is the same number, $2\pi i$ times the sum of all residues. So this sum is $0$.
2. Near $1$ we have $F(z) = \frac{g(z)}{(z - 1)^3}$ with a holomorphic $g$ with $g(1) = -\frac16$. The residue of $\frac{F(z)}{z^{n + 1}}$ is the coefficient of $(z - 1)^2$ in $g(z)z^{-n - 1}$. The first three coefficients of $z^{-n - 1}$ are $1$, $-(n + 1)$ and $\frac{(n + 1)(n + 2)}2$. So we get a polynomial in $n$, whose term of degree $2$ is $-\frac{n^2}{12}$.

   At $-1$ the factor $1 - z^2$ has the slope $2$, and the others are $2$ and $2$. So the residue is $\frac1{8(-1)^{n + 1}} = -\frac{(-1)^n}8$. At $\omega$ the factor $1 - z^3$ has the slope $-3\omega^2$, and $(1 - \omega)(1 - \omega^2) = 3$. So the residue is $-\frac1{9\omega^{n + 3}} = -\frac{\omega^{-n}}9$. The two together give $-\frac29\cos\frac{2\pi n}3$.

3. So $a_n = p(n) + \frac{(-1)^n}8 + \frac29\cos\frac{2\pi n}3$ with $p(n) = \frac{n^2}{12} + bn + c$. From $a_0 = a_1 = 1$ we get $c = \frac{47}{72}$ and $b = \frac12$. (And $a_2 = 2$ agrees.) So $p(n) = \frac{(n + 3)^2}{12} - \frac7{72}$. The distance of $a_n$ from $\frac{(n + 3)^2}{12}$ is at most $\frac7{72} + \frac18 + \frac29 = \frac49$. This is less than $\frac12$, and $a_n$ is a whole number.
:::
