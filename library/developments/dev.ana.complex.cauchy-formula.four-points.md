---
id: dev.ana.complex.cauchy-formula.four-points
title: What does a circle know about its inside?
status: draft
commission: the reading "what-circle-know-about-inside" of the inquiry "holomorphic" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.cauchy-formula.four-points/checks/
mathematics: dev.ana.complex.cauchy-formula.four-points/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Take the polynomial $z^3 - 2z + 5$ and four points: $1$, $i$, $-1$, $-i$. The values there are

$$4, \qquad 5 - 3i, \qquad 6, \qquad 5 + 3i .$$

Their average is $5$. And $5$ is the value at $0$, in the middle.

Try it with another polynomial of degree $3$ or less. It works. Take one of degree $10$ and eleven points that divide the circle evenly. It works again. The points on the circle seem to know what happens in the centre.

:::write guess line
Try $z^4$ with the same four points. What goes wrong? Why does it not go wrong for $z$, $z^2$ and $z^3$?
:::

## The corners change places

Let $\Omega$ be the set of the $n$ numbers $\omega$ with $\omega^n = 1$. They are the corners of a regular polygon. One of them is $1$, and the next one, to the left, is $\zeta = e^{2\pi i/n}$. It is enough to look at powers, for a polynomial is a sum of multiples of powers.

:::pause
Multiply all corners by $\zeta$. What happens to the set $\Omega$? What does this say about the sum of all $\omega^k$?
+++
The polygon is turned by one place, so the corners change places, and the sum stays the same. But every term $\omega^k$ has been multiplied by $\zeta^k$. So the sum $s$ satisfies $s = \zeta^ks$. If $\zeta^k \ne 1$, then $s = 0$.
:::

For $0 < k < n$ we have $\zeta^k \ne 1$, so the average of $z^k$ over the corners is $0$. This is also the value of $z^k$ in the centre. For $k = 0$ the average is $1$, as it should be. So for every polynomial of degree less than $n$ the average is the value in the centre.

:::recall guess
All four points have the fourth power $1$. So the average of $z^4$ is $1$, but the value in the centre is $0$. Four points are too few to tell $z^4$ from the constant $1$.
:::

Do the corners know more than the centre? Let $p(z) = c_0 + c_1z + \cdots + c_{n - 1}z^{n - 1}$. If the average finds $c_0$, then it finds $c_k$ if we [first move it to the front][^front]: divide by $\omega^k$. On the circle dividing by $\omega$ is the same as multiplying by $\bar\omega$. So $c_k$ is the average of $p(\omega)\bar\omega^k$. Now we know all coefficients, and with them the whole polynomial.

[^front]: The other powers of $\omega$ are now $\omega^{j - k}$ with $0 < |j - k| < n$. Their averages are $0$ for the same reason.

:::atom ana.plane.roots-of-unity | $n$ corners know a polynomial
Let $p$ be a polynomial of degree less than $n$. For every complex number $z$ the value $p(z)$ is the average, over the $n$ corners $\omega$, of the products

$$p(\omega) \cdot \bigl(1 + z\bar\omega + \cdots + (z\bar\omega)^{n - 1}\bigr) .$$

If $z$ is not a corner itself, the bracket is $\dfrac{1 - z^n}{1 - z\bar\omega}$.
:::

So for a point $z$ that is not the centre, one takes a *weighted* average. In the bracket nothing is said about $p$. The same weights serve for all polynomials of degree less than $n$.

::live ana-complex/corners

::drills corners

## More and more corners

Now let $|z| < 1$, and let $n$ grow. The corners move, but at every corner the weight $\frac{1 - z^n}{1 - z\bar\omega}$ differs from $\frac1{1 - z\bar\omega}$ by at most $\frac{|z|^n}{1 - |z|}$, and this tends to $0$. So for large $n$ we may take instead, as $\bar\omega = \frac1\omega$, the weight

$$\frac1{1 - z\bar\omega} = \frac\omega{\omega - z} .$$

And an average over more and more corners [becomes an integral][^average] over the circle. If $w = e^{it}$ runs round it, one step is $dw = iw\,dt$. So

$$\begin{aligned}&\frac1{2\pi}\int_0^{2\pi}f(w)\,\frac w{w - z}\,dt\\&\qquad = \frac1{2\pi i}\int_{|w| = 1}\frac{f(w)}{w - z}\,dw .\end{aligned}$$

[^average]: Here $|w| = 1$ stands for the path that runs once round this circle, counterclockwise. What an integral along a path is: [When does a round trip cost nothing?](/read/dev.ana.complex.goursat.round-trip)

[The weights][^weights] do not depend on the degree any more. Whoever stands in the centre hears all points equally loud. Whoever stands near the border hears those nearby much louder than the others.

[^weights]: ![weights]
  The length of each stroke is the size of the weight $\frac w{w - z}$, on the left for the centre and on the right for a point near the border. (The weights are complex numbers. Here one sees only their absolute values.)

This was a way to *find* a formula. For which functions is it true?

## The function that has a hole

Let $f$ be holomorphic on an open set $U$, and let a closed disc with the centre $a$ and the radius $r$ lie in $U$. Let $z$ be a point with $|z - a| < r$. We want to compare the integral of $\frac{f(w)}{w - z}$ round the circle with $f(z)$.

The integrand is not defined at $w = z$, so round trips may cost something. But we can repair it. Take away $f(z)$ in the numerator:

$$\begin{aligned}g(w) &= \frac{f(w) - f(z)}{w - z} \quad (w \ne z),\\g(z) &= f'(z) .\end{aligned}$$

:::write formula proof | Two integrals
1. Why is the integral of $g$ round the circle $0$? What do you know about $g$ at the point $z$?
2. Calculate the integral of $\frac1{w - z}$ round the circle. For $z = a$ you know it. For the others write

$$\frac1{w - z} = \frac1{(w - a) - (z - a)}$$

and use a geometric series.
3. What follows for $\frac{f(w)}{w - z}$?
+++ hint
For a function that is continuous everywhere and has a complex derivative everywhere except at one point, the integral round every triangle is still $0$.
+++
1. $g$ is continuous, also at $z$, because the quotient tends to $f'(z)$. At all other points it has a complex derivative. The closed disc lies in a somewhat larger open disc $D$ in $U$. So [the integral of $g$ round every triangle in $D$ is $0$][^spared], one bad point does no harm. Hence $g$ has an antiderivative on $D$, and round the circle it gives $0$.
2. On the circle $|z - a| < |w - a| = r$. So $\frac1{w - z}$ is the sum of all $\frac{(z - a)^k}{(w - a)^{k + 1}}$ with $k \ge 0$. The sum converges uniformly on the circle, so [one may integrate term by term][^exchange]. The term with $k = 0$ gives $2\pi i$. For $k \ge 1$ the function $(w - a)^{-k - 1}$ has the antiderivative $-\frac1k(w - a)^{-k}$ on the plane without $a$, so it gives $0$. Together $2\pi i$.
3. $\frac{f(w)}{w - z} = g(w) + \frac{f(z)}{w - z}$. So its integral is $0 + 2\pi i\,f(z)$.
:::

[^spared]: [When does a round trip cost nothing?](/read/dev.ana.complex.goursat.round-trip) There also: on a disc in which every triangle costs nothing, a continuous function has an antiderivative.

[^exchange]: [The integral of a uniform limit is the limit of the integrals.](/atom/ana.integral.uniform-limit)

:::atom ana.complex.cauchy-formula | Cauchy's formula
Let $f$ be holomorphic on an open set that contains the closed disc with the centre $a$ and the radius $r > 0$. For every $z$ with $|z - a| < r$

$$f(z) = \frac1{2\pi i}\int_{|w - a| = r}\frac{f(w)}{w - z}\,dw .$$

In particular $f(a)$ is the average of $f(a + re^{it})$ over $0 \le t \le 2\pi$.
:::

So the polynomials were not special. If a function is holomorphic on an open set that contains a closed disc, then whoever knows it on the circle knows it everywhere inside. On the line there is nothing like it: the values of a smooth function at the two ends of an interval say nothing about the middle.

::drills formula

## Where does $z$ stand?

Look at the formula again. On the right side only the values of $f$ on the circle occur. They are continuous, and they stay the same when $z$ moves. The point $z$ stands in one place only, in $\frac1{w - z}$. And this is a harmless function of $z$. It is a geometric series.

:::pause
Put the series into the formula. What do you get? How large can the coefficients be, if $|f| \le M$ on the circle?
+++
$$\begin{aligned}f(z) &= \sum_{k \ge 0}a_k(z - a)^k,\\a_k &= \frac1{2\pi i}\int_{|w - a| = r}\frac{f(w)}{(w - a)^{k + 1}}\,dw .\end{aligned}$$

The integrand is at most $\frac M{r^{k + 1}}$ in absolute value, and the path has the length $2\pi r$. So $|a_k| \le \frac M{r^k}$.
:::

:::atom ana.complex.analytic | A holomorphic function is a power series
Let $f$ be holomorphic on an open set that contains the open disc with the centre $a$ and the radius $R$. Then there are numbers $a_0, a_1, a_2, \dots$ with

$$f(z) = \sum_{k \ge 0}a_k(z - a)^k \quad (|z - a| < R).$$

If $0 < r < R$ and $|f| \le M$ on the circle $|z - a| = r$, then $|a_k| \le \frac M{r^k}$. In particular $f$ has complex derivatives of all orders.
:::

Why is it one series for the whole disc, although each $r$ gives its own formula for the coefficients? Because [a power series knows its coefficients][^series]: $a_k$ is the $k$-th derivative at $a$, divided by $k!$. This does not depend on $r$.

[^series]: One may differentiate it term by term, inside its disc. [What does complex differentiability say about directions?](/read/dev.ana.complex.cauchy-riemann.square-every-point)

We asked for *one* derivative, at each point. We did not even ask that it be continuous. And we have been given all of them, and a series besides.

::proofs series

The theorem also says *where* the series converges: at least in the largest open disc around $a$ in which $f$ is holomorphic. One need not look at a single coefficient. This solves an old riddle. The function $\frac1{1 + x^2}$ is as smooth as can be on the whole line. Why does its series $1 - x^2 + x^4 - \cdots$ break down at $x = 1$?

:::pause
Find the reason in the plane. And how far does the series of the same function around the point $1$ converge?
+++
In the plane the function is $\frac1{1 + z^2}$, and [it has no value at $i$ and at $-i$][^holes]. These points have the distance $1$ from $0$. So the series around $0$ converges for $|z| < 1$. It cannot converge in a larger disc. For its sum would be bounded near $i$, while $\frac1{1 + z^2}$ grows there without bound. From $1$ to $i$ the distance is $\sqrt2$. So around $1$ the radius is $\sqrt2$.
:::

[^holes]: ![holes]
  The two holes stop the series, on the line one does not see them. Around $0$ the radius is $1$, and around $1$ it is $\sqrt2$.

:::note
*On the line it is otherwise.* There a function may have [all derivatives at every point](/read/dev.ana.deriv.taylor.wandering-centre) and still not be the sum of its series. The standard example is $e^{-1/x^2}$ with the value $0$ at $0$: all its derivatives at $0$ are $0$.
:::

## May the circle say anything it likes?

Turn the question round. Somebody writes any continuous values on the circle $|w| = 1$. Is there a holomorphic function inside that fits?

:::atom ana.plane.false-boundary | Any values on the border?
For every continuous function $g$ on the circle $|w| = 1$ there is a continuous function $F$ on the closed disc $|z| \le 1$ that is holomorphic for $|z| < 1$ and has the values of $g$ on the circle.
:::

:::pause no
Try $g(w) = \bar w$. What would the integral of $F$ round the circles $|w| = r$ with $r < 1$ be? And for $r \to 1$?
+++
For $r < 1$ it is $0$, for $F$ is holomorphic in the disc. As $F$ is continuous up to the border, the integral depends continuously on $r$. So for $r = 1$ it is $0$, too. But the integral of $\bar w$ round the circle is $2\pi i$. So there is no such $F$.
:::

One may put $\bar w$ into Cauchy's formula all the same. The result is a holomorphic function, but it is $0$ for all $z$ in the disc. It has forgotten the values that it came from. A circle on which $f$ is known does know everything about the inside. But the values on it are not free. Each must fit to all others.

## Limits

One more gift. A uniform limit of holomorphic functions is holomorphic. Why? Derivatives do not go well with limits, but integrals do. So let us describe a holomorphic function by integrals.

:::write limit proof | Without a word about derivatives
1. Let $f$ be continuous on an open set $U$, with the integral $0$ round every triangle that lies in $U$ with its inside. Show that $f$ is holomorphic.
2. Let $f_1, f_2, \dots$ be holomorphic on $U$ and converge to $f$, uniformly on every closed disc in $U$. Show that $f$ is holomorphic.
+++ hint
On a disc $f$ is a derivative. Of what kind of function?
+++
1. Take any open disc in $U$. On it there is a holomorphic $F$ with $F' = f$. But $F$ has complex derivatives of all orders. So $f = F'$ has a complex derivative at each point of the disc.
2. Each point of $U$ lies in an open disc $D$ whose closed disc lies in $U$. There $f$ is continuous, as a uniform limit of continuous functions. The integral of $f$ round a triangle in $D$ is the limit of the integrals of the $f_n$, and these are $0$. By the first part $f$ is holomorphic on $D$.
:::

:::atom ana.complex.morera | Morera's theorem, and limits
Let $U$ be an open part of $\mathbb C$.

- If $f$ is continuous on $U$, and its integral is $0$ round every triangle that lies in $U$ with its inside, then $f$ is holomorphic.
- If holomorphic functions $f_n$ converge to $f$ uniformly on every closed disc in $U$, then $f$ is holomorphic, and the derivatives $f_n'$ converge to $f'$ in the same way.
:::

:::note
*Why do the derivatives follow?* The bound $|a_1| \le \frac M\delta$ on a circle of radius $\delta$ around $z$, used for $f_n - f$, says: if $f_n - f$ is small on a slightly larger disc, then $f_n' - f'$ is small.
:::

On the line this is false, and the simplest example is a corner. [The functions $\sqrt{x^2 + \frac1{n^2}}$](/atom/ana.complex.false-real-limit) have derivatives of all orders, and they converge uniformly to $|x|$.

::drills series

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The value in the centre is the average over the circle. For another point $z$ inside it is a weighted average. On the circle around $a$ the weight is $\frac{w - a}{w - z}$, and it does not depend on the function.
- The point $z$ stands only in the weight. So whatever $\frac1{w - z}$ can do, $f$ can do: it is a power series.
- One complex derivative at every point of an open set gives all derivatives.
- A series around $a$ converges as far as the disc around $a$ in which the function is holomorphic.
- Not all values on a circle belong to a holomorphic function inside.
- If you want to pass to a limit, describe the thing by integrals.
:::

## Problems

:::write rabbits proof | How fast do the rabbits grow?
Let $F_0 = F_1 = 1$ and $F_{k + 2} = F_{k + 1} + F_k$, so $1, 1, 2, 3, 5, 8, \dots$

1. Let $f(z) = F_0 + F_1z + F_2z^2 + \cdots$, for small $|z|$. Show that $f(z) = \dfrac1{1 - z - z^2}$.
2. At which points does this function break down? What does this say about the numbers $F_k$, without a formula for them?
3. Show that no smaller growth is possible.
+++ hint
$F_k \le 2^k$ is enough to begin with. Which root of $1 - z - z^2$ is nearest to $0$?
+++
1. By $F_k \le 2^k$ the series converges for $|z| < \frac12$. Multiply it by $1 - z - z^2$. The coefficient of $z^{k + 2}$ is $F_{k + 2} - F_{k + 1} - F_k = 0$, that of $z$ is $F_1 - F_0 = 0$, and that of $1$ is $1$.
2. The roots of $1 - z - z^2$ are $\frac{-1 \pm \sqrt5}2$. The one nearest to $0$ is $\rho = \frac{\sqrt5 - 1}2 = 0.618\dots$ For $|z| < \rho$ the function is holomorphic, so its series converges there. For every $r$ with $0 < r < \rho$ there is an $M$ with $F_k \le \frac M{r^k}$. Here $\frac1\rho = 1.618\dots$ So for each $q > 1.618\dots$ the numbers $F_k$ are at most a multiple of $q^k$.
3. Suppose that $F_k \le Cq^k$ for all $k$, with a $q < \frac1\rho$. For $k = 0$ and $k = 1$ this says $C \ge 1$ and $Cq \ge 1$, so $q > 0$. Then the series would converge for $|z| < \frac1q$, and its sum would be continuous there. But $\frac1q > \rho$, and near $\rho$ the function $\frac1{1 - z - z^2}$ is not bounded.
:::

:::write few-points proof | Why so few points are enough
On a computer one often finds an average over a circle by taking $n$ points that divide it evenly. Let $f$ be holomorphic for $|z| < R$ with $R > 1$, and let $A_n$ be the average of its values at the $n$ points with $z^n = 1$.

1. Write $f(z) = \sum a_kz^k$. Show that $A_n - f(0) = a_n + a_{2n} + a_{3n} + \cdots$
2. Let $1 < r < R$ and $|f| \le M$ on the circle $|z| = r$. Show that $|A_n - f(0)| \le \dfrac M{r^n - 1}$.
3. How many points are enough for an error below one part in a million, if $r = 2$ and $M = 1$?
+++ hint
What is the average of $z^k$ over the $n$ points, if $k$ is a multiple of $n$? And if it is not?
+++
1. At the $n$ points the series converges, so we may average term by term. The average of $z^k$ is $1$ if $k$ is a multiple of $n$, for then every term is $1$. Otherwise it is $0$, because $\zeta^k \ne 1$. The multiple $0$ gives $a_0 = f(0)$.
2. $|a_{jn}| \le M r^{-jn}$. The sum of the geometric series $\frac M{r^n} + \frac M{r^{2n}} + \cdots$ is $\frac M{r^n - 1}$.
3. $2^n - 1 > 10^6$ holds from $n = 20$ on. So twenty points are enough. Each further point makes the bound for the error less than half as large.
:::
