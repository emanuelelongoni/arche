---
id: dev.ana.complex-dynamics.koenigs.where-is-the-circle
title: Can new coordinates turn a map exactly into multiplication by one number?
status: draft
commission: the reading "perfect-coordinates" of the inquiry "fixed" in docs/proposals/levels
checks: dev.ana.complex-dynamics.koenigs.where-is-the-circle/checks/
mathematics: dev.ana.complex-dynamics.koenigs.where-is-the-circle/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Begin with $t = 0$ and repeat
$$t \mapsto \sqrt{\frac{1 + t}2} .$$
The numbers $0,\ 0.7071,\ 0.9239,\ 0.9808,\ 0.9952,\ \dots$ tend to $1$. Multiply their distances from $1$ by $2$, $8$, $32$, $128$, $512$ in turn, each factor four times the one before. With all decimals kept until the end, and the products rounded to three places, you get
$$2,\quad 2.343,\quad 2.436,\quad 2.459,\quad 2.465,\quad \dots$$
The products settle near $2.4674$. This number is $\frac{\pi^2}4$.

:::write guess line
Why does the factor four fit so well? And where does a circle come from in this calculation?
:::

## What the square root hides

The square root is a formula that you know, in disguise. Put $t = \cos\theta$ with an angle $\theta$ from $0$ to $\pi$.

:::pause half
What is $\sqrt{\frac{1 + \cos\theta}2}$?
+++
It is $\cos\frac\theta2$, because $\cos\theta = 2\cos^2\frac\theta2 - 1$, and the cosine of $\frac\theta2$ is not negative here.
:::

So with the angle in place of $t$ the step only *halves*. The start $t = 0$ is the angle $\frac\pi2$. After $n$ steps the angle is $\frac\pi{2^{n+1}}$. And $1 - \cos\theta$ is nearly $\frac{\theta^2}2$ for small angles. So $2 \cdot 4^n$ times the distance from $1$ is nearly $4^n\bigl(\frac\pi{2^{n+1}}\bigr)^2 = \frac{\pi^2}4$.

:::recall guess
This was your guess about the factor and the circle. Compare:
:::

The slope of the step at $1$ is $\frac14$, so [each step divides a small distance by nearly four](/read/dev.top.fixed.multiplier.cosine-key). The circle comes in because the step halves an angle. In the coordinate $\theta^2$ the step divides by four *exactly*, not only nearly, and not only near $1$.

This was luck. We happened to know a formula from trigonometry. But the calculation above did not use it! We only multiplied by $2 \cdot 4^n$ and waited. From any start $\cos\theta$ the products $2 \cdot 4^n(1 - t_n)$ tend to $\theta^2$ by the same reckoning, so this coordinate appears by itself. (Without the factor $2$ one gets $\frac{\theta^2}2$. This is nearly $1 - t$ for $t$ near $1$.) Does this always work?

::live top-fixed/stretch

## Multiply and wait

Let $f$ have the fixed point $0$ and there the slope $\lambda$ with $0 < |\lambda| < 1$. We look for a coordinate $\varphi$, a function near $0$, in which $f$ is a multiplication:
$$\varphi(f(z)) = \lambda\,\varphi(z) .$$

:::pause what-limit
Suppose that there is such a $\varphi$, with $\varphi(0) = 0$ and $\varphi'(0) = 1$. Express $\varphi(z)$ by $\varphi(f^n(z))$. What happens for large $n$?
+++
$\varphi(z) = \lambda^{-n}\varphi(f^n(z))$. For large $n$ the point $f^n(z)$ is very near $0$, and there $\varphi(w)$ is nearly $w$, because the slope is $1$. So $\varphi(z)$ should be the limit of $\lambda^{-n}f^n(z)$.
:::

*There is nothing to guess.* If a coordinate exists, it is this limit. But does the limit exist? The relative error of $\varphi(w) \approx w$ becomes small. The factor $\lambda^{-n}$ becomes enormous.

Here it matters how smooth $f$ is. We take a function with a complex derivative, a [holomorphic](/read/dev.ana.complex.cauchy-riemann.square-every-point) function. It is [a power series near $0$](/read/dev.ana.complex.cauchy-formula.four-points), so the error of the linear part is quadratic: $|f(z) - \lambda z| \le C|z|^2$.

:::write converge proof | The limit exists
Choose $s$ with $|\lambda| < s < 1$ and $s^2 < |\lambda|$. Let $r > 0$ be so small that $|f(z)| \le s|z|$ and $|f(z) - \lambda z| \le C|z|^2$ for $|z| \le r$. Show that $\varphi_n(z) = \lambda^{-n}f^n(z)$ converges uniformly for $|z| \le r$, and that the limit satisfies $\varphi(f(z)) = \lambda\varphi(z)$.
+++ hint
Estimate $\varphi_{n+1}(z) - \varphi_n(z)$. How large is $f^n(z)$ at most?
+++
We have $|f^n(z)| \le s^nr$. So
$$\begin{aligned} |\varphi_{n+1}(z) - \varphi_n(z)| &= \frac{|f(f^n(z)) - \lambda f^n(z)|}{|\lambda|^{n+1}} \\ &\le \frac{C\,s^{2n}r^2}{|\lambda|^{n+1}} = \frac{Cr^2}{|\lambda|}\Bigl(\frac{s^2}{|\lambda|}\Bigr)^n . \end{aligned}$$
As $s^2 < |\lambda|$, these bounds have a finite sum. So the $\varphi_n$ converge uniformly. From $\varphi_n(f(z)) = \lambda^{-n}f^{n+1}(z) = \lambda\,\varphi_{n+1}(z)$ we get the equation in the limit.
:::

*The error of a step is at most of the size of the square $|f^n(z)|^2$. The squares fall faster than the magnifying glass $|\lambda|^{-n}$ grows.* This is the reason why it works.

A uniform limit of holomorphic functions [is holomorphic again](/atom/ana.complex.morera), and the derivatives at $0$ converge too. As each $\varphi_n$ has the slope $1$ at $0$, so has $\varphi$.

If $|\lambda| > 1$, every point near $0$ other than $0$ itself leaves a small disc after some steps. But then $f$ has [a holomorphic inverse $g$ near $0$][^inverse], with the slope $\frac1\lambda$. It has a coordinate with $\varphi(g(w)) = \frac1\lambda\varphi(w)$, and with $w = f(z)$ this is $\varphi(f(z)) = \lambda\varphi(z)$. The opening shows such a pair: near $t = 1$ the square root step, with the slope $\frac14$, is the inverse of $t \mapsto 2t^2 - 1$, with the slope $4$.

[^inverse]: Let $h$ be holomorphic near $0$ with $h(0) = 0$ and $h'(0) \ne 0$. As a map of the plane it has the derivative "multiply by $h'(0)$" there, which is invertible. So by [the inverse function theorem](/atom/ana.contract.inverse-function) it has an inverse near $0$, whose derivative at $h(z)$ is "multiply by $\frac1{h'(z)}$". So the inverse is holomorphic too.

:::atom ana.complex-dynamics.koenigs | Koenigs' coordinate
Let $f$ be holomorphic near $0$ with $f(0) = 0$ and $f'(0) = \lambda$, where $\lambda \ne 0$ and $|\lambda| \ne 1$. There is a holomorphic function $\varphi$ near $0$ with $\varphi(0) = 0$, $\varphi'(0) = 1$ and
$$\varphi(f(z)) = \lambda\,\varphi(z)$$
for all $z$ in a disc around $0$. Any two such functions agree near $0$.
:::

::drills coordinate

## Why there is only one

[With merely continuous names](/read/dev.top.fixed.one-step-decides.half-and-sine) there were infinitely many dictionaries. Now there is one, if one asks for the slope $1$ at $0$. Let $\varphi$ and $\psi$ be two coordinates. As $\varphi'(0) = 1$, there is a holomorphic inverse $\varphi^{-1}$ near $0$, by the same note as above. So $k = \psi \circ \varphi^{-1}$ is holomorphic, with $k(0) = 0$ and $k'(0) = 1$. It translates one into the other, $\psi = k \circ \varphi$, and $k(\lambda w) = \lambda\,k(w)$ near $0$.

:::write unique proof | Compare the coefficients
Let $k(w) = w + k_2w^2 + k_3w^3 + \cdots$ near $0$ with $k(\lambda w) = \lambda\,k(w)$, where $\lambda \ne 0$ and $|\lambda| \ne 1$. Show that $k(w) = w$.
+++ hint
What does each side say about the coefficient of $w^j$?
+++
On the left it is $\lambda^jk_j$, on the right $\lambda k_j$. So $(\lambda^j - \lambda)\,k_j = 0$. For $j \ge 2$ we have $|\lambda^{j-1}| \ne 1$, so $\lambda^j \ne \lambda$, and $k_j = 0$.
:::

Here is the reason why one complex variable is so friendly. In the coordinate $w$ the step is $w \mapsto \lambda w$, and it multiplies the term $w^j$ by $\lambda^j$. This term would [keep step with $w$](/read/dev.top.hyperbolic-dynamics.hartman.four-is-two-squared) only for $\lambda^j = \lambda$. With $|\lambda|$ different from $0$ and $1$ this never happens. *In one variable nothing can keep step.*

And if $|\lambda| = 1$? For $\lambda = 1$ take $f(z) = z + z^2$. A coordinate would give $\varphi(f(z)) = \varphi(z)$, and as $\varphi$ is one to one near $0$, $f(z) = z$. That is false. So there is none.

For $\lambda = e^{2\pi i\alpha}$ with an irrational $\alpha$ the numbers $\lambda^j - \lambda$ with $j \ge 2$ are not $0$. But by [Dirichlet's theorem](/atom/nt.approx.dirichlet) some $q\alpha$ with $q \ge 1$ are as near to whole numbers as you like, and then $|\lambda^{q + 1} - \lambda| = |e^{2\pi iq\alpha} - 1|$ is as small as you like. And one has to divide by these numbers: if one looks for $\varphi(z) = z + b_2z^2 + b_3z^3 + \cdots$, comparing the coefficients of $z^j$ in $\varphi(f(z)) = \lambda\varphi(z)$ gives $(\lambda^j - \lambda)\,b_j$ in terms of $f$ and $b_2, \dots, b_{j-1}$. It is known that the coordinate exists if fractions approximate $\alpha$ badly (Siegel), and can fail to exist if they approximate it too well (Cremer). Neither is proved here.

::drills unique

## When the slope is zero

For a step with the slope $0$ the quotient $\frac{|f(z)|}{|z|}$ tends to $0$ for $z \to 0$. So near $0$ it comes in faster than with any fixed factor other than $0$. If $f$ is constant near $0$, it is the multiplication by $0$ itself. If not, no coordinate can make it this multiplication, since that sends everything to one point. What could be the simplest model now?

Take [Newton's step for a square root](/read/dev.ana.deriv.newton.what-was-dropped), $N(x) = \frac12\bigl(x + \frac ax\bigr)$ with $a = r^2$, $r > 0$. It keeps $r$ in its place, with the slope $0$. Look only at $x > 0$.

:::pause newton
Let $\varphi(x) = \frac{x - r}{x + r}$. Compute $\varphi(N(x))$.
+++
$N(x) - r = \frac{x^2 - 2rx + r^2}{2x} = \frac{(x - r)^2}{2x}$ and $N(x) + r = \frac{(x + r)^2}{2x}$. So $\varphi(N(x)) = \varphi(x)^2$. *In this coordinate Newton's method is squaring.* This is why the number of correct digits is roughly doubled near $r$: with the relative error $e = \frac{x - r}r$ the next one is $\frac{e^2}{2(1 + e)}$.
:::

:::atom ana.complex-dynamics.boettcher | Böttcher's coordinate
Let $f$ be holomorphic near $0$ with a zero of the order $m \ge 2$ at $0$. There is a holomorphic function $\varphi$ near $0$ with $\varphi(0) = 0$, $\varphi'(0) \ne 0$ and
$$\varphi(f(z)) = \varphi(z)^m .$$
It is unique up to a factor $\omega$ with $\omega^{m-1} = 1$.
:::

The proof has the same idea. If $\varphi$ exists, then $\varphi(z)$ is a root $\varphi(f^n(z))^{1/m^n}$. So one takes such roots of $f^n(z)$ and lets $n$ grow. The care goes into the choice of the roots.

So near a fixed point of a holomorphic map there are three faces. $\lambda \ne 0$ with $|\lambda| \ne 1$: a multiplication. $\lambda = 0$: a pure power, or everything goes to $0$ at once. $|\lambda| = 1$: here it becomes difficult.

::drills power

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The coordinate in which a step is a multiplication need not be guessed. For $0 < |\lambda| < 1$ go $n$ steps, multiply by $\lambda^{-n}$, and wait. For $|\lambda| > 1$ do this with the inverse step.
- It converges because the error of the linear part is at most of the size of the square of the distance.
- For $0 < |\lambda| \ne 1$ it is the only holomorphic one with the slope $1$ at $0$, because $\lambda^j \ne \lambda$ for $j \ge 2$: no term keeps step.
- With the slope $0$ the model is a power, if the map is not constant near the point. Newton's method for square roots is squaring in disguise.
:::

## Problems

:::write logarithm proof | A logarithm out of square roots
Begin with a number $x > 0$ and take the square root again and again. Show that $2^n\bigl(x^{1/2^n} - 1\bigr)$ converges, and find the limit. For which map and which fixed point is this the coordinate of Koenigs?
+++ hint
$x^{1/2^n} = e^{2^{-n}\ln x}$. For the second question use $z = x - 1$.
+++
With $h = 2^{-n}$ we have $\frac{e^{h\ln x} - 1}h \to \ln x$, the slope of $e^{h\ln x}$ at $h = 0$. The map is $\sqrt x$ with the fixed point $1$ and the slope $\frac12$. With $z = x - 1$ it is $f(z) = \sqrt{1 + z} - 1$, and $\varphi(z) = \ln(1 + z)$ satisfies $\varphi(f(z)) = \frac12\varphi(z)$ and $\varphi'(0) = 1$. People have in fact calculated tables of logarithms in this way, with many square roots.
:::

:::write moebius proof | A fraction
Let $f(z) = \frac z{3 + z}$. Find the coordinate near $0$ with $\varphi(f(z)) = \frac13\varphi(z)$ and $\varphi'(0) = 1$, and with it a formula for $f^n(z)$ for all $z$ near $0$.
+++ hint
Look at $\frac1{f(z)}$. In the ruler $u = \frac1z$ the step is $u \mapsto 3u + 1$. Which number is kept?
+++
Take $z \ne 0$ with $|z| < 1$. Then $|f(z)| \le \frac{|z|}2$, so the whole orbit stays in this disc and is never $0$. We have $\frac1{f(z)} = \frac3z + 1$. The step $u \mapsto 3u + 1$ keeps $-\frac12$, so $u + \frac12$ is multiplied by $3$. Its reciprocal is multiplied by $\frac13$:
$$\varphi(z) = \frac1{\frac1z + \frac12} = \frac{2z}{2 + z} , \qquad \varphi'(0) = 1 .$$
From $\frac1{f^n(z)} + \frac12 = 3^n\bigl(\frac1z + \frac12\bigr)$ we get
$$f^n(z) = \frac{2z}{2 \cdot 3^n + (3^n - 1)z} .$$
The last formulas for $\varphi$ and $f^n$ hold for $z = 0$ too, with the value $0$.
:::

:::write half-power proof | Not smooth enough
Let $f(x) = \frac x2\bigl(1 + \frac1{\ln(1/x)}\bigr)$ for small $x > 0$ and $f(0) = 0$. Show that $f$ has the slope $\frac12$ at $0$, but that $2^nf^n(x)$ tends to infinity. Where does the proof of the page fail?
+++ hint
By which factor does $2^nf^n(x)$ grow in one step? The points satisfy $f^n(x) \ge 2^{-n}x$.
+++
As $\ln\frac1x \to \infty$ for $x \to 0$, the slope is $\frac12$, and points near $0$ stay near and tend to $0$. Let $x_n = f^n(x)$. Then $2^{n+1}x_{n+1} = 2^nx_n\cdot\bigl(1 + \frac1{\ln(1/x_n)}\bigr)$. As $x_{n+1} \ge \frac{x_n}2$, we have $\ln\frac1{x_n} \le \ln\frac1x + n\ln2$. So the product of the factors is at least the product of $1 + \frac1{\ln(1/x) + k\ln2}$ for $k < n$. Multiplied out, it is larger than the sum of the fractions, and [this sum grows beyond every bound](/read/dev.ana.series.blocks.over-the-edge), like that of $\frac1k$.

The error of the linear part is $\frac x{2\ln(1/x)}$. It is small compared with $x$, but not of the size of $x^2$. The estimate by $C|z|^2$ fails.
:::

::problem x.top.fixed.guess-the-coordinate
