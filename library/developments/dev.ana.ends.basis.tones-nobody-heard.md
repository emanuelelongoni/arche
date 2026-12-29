---
id: dev.ana.ends.basis.tones-nobody-heard
title: Is every shape a mixture of tones?
status: draft
commission: the reading "what-tones-make" of the inquiry "two-ends" in docs/proposals/levels
checks: dev.ana.ends.basis.tones-nobody-heard/checks/
mathematics: dev.ana.ends.basis.tones-nobody-heard/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the [rope in the stairwell](/read/dev.ana.ends.green.here-and-there) once more, with the pull $\frac17 + x$. Push it at one place with the strength $1$, and note how far this very place gives way. Do this for every place, and add up the numbers along the rope. The result is

$$\frac97 - \frac2{\ln8} \approx 0.3239 .$$

You have not heard a single tone. But this number is the sum of $\frac1{\lambda_n}$ over *all* tones of the rope, including those that nobody has ever calculated.

Do the same with an even string. Then out comes $\frac16$, and this says $1 + \frac14 + \frac19 + \frac1{16} + \cdots = \frac{\pi^2}6$.

:::write guess line
How can pushes know the tones?
:::

## Looking for the greatest stretch

The tones of a rope are the numbers $\lambda$ with $Lu = \lambda u$ for some $u \ne 0$ that is $0$ at both ends. Here $Lu = -(pu')'$. (We take a rope with the weight $1$ for each piece of length.) The $n$-th tone has [exactly one shape](/read/dev.ana.ends.tones.half-turns) up to factors, and shapes for different tones are perpendicular: $\int_0^1u_nu_m\,dx = 0$. We choose the factors such that $\int_0^1u_n^2\,dx = 1$. For the even string $u_n = \sqrt2\sin n\pi x$.

This looks like a symmetric matrix with its eigenvectors. For a matrix one [finds the first eigenvector](/read/dev.lin.spectral.infinite.one-entry-for-each-number) where the matrix stretches most, and goes on in the space perpendicular to it. In the end the eigenvectors form a basis.

:::pause
Try this for $L$ and the even string. How much does $L$ stretch the shape $\sin n\pi x$? What goes wrong?
+++
$L$ makes $n^2\pi^2\sin n\pi x$ of it. So it stretches by $n^2\pi^2$. There is no greatest stretch. The search cannot even begin.
:::

There is a way out: turn the problem round.

## Upside down

Let $T$ be the operation that takes a load and gives the shape,

$$(Tf)(x) = \int_0^1G(x, s)\,f(s)\,ds ,$$

with Green’s function $G$. So $T$ is the inverse of $L$.

:::pause
Let $u \ne 0$ be $0$ at both ends, with $Lu = \lambda u$. What does $T$ do with $u$? Which tone has the greatest stretch now?
+++
$u$ is the shape for the load $\lambda u$. So $u = T(\lambda u) = \lambda\,Tu$. As $u \ne 0$, $\lambda \ne 0$, and $Tu = \frac1\lambda u$.

So $T$ stretches by $\frac1{\lambda_n}$. These numbers decrease to $0$. The lowest tone has the greatest stretch.
:::

A push moves all places a little, and adding pushes makes a mean. So $T$ makes every function smoother than it was. In the language of [spaces of functions](/atom/ana.hilbert.integral-operators) $T$ is a compact operator, and since $G(x, s) = G(s, x)$, it is its own adjoint. For such operators the [spectral theorem](/atom/ana.hilbert.spectral) holds: there is an orthonormal sequence of eigenvectors, and everything that is perpendicular to all of them is sent to $0$.

:::pause
So something could still be lost: a function that $T$ sends to $0$. Let $g$ be continuous with $Tg = 0$. Why is $g = 0$?
+++
$Tg$ is the shape for the load $g$. So $g = L(Tg) = L(0) = 0$. A load that moves nothing is no load.
:::

For functions that are not continuous this needs a little more work: one [tests $g$ against smooth shapes](/atom/ana.ends.basis.proof). It is still true, so nothing is lost.

:::atom ana.ends.basis | Every shape is a mixture of tones
Let $u_1, u_2, \ldots$ be the shapes of the tones of $-(pu')' + qu = \lambda wu$ with a condition at each end, with $\int_a^bwu_n^2\,dx = 1$. For $f$ with $\int_a^bw|f|^2\,dx < \infty$ let $c_n = \int_a^bwfu_n\,dx$. Then
$$\int_a^bw\,\Bigl|f - \sum_{n \le N}c_nu_n\Bigr|^2dx \to 0 \quad (N \to \infty)$$
and $\int_a^bw|f|^2\,dx = \sum_n|c_n|^2$.
If $f$ has a continuous second derivative and satisfies both conditions, the series converges to $f$ evenly on $[a, b]$.
:::

## The shares

The number $c_n$ is the **share** of the $n$-th tone in $f$. It is found with one integral.

:::pause
Find the shares of $f(x) = x(1 - x)$ in the tones of the even string. (It is quicker to use that $-f'' = 2$.)
+++
With $u_n = \sqrt2\sin n\pi x$ and two integrations by parts, $n^2\pi^2\int_0^1fu_n = -\int_0^1fu_n'' = -\int_0^1f''u_n = 2\sqrt2\int_0^1\sin n\pi x\,dx$. The last integral is $\frac2{n\pi}$ for odd $n$ and $0$ for even $n$. So $c_n = \frac{4\sqrt2}{n^3\pi^3}$ for odd $n$, and
$$x(1 - x) = \frac8{\pi^3}\left(\sin\pi x + \frac{\sin3\pi x}{27} + \frac{\sin5\pi x}{125} + \cdots\right) .$$
:::

One tone already gives nearly the whole parabola. Other shapes are harder.

::live ana-ends/mix

For the shape with a corner the shares decrease like $\frac1{n^2}$, for the shape that does not fit the ends only like $\frac1n$.

::drills shares

## In which sense

Look at the constant function $1$ in the tool. Each $u_n$ is $0$ at both ends, so each finite mixture is $0$ there. It cannot come close to $1$ at the ends. But the *area* of the square of the error tends to $0$. The error withdraws to shorter and shorter pieces near the ends.

:::pause
Test it with the second formula in the theorem. What does $\int_0^1f^2 = \sum c_n^2$ say for $f = 1$?
+++
$c_n = \sqrt2 \cdot \frac2{n\pi}$ for odd $n$. So $1 = \frac8{\pi^2}\left(1 + \frac19 + \frac1{25} + \cdots\right)$, that is, $1 + \frac19 + \frac1{25} + \cdots = \frac{\pi^2}8$.
:::

If $f$ is smooth and fits both ends, the convergence is even. The idea is to divide the work. The load $h = Lf$ has the shares $h_n = \int_0^1Lf\,u_n = \int_0^1f\,Lu_n = \lambda_nc_n$. So

$$\begin{aligned}\sum_{n > N}|c_nu_n(x)| &= \sum_{n > N}|h_n| \cdot \frac{|u_n(x)|}{\lambda_n} \\[2pt] &\le \Bigl(\sum_{n > N}h_n^2\Bigr)^{1/2}\Bigl(\sum_n\frac{u_n(x)^2}{\lambda_n^2}\Bigr)^{1/2} .\end{aligned}$$

The first factor tends to $0$. The numbers $\frac{u_n(x)}{\lambda_n}$ are the shares of the function $s \mapsto G(x, s)$. So the second factor is $\left(\int_0^1G(x, s)^2\,ds\right)^{1/2}$, which stays bounded for all $x$ together.

::drills sense

## The sum over all tones

Now we can answer the question from the beginning. Push at $s$. The shape $x \mapsto G(x, s)$ is a mixture of tones, and we have just seen its shares, $\frac{u_n(s)}{\lambda_n}$. So one expects

$$G(x, s) = \sum_n\frac{u_n(x)\,u_n(s)}{\lambda_n} .$$

:::pause
Put $x = s$ and add up along the rope. What happens?
+++
$$\int_0^1G(x, x)\,dx = \sum_n\frac1{\lambda_n}\int_0^1u_n(x)^2\,dx = \sum_n\frac1{\lambda_n} .$$
:::

So this is how pushes know the tones. How far a place gives way under its own push is made of all tones together, and [adding along the rope][^diagonal] removes the shapes and leaves the numbers. For a matrix the sum of the diagonal is the sum of the eigenvalues. This is the same, with an integral in place of the sum.

[^diagonal]: ![diagonal]
  Pushes at seven places of the even string. The peaks lie on the curve $G(x, x) = x(1 - x)$, and the area under it is $\frac16$.

:::atom ana.ends.trace | The sum of the reciprocals of all tones
If $0$ is not a tone, then $\displaystyle\sum_n\frac1{\lambda_n} = \int_a^bG(x, x)\,w(x)\,dx$.
:::

:::pause
Calculate both sides for the even string. Then check the number for the rope in the stairwell, where $G(x, x) = \frac{t(\ln8 - t)}{\ln8}$ with $t = \ln(1 + 7x)$.
+++
*The even string.* $\sum\frac1{n^2\pi^2} = \int_0^1x(1 - x)\,dx = \frac16$. So $\sum\frac1{n^2} = \frac{\pi^2}6$.

*The rope.* Let $y = 1 + 7x$. Then $\int_0^1t\,dx = \frac17\int_1^8\ln y\,dy = \frac{8\ln8 - 7}7$ and $\int_0^1t^2\,dx = \frac17\int_1^8\ln^2y\,dy = \frac{8\ln^28 - 16\ln8 + 14}7$. So
$$\begin{aligned}\int_0^1\left(t - \frac{t^2}{\ln8}\right)dx &= \frac{8\ln8 - 7}7 - \frac{8\ln8 - 16}7 - \frac2{\ln8} \\[2pt] &= \frac97 - \frac2{\ln8} .\end{aligned}$$
:::

The first three tones of the rope, $5.035$, $20.52$ and $46.35$, give $0.1986 + 0.0487 + 0.0216 = 0.2689$. The rest, $0.055$, belongs to all others.

::drills sum

## Catching the lowest tone

This is also useful. All $\lambda_n$ of the rope are positive, so $\frac1{\lambda_1}$ is less than the whole sum:

$$\lambda_1 > \frac1{0.3240} > 3.08 .$$

And from above? If $f$ has a continuous second derivative, is $0$ at both ends and has the shares $c_n$, then

$$\begin{aligned}\int_0^1pf'^2\,dx &= \int_0^1f\,Lf\,dx \\[2pt] &= \sum_n\lambda_nc_n^2 \ge \lambda_1\sum_nc_n^2 = \lambda_1\int_0^1f^2\,dx .\end{aligned}$$

So *every* such trial shape $f \ne 0$ gives an upper bound.

:::pause
Try $f(x) = x(1 - x)$ with $p = \frac17 + x$.
+++
$\int_0^1f^2 = \frac1{30}$. And $\int_0^1\left(\frac17 + x\right)(1 - 2x)^2\,dx = \frac17 \cdot \frac13 + \frac16 = \frac3{14}$. So $\lambda_1 \le 30 \cdot \frac3{14} = \frac{45}7 < 6.43$.
:::

So $3.08 < \lambda_1 < 6.43$, without solving anything. The true value is about $5.035$.

## A problem without a single tone

Is there always a tone? Hold the value *and* the slope at the left end, $u(0) = u'(0) = 0$, and ask nothing at the right end.

:::pause
Which $\lambda$ are tones of $-u'' = \lambda u$ with $u(0) = u'(0) = 0$? The inverse still exists. What is different about it?
+++
None. A solution that starts with place $0$ and slope $0$ is $0$, for each $\lambda$.

The inverse is $(Vf)(x) = -\int_0^x(x - s)f(s)\,ds$. It also is an integral operator, but its kernel is $-(x - s)$ for $s \le x$ and $0$ for $s \ge x$. It is not symmetric. What is pushed at $s$ is only seen on the right of $s$. So the spectral theorem has nothing to say.
:::

The symmetry of Green’s function was not only a nice fact about pushing here and measuring there. The basis rests on it.

:::recall guess
This was your guess about pushes and tones.
:::

:::write whole-proof proof | From pushes to a basis, with nothing in front of you
Let $p > 0$ have a continuous derivative on $[0, 1]$, let $Lu = -(pu')'$ with held ends, and let $T$ be integration against Green’s function. Use these facts: $T$ is compact and its own adjoint on the space $H$ of functions with an integrable square; $Tg = 0$ only for $g = 0$; $Tg$ is continuous, and for continuous $g$ it is the shape with $L(Tg) = g$ and held ends. Use also the spectral theorem. Show that $H$ has an orthonormal basis $u_1, u_2, \ldots$ of shapes with $Lu_n = \lambda_nu_n$ and held ends, and that $\lambda_n > 0$ and $\lambda_n \to \infty$.
+++ hint
Take an eigenvector $g$ of $T$ for $\mu \ne 0$. Why is it continuous? What is $Lg$?
+++
By the spectral theorem there is an orthonormal sequence of eigenvectors $u_n$ of $T$ with real eigenvalues $\mu_n \ne 0$, such that each vector perpendicular to all $u_n$ is sent to $0$ by $T$. As $T$ sends only $0$ to $0$, no vector except $0$ is perpendicular to all $u_n$. So the $u_n$ are an orthonormal basis. $H$ has infinite dimension, so there are infinitely many, and $\mu_n \to 0$.

From $u_n = \frac1{\mu_n}Tu_n$ we see that $u_n$ may be taken continuous. Then $Tu_n$ has held ends and $L(Tu_n) = u_n$. So $u_n = \frac1{\mu_n}Tu_n$ has held ends too, and $Lu_n = \frac1{\mu_n}u_n$. Let $\lambda_n = \frac1{\mu_n}$.

Finally, with one integration by parts,
$$\lambda_n = \lambda_n\int_0^1|u_n|^2 = \int_0^1\overline{u_n}\,Lu_n = \int_0^1p\,|u_n'|^2 \ge 0 ,$$
and $\lambda_n \ne 0$. So $\lambda_n > 0$, and as $\mu_n \to 0$, $\lambda_n \to \infty$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $L$ has no greatest stretch, but its inverse does. The inverse is integration against Green’s function, and its eigenvalues are $\frac1{\lambda_n}$.
- The inverse is compact and its own adjoint, and it sends no load to $0$. So the shapes of the tones are a basis.
- Every function is the sum of its shares in the mean. If it is smooth and fits both ends, the sum converges evenly.
- $\sum\frac1{\lambda_n} = \int G(x, x)\,w\,dx$. This sum bounds the lowest tone from below, and each trial shape bounds it from above.
- Without symmetry there may be no tone at all.
:::

## Problems

:::write fourth proof | The fourth powers
Let $G$ be Green’s function of the even string. Use its shares to show that $\sum_n\frac1{\lambda_n^2} = \int_0^1\int_0^1G(x, s)^2\,ds\,dx$, and find $1 + \frac1{2^4} + \frac1{3^4} + \cdots$
+++ hint
For fixed $x$ the function $s \mapsto G(x, s)$ has the shares $\frac{u_n(x)}{\lambda_n}$. All terms are positive, so you may integrate a sum term by term.
+++
We have $\int_0^1G(x, s)u_n(s)\,ds = (Tu_n)(x) = \frac{u_n(x)}{\lambda_n}$. So by the theorem $\int_0^1G(x, s)^2\,ds = \sum_n\frac{u_n(x)^2}{\lambda_n^2}$ for each $x$. Integrate over $x$, term by term, since the terms are not negative. With $\int_0^1u_n^2 = 1$ this gives the claim.

For the even string $\lambda_n = n^2\pi^2$, and by symmetry
$$\begin{aligned}\int_0^1\int_0^1G^2 &= 2\int_0^1\int_0^sx^2(1 - s)^2\,dx\,ds \\[2pt] &= \frac23\int_0^1s^3(1 - s)^2\,ds = \frac23\left(\frac14 - \frac25 + \frac16\right) \\[2pt] &= \frac23 \cdot \frac1{60} = \frac1{90} .\end{aligned}$$
So $\sum\frac1{n^4} = \frac{\pi^4}{90}$.
:::

:::write open-end proof | One end free
Now let the even string be held on the left and free on the right: $-u'' = \lambda u$, $u(0) = 0$, $u'(1) = 0$. Find Green’s function and all tones. Which sum do you get? Compare it with the sum for held ends.
+++ hint
Which shape without a load fits the right end?
+++
The shape $u_1 = x$ fits on the left, and $u_2 = 1$ fits on the right. So $c = u_1'u_2 - u_1u_2' = 1$ and $G(x, s) = \min(x, s)$. In particular $0$ is not a tone. If $\lambda < 0$, say $\lambda = -k^2$, the shape would be $\sinh kx$ with the slope $k\cosh k \ne 0$ at $1$. For $\lambda = k^2 > 0$ it is $\sin kx$ with $\cos k = 0$. So $\lambda_n = \left(n - \frac12\right)^2\pi^2$.

The theorem gives $\sum_n\frac1{(n - \frac12)^2\pi^2} = \int_0^1x\,dx = \frac12$. So $\sum_n\frac4{(2n - 1)^2} = \frac{\pi^2}2$ and
$$1 + \frac19 + \frac1{25} + \cdots = \frac{\pi^2}8 .$$
For held ends $S = \sum\frac1{n^2} = \frac{\pi^2}6$. The even $n$ have the sum $\frac S4$, so the odd ones have $\frac34S = \frac{\pi^2}8$. The two agree.
:::

:::write second proof | A bound for the second tone
Let $L$ be as in the text, with held ends and the tones $\lambda_1 < \lambda_2 < \cdots$. Let $f$ and $g$ have continuous second derivatives and held ends, and suppose that none is a multiple of the other. Suppose that for a number $K$ every combination $u = \alpha f + \beta g$ with real $\alpha, \beta$ satisfies $\int_0^1pu'^2 \le K\int_0^1u^2$. Show that $\lambda_2 \le K$.
+++ hint
Among the combinations there is one that has no share in the first tone.
+++
The share $c_1$ of $\alpha f + \beta g$ is $\alpha\int fu_1 + \beta\int gu_1$. This is one linear equation $c_1 = 0$ for two unknown numbers. So there are $\alpha, \beta$, not both $0$, for which $u = \alpha f + \beta g$ has $c_1 = 0$. As $f$ and $g$ are independent, $u \ne 0$. Then
$$\begin{aligned}K\int_0^1u^2 &\ge \int_0^1pu'^2 \\[2pt] &= \int_0^1u\,Lu = \sum_{n \ge 2}\lambda_nc_n^2 \\[2pt] &\ge \lambda_2\sum_{n \ge 2}c_n^2 = \lambda_2\int_0^1u^2 .\end{aligned}$$
Here the shares of $Lu$ are $\lambda_nc_n$, and the integral of a product is the sum of the products of the shares. Divide by $\int_0^1u^2 > 0$.
:::
