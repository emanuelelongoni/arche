---
id: dev.ana.asymptotics.airy.inside-the-rainbow
title: What stands between light and dark?
status: draft
commission: the reading "light-and-dark" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.airy.inside-the-rainbow/checks/
mathematics: dev.ana.asymptotics.airy.inside-the-rainbow/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Look at the inner side of a bright rainbow. Often there are more bows there, narrow ones, green and purple, close together. The usual drawing with the refracted rays has no place for them. It ends with a sharp border: bright on the one side, dark on the other.

:::write guess line
Look at one colour only. Where is its light brightest: exactly at the border, or somewhere else? How does it become dark?
:::

The rays even predict that the light at the border is *infinitely* bright. Everybody who has seen a rainbow knows better. In 1838 the astronomer George Airy computed what the waves do instead. His curve is brightest a little inside the border, it has stripes, and it leads without a jump into the dark.

## Two rays that meet

The light of this bow has gone into a drop, was reflected once at its back, and came out again. If you look into the bright side of the border, exactly *two* such rays of one colour reach your eye from a drop. Come closer to the border, and the two rays move together. At the border they are one. Beyond it there is none.

[We know a picture for this][^phase]. A ray is a place where a phase stands still: there neighbouring ways are equally long, up to first order, and the waves agree. So we need a phase that has two stationary points for negative $x$, which meet at $x = 0$ and are gone for $x > 0$. The simplest one is
$$\varphi(t) = \frac{t^3}3 + xt .$$

[^phase]: [What is left when almost everything cancels?](/read/dev.ana.asymptotics.stationary-phase.thirteen-metres)

:::pause points
Find the stationary points of $\varphi$ for $x < 0$, for $x = 0$ and for $x > 0$. What is $\varphi''$ there?
+++
$\varphi'(t) = t^2 + x$. For $x < 0$ it is $0$ at $t = \pm\sqrt{|x|}$, and there $\varphi'' = 2t = \pm2\sqrt{|x|}$. For $x = 0$ there is one point, $t = 0$, and $\varphi''$ is $0$ there too. For $x > 0$ there is none.
:::

Near the border the phase of the light in a drop is of this form, up to scale. (This is physics, and we take it from there. It holds for drops that are not too small.) So the strength of the wave is, up to a constant factor,
$$\operatorname{Ai}(x) = \frac1{2\pi}\int_{-\infty}^\infty e^{i(t^3/3 + xt)}\,dt = \frac1\pi\int_0^\infty\cos\Bigl(\frac{t^3}3 + xt\Bigr)dt ,$$
where the integrals are limits, and what the eye sees is the square, [the brightness][^curve].

[^curve]: ![brightness]
  Brightness near the border, with light on the left. The thin curve is what the rays predict on average, without stripes.

::live ana-large/airy

## Light: two waves

Let $x = -X$ with $X > 0$. The two stationary points give two waves of the same size. We only have to add them.

:::write stripes proof | The stripes
Put $t = \sqrt X\,s$. Use the formula for a stationary point, for both points, to find the leading part of $\operatorname{Ai}(-X)$ for large $X$. (The theorem speaks of a factor $g$ that is $0$ far out. Take it for granted here that the far parts do not matter.)
+++ hint
The phase becomes $X^{3/2}\bigl(\frac{s^3}3 - s\bigr)$. At $s = \pm1$ the bracket is $\mp\frac23$, and its second derivative is $\pm2$.
+++
With $\lambda = X^{3/2}$ the two points give together
$$\sqrt{\frac\pi\lambda}\,\Bigl(e^{-\frac23i\lambda + i\pi/4} + e^{\frac23i\lambda - i\pi/4}\Bigr) = 2\sqrt{\frac\pi\lambda}\cos\Bigl(\tfrac23\lambda - \tfrac\pi4\Bigr) .$$
From $dt = \sqrt X\,ds$ and the factor $\frac1{2\pi}$ we get
$$\begin{aligned}
&\frac{\sqrt X}{2\pi}\cdot2\sqrt\pi\,X^{-3/4}\cos\Bigl(\tfrac23X^{3/2} - \tfrac\pi4\Bigr) \\
&\qquad= \frac1{\sqrt\pi\,X^{1/4}}\cos\Bigl(\tfrac23X^{3/2} - \tfrac\pi4\Bigr) .
\end{aligned}$$
:::

Where the two waves have opposite directions, they cancel each other, and it is dark, *in the middle of the light*. This is why there are narrow bows inside the bright one: for each colour a row of stripes.

:::pause dark-places
For which $X$ is the cosine $0$? Compute the first such $X$ with $\bigl(\frac{9\pi}8\bigr)^{2/3} \approx 2.32$ in mind.
+++
$\frac23X^{3/2} - \frac\pi4 = \frac\pi2 + (k - 1)\pi$ for $k = 1, 2, \ldots$, which means $X = \bigl(\frac{3\pi(4k - 1)}8\bigr)^{2/3}$. For $k = 1$ this is $2.32$. The first zero of the true function is at $-2.338$. The formula is meant for large $X$, but it is good already here.
:::

## Dark: over a pass

For $x > 0$ the phase stands still nowhere on the real line. Then we know that nearly everything cancels. But how small is the rest exactly? On the real line we see only that huge parts destroy each other. [So we leave it and look for a pass][^pass].

Put $z = -it$. Then the real line becomes the imaginary axis, and one may push it to the right, onto the vertical line through any $c > 0$. (Reflecting $t$ to $-t$ first, one gets the exponent $\frac{z^3}3 - xz$ on a line that is run through upwards.)

[^pass]: [Which way leads through the pass?](/read/dev.ana.asymptotics.saddle.twenty-steps-home)

:::write shadow proof | Into the shadow
The exponent is $f(z) = \frac{z^3}3 - xz$. Where does $f'$ vanish? Put $z = \sqrt x + iy$ and compute $f(z)$ exactly. Which unit for $y$ makes the leading part free of $x$?
+++ hint
$f(\sqrt x + iy) = f(\sqrt x) + \frac12f''(\sqrt x)(iy)^2 + \frac16f^{(3)}(\sqrt x)(iy)^3$, and there are no further terms.
+++
$f'(z) = z^2 - x$ is $0$ at $z = \pm\sqrt x$. We take the pass on the right. There $f = -\frac23x^{3/2}$ and $f'' = 2\sqrt x$, so
$$f(\sqrt x + iy) = -\frac23x^{3/2} - \sqrt x\,y^2 - \frac{iy^3}3 .$$
With $y = x^{-1/4}u$ the square becomes $u^2$, and the cube $\frac i3x^{-3/4}u^3$ tends to $0$. So
$$\operatorname{Ai}(x) = \frac{e^{-\frac23x^{3/2}}}{2\pi x^{1/4}}\int_{-\infty}^\infty e^{-u^2 - \frac i3x^{-3/4}u^3}\,du .$$
The size of the integrand is $e^{-u^2}$, so by dominated convergence the integral tends to $\sqrt\pi$. Hence $\operatorname{Ai}(x) \sim \frac1{2\sqrt\pi\,x^{1/4}}\,e^{-\frac23x^{3/2}}$.
:::

So the light does not stop at the border. It goes on into the dark, and there it falls off faster than any power, and even faster than exponentially.

:::recall guess
This was your guess about the brightest place. Compare:
:::

The brightest place lies inside, at $x \approx -1.02$. At the border itself there is only $44$ per cent of the greatest brightness. At $x = 1$, in what the rays call shadow, there are still $6$ per cent, and at $x = 2$ less than half a per cent.

:::atom ana.asymptotics.airy | Airy's function
For $c > 0$ and $x \in \mathbb C$ let
$$\operatorname{Ai}(x) = \frac1{2\pi i}\int_{c - i\infty}^{c + i\infty}e^{z^3/3 - xz}\,dz .$$

(a) The integral converges absolutely and does not depend on $c$. The function satisfies $\operatorname{Ai}''(x) = x\operatorname{Ai}(x)$.

(b) For real $x \to \infty$ we have $\operatorname{Ai}(x) \cdot 2\sqrt\pi\,x^{1/4}\,e^{\frac23x^{3/2}} \to 1$.

(c) For real $x \to \infty$ we have $\operatorname{Ai}(-x) = \frac1{\sqrt\pi\,x^{1/4}}\Bigl(\cos\bigl(\frac23x^{3/2} - \frac\pi4\bigr) + O(x^{-3/4})\Bigr)$.
:::

::drills sides

## One equation for both sides

The function that leads from stripes to shadow satisfies a very simple equation, $y'' = xy$.

:::write equation proof | Where does the equation come from?
Differentiate under the integral sign twice, and compute $\operatorname{Ai}''(x) - x\operatorname{Ai}(x)$.
+++ hint
$(z^2 - x)\,e^{z^3/3 - xz}$ is a derivative with respect to $z$.
+++
Each derivative with respect to $x$ brings down a factor $-z$. So
$$\begin{aligned}
\operatorname{Ai}''(x) - x\operatorname{Ai}(x) &= \frac1{2\pi i}\int(z^2 - x)\,e^{z^3/3 - xz}\,dz \\
&= \frac1{2\pi i}\int\frac d{dz}\,e^{z^3/3 - xz}\,dz = 0 ,
\end{aligned}$$
because $e^{z^3/3 - xz}$ tends to $0$ at both ends of the line: its size there is $e^{c^3/3 - cy^2}$, up to a bounded factor.
:::

:::pause read
Read the equation as a law about a curve. For $x < 0$, to which side does the curve bend when it is above the axis? And for $x > 0$?
+++
For $x < 0$ and $y > 0$ we have $y'' < 0$: the curve bends back towards the axis. The same holds below the axis. So it swings, and the further to the left, the faster. For $x > 0$ the curve bends *away* from the axis. There it cannot swing. It runs away, or it comes down to the axis ever more slowly.
:::

So one equation has light and shadow in it, and the border is where the factor $x$ changes its sign. Among all solutions, $\operatorname{Ai}$ and its multiples are the only ones that tend to $0$ in the shadow. All the others grow there beyond all bounds.

Is it a coincidence that the power $\frac14$ stands on both sides? [An uneven clock explains it](/read/dev.ana.asymptotics.liouville-green.turning-the-peg).

::drills law

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two stationary points give two waves of equal size, and their sum has stripes. No stationary point gives shadow.
- Where the two points meet, the formula for one point fails, since $\varphi'' = 0$. Airy's function takes over there.
- In the shadow one leaves the real line and goes over a pass. This gives the exact size of something tiny.
- $y'' = xy$ swings for $x < 0$ and cannot swing for $x > 0$.
:::

## Problems

:::write inside proof | Never brightest at the border
Let $y$ be a real solution of $y'' = xy$, not the function $0$, with $y(x) \to 0$ for $x \to \infty$. Show that $y^2$ is strictly falling on $[0, \infty)$, and that its slope at $0$ is not $0$. Why does it follow that the light is not brightest at the border?
+++ hint
Look at $yy'$, half the derivative of $y^2$. What is its derivative for $x > 0$?
+++
$(yy')' = y'^2 + yy'' = y'^2 + xy^2 \ge 0$ for $x \ge 0$. For $x > 0$ it is $0$ only where $y = y' = 0$. This happens nowhere, since otherwise $y$ would be the function $0$. So $yy'$ rises strictly on $[0, \infty)$.

If $yy'$ were $\ge 0$ at some $x_0 \ge 0$, it would be positive from there on. Then $y^2$ would rise strictly from $x_0$ on and could not tend to $0$. So $yy' < 0$ on all of $[0, \infty)$, also at $0$. Hence $y^2$ falls there and has a negative slope at $0$. A little to the left of $0$ it is larger than at $0$. We have not computed a single value of $\operatorname{Ai}$.
:::

:::write drops proof | Large drops, narrow stripes
Let $\lambda > 0$ and let $\theta$ be a real number. Show that $\int_{-\infty}^\infty e^{i\lambda(t^3/3 + \theta t)}\,dt = 2\pi\lambda^{-1/3}\operatorname{Ai}(\lambda^{2/3}\theta)$. In a drop $\lambda$ grows like its radius, and $\theta$ is the angle to the border, up to scale. What happens to the stripes if all drops become eight times as large? Why does one see no stripes if the drops have very different sizes?
+++ hint
Which substitution turns $\lambda\frac{t^3}3$ into $\frac{u^3}3$?
+++
With $t = \lambda^{-1/3}u$ the exponent is $i\bigl(\frac{u^3}3 + \lambda^{2/3}\theta u\bigr)$, and $dt = \lambda^{-1/3}\,du$. This is the claim. A dark stripe lies where $\lambda^{2/3}\theta$ is a zero of $\operatorname{Ai}$. If $\lambda$ becomes $8$ times as large, all the angles are divided by $8^{2/3} = 4$: the stripes move close to the border and to each other. With drops of many sizes the dark stripes of one size lie on the bright ones of another, and all is blurred. So stripes tell that the drops are small and nearly equal.
:::

:::write closer proof | Closer and closer
Let $X_k = \bigl(\frac{3\pi(4k - 1)}8\bigr)^{2/3}$. Show that $\sqrt{X_k}\,(X_{k + 1} - X_k) \to \pi$. What does this say about the stripes?
+++ hint
With $S(X) = \frac23X^{3/2}$ we have $S(X_{k + 1}) - S(X_k) = \pi$ and $S'(X) = \sqrt X$. Use the mean value theorem.
+++
$\pi = S(X_{k + 1}) - S(X_k) = \sqrt\xi\,(X_{k + 1} - X_k)$ for some $\xi$ between $X_k$ and $X_{k + 1}$. As $\frac{X_{k + 1}}{X_k} = \bigl(\frac{4k + 3}{4k - 1}\bigr)^{2/3} \to 1$, also $\frac{\sqrt\xi}{\sqrt{X_k}} \to 1$, and the claim follows. The stripes become narrower towards the inside, like $\frac1{\sqrt X}$. There the two rays differ more and more in length.
:::
