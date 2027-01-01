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

The light of this bow has gone into a drop, was reflected once at its back, and came out again. Take one colour and a round drop. If you look just inside the bright side of the border, exactly *two* such rays reach your eye. Come closer to the border, and the two rays move together. At the border they are one. Beyond it there is none.

[We know a picture for this][^phase]. A ray is a place where a phase stands still: there neighbouring ways take the light equally long, up to first order, and the waves agree. (What counts is the time and not the length alone, as light is slower in water.) So we need a phase that has two stationary points for negative $x$, which meet at $x = 0$ and are gone for $x > 0$. The simplest one is
$$\varphi(t) = \frac{t^3}3 + xt .$$

[^phase]: [What is left when almost everything cancels?](/read/dev.ana.asymptotics.stationary-phase.thirteen-metres)

:::pause points
Find the stationary points of $\varphi$ for $x < 0$, for $x = 0$ and for $x > 0$. What is $\varphi''$ there?
+++
$\varphi'(t) = t^2 + x$. For $x < 0$ it is $0$ at $t = \pm\sqrt{|x|}$, and there $\varphi'' = 2t = \pm2\sqrt{|x|}$. For $x = 0$ there is one point, $t = 0$, and $\varphi''$ is $0$ there too. For $x > 0$ there is none.
:::

Near the border the phase of the light in a drop is of this form, up to scale. (This is physics, and we take it from there. It holds for drops that are not too small. One also takes the size of the wave as constant near the border, and lets $t$ run over the whole line.) In this approximation the strength of the wave is, up to a constant factor,
$$\operatorname{Ai}(x) = \frac1{2\pi}\int_{-\infty}^\infty e^{i(t^3/3 + xt)}\,dt = \frac1\pi\int_0^\infty\cos\Bigl(\frac{t^3}3 + xt\Bigr)dt ,$$
where the integrals are limits, and what the eye sees is the square, [the brightness][^curve].

[^curve]: ![brightness]
  Brightness near the border, with light on the left. The thin curve is what the rays predict on average, without stripes.

::live ana-large/airy

## Light: two waves

Let $x = -X$ with $X > 0$. For large $X$ the two stationary points give two waves. They have the same size, since our cubic is symmetric and has no factor in front of the wave. We only have to add them.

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

The directions of the two waves differ by the angle $\frac43X^{3/2} - \frac\pi2$. Where they are opposite, the leading parts cancel each other. Near such places it is dark, *in the middle of the light*. This is why there are narrow bows inside the bright one: for each colour a row of stripes.

:::pause dark-places
For which $X$ is the cosine $0$? Compute the first such $X$ with $\bigl(\frac{9\pi}8\bigr)^{2/3} \approx 2.32$ in mind.
+++
$\frac23X^{3/2} - \frac\pi4 = \frac\pi2 + (k - 1)\pi$ for $k = 1, 2, \ldots$, which means $X = \bigl(\frac{3\pi(4k - 1)}8\bigr)^{2/3}$. For $k = 1$ this is $2.32$. The first zero of the true function to the left of $0$ is [at $-2.338$][^numbers]. The formula is meant for large $X$, but it is good already here.
:::

[^numbers]: This zero and the brightest place below come from a calculation. It stands in the last problem.

## Dark: over a pass

For $x > 0$ the phase stands still nowhere on the real line. For large $x$ nearly everything cancels. To see this, put $t = \sqrt x\,s$. The phase becomes $x^{3/2}\bigl(\frac{s^3}3 + s\bigr)$, its derivative by $s$ is $x^{3/2}(s^2 + 1)$, and integration by parts bounds the integral by a constant times $\frac1x$. But how small is it really? On the real line we see only that huge parts destroy each other. [So we leave it and look for a pass][^pass].

Put $z = -it$. Then $i\bigl(\frac{t^3}3 + xt\bigr) = \frac{z^3}3 - xz$ and $dt = i\,dz$. The real line becomes the imaginary axis, run through downwards. If we turn it round, we get $\frac1{2\pi i}$ times the integral upwards. And [one may push the axis to the right][^push], onto the vertical line through any $c > 0$.

[^push]: For real $x$ take the rectangle between the real parts $0$ and $c$ and the heights $R_1 < R_2$. The integral round it is $0$. On the horizontal side at the height $R$ the integrand has the size $e^{u^3/3 - uR^2 - ux}$ at $z = u + iR$. So this side gives at most $e^{c^3/3 + c|x|}\int_0^ce^{-uR^2}\,du \le e^{c^3/3 + c|x|}\frac1{R^2}$, which tends to $0$ for $R \to \pm\infty$. On the vertical line through $c$ the integral converges absolutely. So the limit on the imaginary axis exists and has the same value.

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

[The brightest place][^brightest] lies inside, at $x \approx -1.02$. At the border itself there is only $44$ per cent of the greatest brightness. At $x = 1$, in what the rays call shadow, there are still $6$ per cent, and at $x = 2$ less than half a per cent.

[^brightest]: Let $a \approx -1.0188$ be the only place between $-2.34$ and $0$ where $\operatorname{Ai}' = 0$. (The last problem shows that there is just one.) For $x < 0$ let $E(x) = \operatorname{Ai}(x)^2 - \frac1x\operatorname{Ai}'(x)^2$. This is at least $\operatorname{Ai}(x)^2$. From $\operatorname{Ai}'' = x\operatorname{Ai}$ one gets $E' = \frac1{x^2}\operatorname{Ai}'^2 \ge 0$. So for $x \le a$ we have $\operatorname{Ai}(x)^2 \le E(x) \le E(a) = \operatorname{Ai}(a)^2$. From $a$ to $0$ the function is positive and falls. And beyond $0$ its square falls, by the first problem below.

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
Each derivative with respect to $x$ brings down a factor $-z$. Let $z = c + iy$ and $x = a + ib$. The size of $e^{z^3/3 - xz}$ is $e^{c^3/3 - cy^2 - ca + by}$. As long as $x$ stays in a bounded set, this is at most a constant times $e^{-cy^2/2}$. So also after two derivatives the integrands stay below $C(1 + y^2)e^{-cy^2/2}$, and one may differentiate under the integral sign. We get
$$\begin{aligned}
\operatorname{Ai}''(x) - x\operatorname{Ai}(x) &= \frac1{2\pi i}\int(z^2 - x)\,e^{z^3/3 - xz}\,dz \\
&= \frac1{2\pi i}\int\frac d{dz}\,e^{z^3/3 - xz}\,dz = 0 ,
\end{aligned}$$
because $e^{z^3/3 - xz}$ tends to $0$ at both ends of the line, by the same bound.
:::

:::pause read
Read the equation as a law about a curve. For $x < 0$, to which side does the curve bend when it is above the axis? And for $x > 0$?
+++
For $x < 0$ and $y > 0$ we have $y'' < 0$: the curve bends back towards the axis. The same holds below the axis. Such a bend alone does not make a curve swing. But here the factor $|x|$ grows, and [every real solution except the function $0$ swings for ever][^swing], the further to the left, the faster. For $x > 0$ the curve bends *away* from the axis. There it cannot swing. It runs away, or it comes down to the axis ever more slowly.
:::

[^swing]: Look from right to left: $v(s) = y(-s)$ satisfies $v'' = -sv$. For a number $k > 0$ follow the angle $\theta$ of the complex number $v' + ikv$. Its rate is $\theta' = k\,\frac{v'^2 + sv^2}{v'^2 + k^2v^2}$. With $k = 1$ this is at least $1$ for $s \ge 1$, so the angle grows without end, and $v$ has infinitely many zeros. From one zero $a > 0$ to the next one $b$ the angle grows by $\pi$. With $k = \sqrt a$ the rate is at least $\sqrt a$, and with $k = \sqrt b$ it is at most $\sqrt b$. So $\frac\pi{\sqrt b} \le b - a \le \frac\pi{\sqrt a}$.

So one equation has light and shadow in it, and the border is where the factor $x$ changes its sign. Among all solutions, $\operatorname{Ai}$ and its multiples are the only ones that tend to $0$ in the shadow. [All the other real solutions grow there beyond all bounds][^only], in size.

[^only]: By the first problem below $\operatorname{Ai}(0) \ne 0$. For a real solution $y$ let $w = y - \frac{y(0)}{\operatorname{Ai}(0)}\operatorname{Ai}$. This is a solution with $w(0) = 0$. If $w$ is not the function $0$, then $w'(0) \ne 0$, and we may take $w'(0) > 0$, or else look at $-w$. As long as $w > 0$, we have $w'' = xw > 0$. So $w' \ge w'(0)$ and $w(x) \ge x\,w'(0)$, and $w$ never comes back to $0$. It grows without bound, and $\operatorname{Ai}$ tends to $0$. So $|y|$ grows without bound.

Is it a coincidence that the power $\frac14$ stands on both sides? [An uneven clock explains it](/read/dev.ana.asymptotics.liouville-green.turning-the-peg).

::drills law

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In our cubic model, far from the border, two stationary points give two waves of equal size, and their sum has stripes. Without a stationary point nearly everything cancels: shadow.
- Where the two points meet, the formula for one point fails, since $\varphi'' = 0$. Airy's function takes over there.
- In the shadow one leaves the real line and goes over a pass. This gives the leading size of something tiny.
- The real solutions of $y'' = xy$, except $0$, swing for $x < 0$ and cannot swing for $x > 0$.
:::

## Problems

:::write inside proof | Never brightest at the border
Let $y$ be a real solution of $y'' = xy$, not the function $0$, with $y(x) \to 0$ for $x \to \infty$. Show that $y^2$ is strictly falling on $[0, \infty)$, and that its slope at $0$ is not $0$. Why does it follow that the light is not brightest at the border?
+++ hint
Look at $yy'$, half the derivative of $y^2$. What is its derivative for $x > 0$?
+++
$(yy')' = y'^2 + yy'' = y'^2 + xy^2 \ge 0$ for $x \ge 0$. For $x > 0$ it is $0$ only where $y = y' = 0$. This happens nowhere: a solution of this linear equation is determined by its value and its slope at one place, so $y$ would be the function $0$. So $yy'$ rises strictly on $[0, \infty)$.

If $yy'$ were $\ge 0$ at some $x_0 \ge 0$, it would be positive from there on. Then $y^2$ would rise strictly from $x_0$ on and could not tend to $0$. So $yy' < 0$ on all of $[0, \infty)$, also at $0$. Hence $y^2$ falls there and has a negative slope at $0$. A little to the left of $0$ it is larger than at $0$. We have not computed a single value of $\operatorname{Ai}$.
:::

:::write drops proof | Large drops, narrow stripes
Let $\lambda > 0$ and let $\theta$ be a real number. Show that $\int_{-\infty}^\infty e^{i\lambda(t^3/3 + \theta t)}\,dt = 2\pi\lambda^{-1/3}\operatorname{Ai}(\lambda^{2/3}\theta)$. In a drop $\lambda$ grows like its radius, and $\theta$ is the angle to the border, up to scale. What happens to the stripes if all drops become eight times as large? Why can the stripes be hard to see if there are drops of many different sizes?
+++ hint
Which substitution turns $\lambda\frac{t^3}3$ into $\frac{u^3}3$?
+++
With $t = \lambda^{-1/3}u$ the exponent is $i\bigl(\frac{u^3}3 + \lambda^{2/3}\theta u\bigr)$, and $dt = \lambda^{-1/3}\,du$. This is the claim. A dark stripe lies where $\lambda^{2/3}\theta$ is a zero of $\operatorname{Ai}$. If $\lambda$ becomes $8$ times as large, all the angles are divided by $8^{2/3} = 4$: the stripes move close to the border and to each other. At a fixed angle inside the bright side the phase of the cosine grows with $\lambda$. If the sizes spread these phases over many different parts of a turn, and the drops give light of about the same strength, some are bright where others are dark, and the sum tends to have less contrast. (There are special mixtures of sizes for which many dark places still meet.) And if all drops are large, the stripes may be too fine for the eye. So stripes that one sees well suggest drops that are small and nearly equal.
:::

:::write closer proof | Closer and closer
Let $X_k = \bigl(\frac{3\pi(4k - 1)}8\bigr)^{2/3}$. Show that $\sqrt{X_k}\,(X_{k + 1} - X_k) \to \pi$. What does this say about the stripes?
+++ hint
With $S(X) = \frac23X^{3/2}$ we have $S(X_{k + 1}) - S(X_k) = \pi$ and $S'(X) = \sqrt X$. Use the mean value theorem.
+++
$\pi = S(X_{k + 1}) - S(X_k) = \sqrt\xi\,(X_{k + 1} - X_k)$ for some $\xi$ between $X_k$ and $X_{k + 1}$. As $\frac{X_{k + 1}}{X_k} = \bigl(\frac{4k + 3}{4k - 1}\bigr)^{2/3} \to 1$, also $\frac{\sqrt\xi}{\sqrt{X_k}} \to 1$, and the claim follows. These are the zeros of the cosine. The zeros of $\operatorname{Ai}$ itself have the same property: by the footnote on swinging, two neighbours $-a$ and $-b$ with $a < b$ satisfy $\frac\pi{\sqrt b} \le b - a \le \frac\pi{\sqrt a}$. So the stripes become narrower towards the inside, like $\frac1{\sqrt X}$. In our model the phases of the two rays differ by $\frac43X^{3/2}$, before the two eighths of a turn, and this grows faster and faster.
:::

:::write numbers proof | Four signs
Show that $\operatorname{Ai}'$ has exactly one zero between $-2.34$ and $0$, and that it lies between $-1.0188$ and $-1.0187$. Show the same for $\operatorname{Ai}$, with $-2.3382$ and $-2.3381$. You may use a computer for adding up.
+++ hint
Put $\operatorname{Ai}(x) = \sum a_jx^j$ into $\operatorname{Ai}'' = x\operatorname{Ai}$. For $a_0$ and $a_1$ turn the path to the rays with the angles $\pm60$ degrees, and for "exactly one" use the angle of the note on swinging.
+++
*The first two coefficients.* On the rays $z = re^{\pm i\pi/3}$ we have $\frac{z^3}3 = -\frac{r^3}3$. This gives
$$a_0 = \operatorname{Ai}(0) = \frac{\sqrt3}{2\pi}\int_0^\infty e^{-r^3/3}\,dr$$
and
$$a_1 = \operatorname{Ai}'(0) = -\frac{\sqrt3}{2\pi}\int_0^\infty r\,e^{-r^3/3}\,dr .$$
One may turn the path. Go along the imaginary axis to $\pm iR$ and from there straight to the right to the rays. For $z = u \pm iR$ with $0 \le u \le \frac R{\sqrt3}$ the real part of $\frac{z^3}3$ is at most $-\frac89uR^2$, so these pieces tend to $0$, also with a factor $z$. Now integrate the exponential series from $0$ to $4$ up to its term with $r^{240}$. The next term bounds the error, and the integrals of $r^je^{-r^3/3}$ beyond $4$ are at most $4^{j - 2}e^{-64/3}$ for $j = 0, 1$. The result is $a_0 = 0.3550280539$ and $a_1 = -0.2588194038$ with errors below $10^{-10}$.

*The signs.* The equation gives $a_2 = 0$ and $a_{j + 3} = \frac{a_j}{(j + 2)(j + 3)}$. Take the terms up to $x^{33}$. For $|x| \le 2.34$ all later ones together are below $10^{-12}$, also after one derivative, and the errors of $a_0$ and $a_1$ are multiplied by less than $14$. At $-1.0188$ and $-1.0187$ the values of $10^6\operatorname{Ai}'$ are about $3.84$ and $-50.73$. At $-2.3382$ and $-2.3381$ those of $10^6\operatorname{Ai}$ are about $-64.92$ and $5.20$. So there is a zero in each of the two short intervals.

*No others.* Let $v(s) = \operatorname{Ai}(-s)$ and $k = \sqrt{2.34}$, and follow the angle $\theta$ of $v' + ikv$. At $s = 0$ it is $\arctan\frac{ka_0}{-a_1} < 1.127$. For $0 < s \le 2.34$ its rate $k\,\frac{v'^2 + sv^2}{v'^2 + k^2v^2}$ is positive and at most $k$. So $\theta$ rises strictly and stays below $1.127 + 2.34k < 4.71 < \frac{3\pi}2$. Hence it takes the value $\frac\pi2$, where $v' = 0$, and the value $\pi$, where $v = 0$, at most once each.
:::
