---
id: dev.ana.asymptotics.stationary-phase.thirteen-metres
title: What is left when almost everything cancels?
status: draft
commission: the reading "what-cancels" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.stationary-phase.thirteen-metres/checks/
mathematics: dev.ana.asymptotics.stationary-phase.thirteen-metres/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Walk at a steady pace, one metre in each second. Begin straight ahead, but turn to the left as you go: after one second at a rate of one degree per second, after two seconds at two degrees per second, after $t$ seconds at $t$ degrees per second. You walk for ever.

:::write guess line
How far from your start will you get? What does your way look like after ten minutes?
:::

You never get further than $13$ metres. [The furthest point][^furthest], at $12.7$ metres, is reached after about $16$ seconds. [Your way winds up][^way] round one point, in ever smaller circles, and this point is *exactly* $\sqrt{90}$ metres from the start, at an angle of $45$ degrees to your first direction. Where do the root and the $45$ degrees come from?

[^way]: ![spiral]
  The first forty-eight seconds of the walk. The start is at the lower left, and the first step goes to the right.

[^furthest]: This needs a calculation. After $40$ seconds and more, the bound for the tail below gives a distance of less than $\sqrt{90} + \frac2{40a} < 12.36$ metres, with $a = \frac\pi{180}$. For the first $40$ seconds add up steps of $h = 0.005$ seconds, each in the direction that belongs to its middle. The second derivative of $e^{iat^2/2}$ has at most the size $a + a^2t^2$, so the sums are wrong by at most $\frac{40h^2}{24}(a + 1600a^2) < 0.00003$ metres. The largest of the $8000$ distances is about $12.7329$ metres, after $16.225$ seconds. All those before $15.5$ and after $16.5$ seconds are below $12.7252$. Between two of these times you move by less than $0.005$ metres.

## A walk is an integral

After $t$ seconds you have turned by $\frac{t^2}2$ degrees in all, since this has the rate of change $t$. In radians this is $\frac a2t^2$ with $a = \frac\pi{180}$. Take the plane as the complex plane. Then your direction at the time $t$ is the number $e^{iat^2/2}$, and your place at the time $T$ is
$$\int_0^Te^{iat^2/2}\,dt .$$

So for every continuous real function $\varphi$ the integral $\int e^{i\varphi(t)}\,dt$ is a walk with the speed $1$ in the direction $\varphi(t)$. One calls $\varphi$ the *phase*. The size of the integral is the distance between the start and the end of the walk.

:::pause late
Think of the walk after $200$ seconds. You are turning at $200$ degrees per second. How large is one of your circles, about? Why does the walk after this time hardly change where you end?
+++
A full turn takes less than two seconds, so the way round is less than two metres, and the radius of the circle is about $0.3$ metres. And after each turn you are almost where you were before. All the later steps cancel each other, nearly.
:::

Later you still walk straight ahead for a moment in each turn. But we shall see that all the later steps together bring you less and less far. What remains comes from the first seconds, when you have hardly begun to turn. So here, as in [Laplace's method][^laplace], one place counts more than all others. It is not the place where something is large. *It is the place where the phase stands still.*

[^laplace]: There the exponential factor is small away from one point, *compared with its size at this point*. Here the factor $e^{i\varphi}$ has the size $1$ everywhere. [Which place wins?](/read/dev.ana.asymptotics.laplace.copy-of-a-copy)

## Where the phase moves, waves cancel

Let the phase be $\lambda\varphi(t)$ with a large number $\lambda$, and put a continuous factor $g(t)$ before the wave. The speed is now $|g(t)|$. Where $g(t) \ne 0$, the direction is $\lambda\varphi(t)$ plus the angle of the complex number $g(t)$. For $g(t) > 0$ this angle is $0$.

:::write cancel proof | One over lambda
Let $g$ and $\varphi$ be infinitely often differentiable. Let $g = 0$ outside a closed bounded interval, and $\varphi' \ne 0$ on this whole interval. Write
$$g\,e^{i\lambda\varphi} = \frac g{i\lambda\varphi'}\cdot\bigl(e^{i\lambda\varphi}\bigr)'$$
and integrate by parts. How large is $\int g\,e^{i\lambda\varphi}\,dt$ at most?
+++ hint
There are no contributions from the ends. What remains has the factor $\frac1\lambda$.
+++
As $\frac g{\varphi'}$ is $0$ at the ends of the interval, we get
$$\int g\,e^{i\lambda\varphi}\,dt = -\frac1{i\lambda}\int\Bigl(\frac g{\varphi'}\Bigr)'e^{i\lambda\varphi}\,dt .$$
The last integral has at most the size $\int\bigl|\bigl(\frac g{\varphi'}\bigr)'\bigr|\,dt$, a number without $\lambda$. So the integral is at most a constant times $\frac1\lambda$. One may even repeat this, and get $\frac1{\lambda^2}$ and every other power.
:::

The proof breaks down where $\varphi' = 0$. There one would divide by $0$. A point with $\varphi'(c) = 0$ is called *stationary*.

## Near a stationary point

Let the phase $\varphi$ be infinitely often differentiable. Near a stationary point $c$ it is about $\varphi(c) + \frac12\varphi''(c)(t - c)^2$. Suppose that $\varphi''(c) \ne 0$, and enlarge: $t - c = \frac u{\sqrt\lambda}$ with $u$ in a bounded interval. Then the error of this approximation, multiplied by $\lambda$, is at most a constant times $\frac1{\sqrt\lambda}$. This suggests that everything comes down to the walk from the beginning, taken in both directions of time. The proof follows below.

Compare it with the bell. For a real number $A > 0$ we know $\int_{-\infty}^\infty e^{-At^2/2}\,dt = \sqrt{\frac{2\pi}A}$. Our walk has $-ia$ in the place of $A$.

:::pause bold
Be bold and put $A = -ia$ into the formula. What comes out? Remember that $\frac1{-i} = i$, and that $\sqrt i$ is the number of size $1$ at the angle of $45$ degrees.
+++
Of the two roots we mean the one with positive real part, as it belongs to the bell for real $A$.
$$\int_{-\infty}^\infty e^{iat^2/2}\,dt = \sqrt{\frac{2\pi}{-ia}} = \sqrt{\frac{2\pi}a}\,\sqrt i = \sqrt{\frac{2\pi}a}\,e^{i\pi/4} .$$
Half of this belongs to the times after $0$, since $t$ and $-t$ give the same. With $a = \frac\pi{180}$ its size is $\frac12\sqrt{360} = \sqrt{90}$.
:::

There they are, the root and the $45$ degrees. The integral is named after Fresnel, who needed it for light, and the curve after Euler. The angle is half of the right angle between $1$ and $i$.

:::recall guess
This was your guess about how far you would get. Compare:
:::

And after ten minutes? Then you turn at $600$ degrees per second. You walk round circles of about ten centimetres in radius, more than one and a half each second, and you get dizzy.

But is one allowed to put a complex number into the formula? If $A$ has a positive real part, yes: [both sides are holomorphic there][^under], and [two holomorphic functions that agree on a half line agree][^identity]. Our $A = -ia$ stands just at the border, where the integrand does not become small any more.

[^under]: In a small disc round $A$ all points have a real part of at least some $\delta > 0$. There the derivative of the integrand by $A$ has at most the size $\frac{t^2}2e^{-\delta t^2/2}$. This function has a finite integral, and it also bounds the difference quotients along segments in the disc. So by dominated convergence the integral has a complex derivative.

[^identity]: [How much of such a function decides all of it?](/read/dev.ana.complex.identity.halving-each-time)

:::write border proof | Up to the border
Let $h_\varepsilon(t) = e^{-\varepsilon t^2/2}$ with $\varepsilon \ge 0$. Show that for all $T > 0$ and all $\varepsilon \ge 0$
$$\Bigl|\int_T^\infty h_\varepsilon(t)\,e^{iat^2/2}\,dt\Bigr| \le \frac2{aT} ,$$
where for $\varepsilon = 0$ the integral is meant as a limit. Why does the formula then hold for $\varepsilon = 0$ too?
+++ hint
Integrate by parts as before, with $e^{iat^2/2} = \frac1{iat}\bigl(e^{iat^2/2}\bigr)'$. The function $\frac{h_\varepsilon(t)}t$ falls.
+++
Integrating from $T$ to $T'$ by parts gives the end terms $\frac{h_\varepsilon(T')}{aT'}$ and $\frac{h_\varepsilon(T)}{aT}$ in size, and an integral of size at most $\frac1a\int_T^{T'}\bigl|\bigl(\frac{h_\varepsilon}t\bigr)'\bigr|\,dt$. As $\frac{h_\varepsilon}t$ falls, this is $\frac1a\bigl(\frac{h_\varepsilon(T)}T - \frac{h_\varepsilon(T')}{T'}\bigr)$. All together it is at most $\frac{2h_\varepsilon(T)}{aT} \le \frac2{aT}$. The same bound, with larger and larger $T$, shows that the limit for $T' \to \infty$ exists.

Now compare $\varepsilon > 0$ with $\varepsilon = 0$. Beyond $T$ both integrals are at most $\frac2{aT}$, whatever $\varepsilon$ is. So choose first $T$ so large that both rests are small, and then $\varepsilon$ so small that the parts up to $T$ are close to each other. Hence the whole integrals tend to each other too. And for $\varepsilon > 0$ the formula holds, with $A = \varepsilon - ia$. Its right side $\sqrt{\frac{2\pi}{\varepsilon - ia}}$ is continuous up to $\varepsilon = 0$.
:::

The bound also says how the circles shrink: at the time $T$ you are at most $\frac2{aT}$ from the centre.

::drills walk

## The theorem

Here $O\bigl(\frac1\lambda\bigr)$ stands for a complex number $R(\lambda)$ with $|R(\lambda)| \le \frac C\lambda$ for all large $\lambda$, with one fixed $C$. Functions such as $g$, smooth and $0$ far out, do exist. The best known is $e^{-1/(1 - t^2)}$ on $(-1, 1)$ and $0$ elsewhere, a [*bump function*][^bump].

[^bump]: Inside, each derivative is $e^{-1/(1 - t^2)}$ times a quotient of polynomials with poles only at $\pm1$. The exponential function is stronger than every pole, so all derivatives tend to $0$ at the ends. Now divide the integral of the bump from $-1$ to $x$ by its whole integral. This is a *smooth step*: it is $0$ for $x \le -1$ and $1$ for $x \ge 1$. A rising step times a falling one gives a smooth function that is $1$ on a whole neighbourhood of a point and $0$ outside a larger one.

:::atom ana.asymptotics.stationary-phase | Stationary phase
Let $\varphi : \mathbb R \to \mathbb R$ and $g : \mathbb R \to \mathbb C$ be infinitely often differentiable, and $g = 0$ outside a closed bounded interval. On this interval let $\varphi'$ have exactly one zero $c$, with $\varphi''(c) \ne 0$, and let $\sigma = \pm1$ be the sign of $\varphi''(c)$. Then for $\lambda \to \infty$
$$\int_{-\infty}^\infty g(t)\,e^{i\lambda\varphi(t)}\,dt = g(c)\sqrt{\frac{2\pi}{\lambda|\varphi''(c)|}}\;e^{i\lambda\varphi(c)}\,e^{\sigma i\pi/4} + O\Bigl(\frac1\lambda\Bigr) .$$
If $\varphi'$ has no zero there, the integral is $O\bigl(\frac1\lambda\bigr)$.
:::

Compare this with Laplace's formula. The size is the same, height times width. New are the directions. If $g(c) \ne 0$, then $g(c)\,e^{i\lambda\varphi(c)}$ points where one walks when the phase stands still, and an eighth of a turn is added, to the left or to the right. If $g(c) = 0$, the first part is $0$, and only the $O\bigl(\frac1\lambda\bigr)$ is left.

::live ana-large/walker

:::write reduce proof | From the walk to the theorem
Take a smooth function $\chi$ that is $1$ near $c$ and $0$ outside a small neighbourhood of $c$. Write $g = g_1 + g_2$ with $g_1 = \chi g$ and $g_2 = (1 - \chi)g$. Then $g_1$ is $0$ outside the small neighbourhood, and $g_2$ is $0$ near $c$. As $g_2$ is $0$ near $c$, it is the sum of two smooth functions, one for each side of $c$. By the first proof each contributes $O\bigl(\frac1\lambda\bigr)$. So only $g_1$ is left. Assume that near $c$ one can choose a new coordinate $u$ with $u(c) = 0$ and $\varphi = \varphi(c) + \sigma u^2$ exactly. Then the integral with $g_1$ becomes $e^{i\lambda\varphi(c)}\int G(u)\,e^{\sigma i\lambda u^2}\,du$ with a function $G$ that is $0$ outside a bounded interval. Write $G(u) = G(0)\,e^{-u^2} + uH(u)$, and find the leading part and the size of the rest.
+++ hint
The factor $u$ in $uH(u)$ is what one needs to integrate by parts at a stationary point. For the other part use the formula with $A = 2(1 - \sigma i\lambda)$.
+++
As $G(u) - G(0)e^{-u^2}$ is $0$ at $u = 0$, it is $u$ times an infinitely often differentiable function $H$. (If $F(0) = 0$, then $F(u) = u\int_0^1F'(su)\,ds$.) So
$$\int uH(u)\,e^{\sigma i\lambda u^2}\,du = -\frac1{2\sigma i\lambda}\int H'(u)\,e^{\sigma i\lambda u^2}\,du = O\Bigl(\frac1\lambda\Bigr) .$$
(For large $|u|$ we have $H(u) = -\frac{G(0)}ue^{-u^2}$, so $H'$ has a finite integral.) The other part is $G(0)\sqrt{\frac\pi{1 - \sigma i\lambda}}$, by the bell with a complex $A$ of positive real part. For large $\lambda$ this is $G(0)\sqrt{\frac\pi\lambda}\,e^{\sigma i\pi/4}$ up to an error of the size $\lambda^{-3/2}$. As $u'(c) = \sqrt{\frac{|\varphi''(c)|}2}$, we have $G(0) = g(c)\sqrt{\frac2{|\varphi''(c)|}}$. This gives the formula.
:::

That such a coordinate exists is not hard. By Taylor's formula $\varphi(t) - \varphi(c) = (t - c)^2\psi(t)$ with $\psi(c) = \frac{\varphi''(c)}2 \ne 0$, and $u = (t - c)\sqrt{|\psi(t)|}$ does it.

::drills phase

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For a continuous real $\varphi$ the integral $\int e^{i\varphi}\,dt$ is a walk with speed $1$ in the direction $\varphi$. The size of the integral is the distance from start to end.
- Let $\varphi$ and $g$ be smooth on a whole closed bounded interval, ends included, and $\varphi' \ne 0$ everywhere on it. Then a fast wave cancels itself up to $\frac1\lambda$. The reason is integration by parts.
- Let $\varphi$ and $g$ be smooth and $g$ be $0$ far out. A single stationary point $c$ with $\varphi''(c) \ne 0$ leaves $g(c)\,e^{i\lambda\varphi(c)}\sqrt{\frac{2\pi}{\lambda|\varphi''(c)|}}$, turned by an eighth of a turn, and a rest of the size $\frac1\lambda$ at most.
- The eighth of a turn is the angle of $\sqrt i$: the bell $\sqrt{\frac{2\pi}A}$ with an imaginary $A$.
:::

## Problems

:::write twostops proof | Two places
Let $\varphi(t) = \frac{t^3}3 - t$, and let $g$ be infinitely often differentiable, $0$ outside $[-3, 3]$, and $g(1) = g(-1) = 1$. Find the leading part of $\int g\,e^{i\lambda\varphi}\,dt$. For which large $\lambda$ is this leading part $0$?
+++ hint
Cut $g$ into two pieces, each with one stationary point in it.
+++
$\varphi'(t) = t^2 - 1$ is $0$ at $1$ and $-1$, with $\varphi''(\pm1) = \pm2$ and $\varphi(\pm1) = \mp\frac23$. Take a smooth step $s$ that is $0$ for $t \le -\frac12$ and $1$ for $t \ge \frac12$. Then $g = sg + (1 - s)g$. The first part is $0$ for $t \le -\frac12$ and has only the stationary point $1$, and the second one is $0$ for $t \ge \frac12$ and has only $-1$. The theorem gives
$$\sqrt{\frac\pi\lambda}\,\Bigl(e^{-\frac23i\lambda + i\pi/4} + e^{\frac23i\lambda - i\pi/4}\Bigr) = 2\sqrt{\frac\pi\lambda}\cos\Bigl(\tfrac23\lambda - \tfrac\pi4\Bigr) .$$
This is $0$ where $\frac23\lambda - \frac\pi4$ is an odd multiple of $\frac\pi2$, that is for $\lambda = \frac{9\pi}8 + \frac{3\pi}2k$. The two contributions have the same size, but their directions change with $\lambda$. At these $\lambda$ they are opposite, and only the $O\bigl(\frac1\lambda\bigr)$ is left. The integral itself need not be $0$. At $\lambda = \frac{3\pi}8 + \frac{3\pi}2k$ the directions agree. This is *interference*. Where two waves of light meet on a screen and their difference in phase changes from place to place, there can be stripes of light and dark.
:::

:::write ends proof | A walk that is cut off
Show that $\int_0^1e^{i\lambda t}\,dt$ has the size $\frac2\lambda\bigl|\sin\frac\lambda2\bigr|$. There is no stationary point. Why is the integral, for most $\lambda$, not as small as $\frac1{\lambda^2}$?
+++ hint
Compute it. Which condition on $g$ in the first proof is violated here?
+++
The integral is $\frac{e^{i\lambda} - 1}{i\lambda}$, and $|e^{i\lambda} - 1| = 2\bigl|\sin\frac\lambda2\bigr|$. The walk goes round a circle of the radius $\frac1\lambda$ and stops somewhere on it. The factor $g$ is $1$ on the interval and $0$ outside. It jumps at the ends, and integration by parts leaves the end terms. How often are they as small as $\frac1{\lambda^2}$ together? Only if $\bigl|\sin\frac\lambda2\bigr| \le \frac1{2\lambda}$. For $\lambda$ between $2\pi n - \pi$ and $2\pi n + \pi$ this forces $|\lambda - 2\pi n| \le \frac\pi{2\lambda}$, because $|\sin x| \ge \frac2\pi|x|$ for $|x| \le \frac\pi2$. So the share of such $\lambda$ in each period tends to $0$.

Here is a rule for $\varphi$ and $g$ that are smooth on the whole closed interval. An end where $g \ne 0$ and $\varphi' \ne 0$ counts for $\frac1\lambda$, and a stationary point inside, with $\varphi'' \ne 0$ and $g \ne 0$, for $\frac1{\sqrt\lambda}$. If $\varphi'$ is never $0$ on the closed interval, and $g$ and all its derivatives are $0$ at both ends, the integral is smaller than every power of $\frac1\lambda$. An end with $\varphi' = 0$ needs a calculation of its own.
:::

:::write flatphase proof | Standing still for longer
Take the phase $\lambda t^4$. By which substitution does $\int_{-\infty}^\infty e^{i\lambda t^4}\,dt$ get rid of $\lambda$? Which power of $\lambda$ appears, and why is it a larger contribution than that of $\lambda t^2$? (You may take for granted that the integral has a value.)
+++ hint
Put $t = \lambda^{-1/4}u$.
+++
It is $\lambda^{-1/4}\int e^{iu^4}\,du$. The phase $t^4$ is flatter at $0$ than $t^2$. So one walks nearly straight ahead for longer. For $\lambda = 10^4$ the factor is $\frac1{10}$ instead of $\frac1{100}$. We must still see that the constant $\int e^{iu^4}\,du$ is not $0$. With $x = u^4$ its imaginary part is $\frac12\int_0^\infty x^{-3/4}\sin x\,dx$. The factor $x^{-3/4}$ falls, so each positive half wave of the sine outweighs the negative one after it, and the integral is positive. Hence for all large $\lambda$ the contribution is larger than that of $\lambda t^2$. The theorem does not speak of this case, as $\varphi''(0) = 0$.
:::

::problem x.ana.asymptotics.bessel

In all this we knew the phase near the stationary point. What can one say if one knows only that the rate of turning grows? [How far can one get if one turns more and more?](/read/dev.ana.asymptotics.van-der-corput.wheel-to-the-left)
