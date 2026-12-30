---
id: ana.asymptotics.stationary-phase
status: draft
reading:
  - id: dev.ana.asymptotics.stationary-phase.thirteen-metres
    says: How a walk that turns more and more leads to the theorem, and where the eighth of a turn comes from.
  - id: dev.ana.asymptotics.van-der-corput.wheel-to-the-left
    says: What one still knows if the phase is not given, but only a bound for its second derivative.
  - id: dev.ana.asymptotics.airy.inside-the-rainbow
    says: What happens where two places of standstill meet.
says: |-
  Let $\varphi$ be a real and $g$ a complex function on the line, both infinitely often differentiable, and $g = 0$ outside a closed bounded interval. On this interval let $\varphi'$ be $0$ at exactly one point $c$, and let $\varphi''(c) \ne 0$. Let $\epsilon$ be $+1$ or $-1$, the sign of $\varphi''(c)$. Then for $\lambda \to \infty$
  $$\int_{-\infty}^\infty g\,e^{i\lambda\varphi}\,dt = g(c)\sqrt{\frac{2\pi}{\lambda|\varphi''(c)|}}\;e^{i\lambda\varphi(c)}\,e^{\epsilon i\pi/4} + O\Bigl(\frac1\lambda\Bigr) .$$
  **Only the place where the phase stands still counts.** If there is none, the integral is $O\bigl(\frac1\lambda\bigr)$.
needs: '$e^{i\alpha}$ is the number of size $1$ at the angle $\alpha$. $O\bigl(\frac1\lambda\bigr)$ stands for something of size at most a constant times $\frac1\lambda$, for large $\lambda$.'
techniques:
  - name: Look for the standstill
    says: 'Write the integrand as size times $e^{i\lambda\varphi}$ and solve $\varphi'' = 0$. Every solution with $\varphi'''' \ne 0$ gives one wave.'
  - name: Integrate by parts where the phase moves
    says: 'Use $e^{i\lambda\varphi} = \frac1{i\lambda\varphi''}\bigl(e^{i\lambda\varphi}\bigr)''$. Each time one gains a factor $\frac1\lambda$. The price is a derivative of $\frac g{\varphi''}$.'
  - name: Follow the standstill
    says: 'If $\varphi$ depends on a place and a time, solve $\varphi'' = 0$ for the place. It tells where a group of waves is.'
neighbours:
  stronger:
    items:
      - atom: ana.asymptotics.airy
        name: When two standstills meet
        says: 'Where $\varphi''''(c) = 0$ too, the formula fails. If the third derivative is not $0$ there, Airy’s function takes over near this place, and the power is $\lambda^{-1/3}$.'
  weaker:
    items:
      - atom: ana.asymptotics.van-der-corput
        name: Only a bound
        says: 'If one knows only $\varphi'''' \ge \mu$, the integral is at most $\frac8{\sqrt\mu}$, for every interval. There the phase need not be known.'
  elsewhere:
    items:
      - atom: ana.asymptotics.laplace
        name: Hills instead of waves
        how: 'the same formula, without $i$'
        says: 'For $e^{\lambda\varphi}$ the highest point wins, because everything else is small.'
      - atom: ana.asymptotics.saddle
        name: The saddle point method
        how: joins the two
        says: 'For holomorphic $\varphi$ one moves the path until the wave becomes a hill.'
      - atom: x.ana.asymptotics.bessel
        name: The mean of a plane wave
        how: used there
        says: 'The mean of $\cos(r\cos\theta)$ over all directions falls like $\frac1{\sqrt r}$.'
  confused:
    items:
      - name: The integral is large where the integrand is large
        says: 'The size of $e^{i\lambda\varphi}$ is $1$ everywhere. What counts is whether neighbours agree in direction.'
      - name: The fast part does not matter
        says: 'If $g$ is smooth there, it gives less than every power of $\frac1\lambda$. A sharp cut leaves a piece of the size $\frac1\lambda$, and an infinite place of $g$ can leave more.'
---

## A stone in a pond

:::note
![spiral]
*One standstill.* The walk with the phase $\frac a2t^2$. All later turns together bring it no further.
:::

A stone falls into deep water. After a while there are rings, long waves outside and short ones inside. Each single wave $e^{i(kx - \omega t)}$ with $k$ radians per metre has its own frequency, and for deep water $\omega = \sqrt{\gamma k}$, where $\gamma$ is the acceleration of fall. Far away in one direction the water is, up to factors that vary slowly, a sum of all of them:
$$\int g(k)\,e^{i(kx - \sqrt{\gamma k}\,t)}\,dk .$$

Stand at the place $x$ at the time $t$, both large. Which waves do you see? *Those for which the phase stands still*:
$$\frac d{dk}\bigl(kx - \sqrt{\gamma k}\,t\bigr) = x - \frac t2\sqrt{\frac\gamma k} = 0 , \qquad\text{so}\qquad \frac xt = \frac12\sqrt{\frac\gamma k} .$$
All others cancel each other. So waves of the kind $k$ are found at the place $x = vt$ with $v = \frac12\sqrt{\frac\gamma k}$. Long waves, with small $k$, are further out.

But the crest of a single wave moves with the speed $\frac\omega k = \sqrt{\frac\gamma k}$, *twice* as fast. So in a ring of waves crests are born at the back, run through to the front and die there. Look at the next pond. The speed at which the group moves is $\omega'(k)$, the *group velocity*, and it comes from a place of standstill.

::drills groups

## The move it allows

**To estimate an integral of a fast wave, solve one equation, $\varphi' = 0$.** Each solution gives a wave of its own, with the size $\sqrt{\frac{2\pi}{\lambda|\varphi''|}}$ and an eighth of a turn. Where there is no solution, there is almost nothing.

## The proof, line by line

Take a condition away, and say which line falls first.

::bench ana.asymptotics.stationary-phase

:::pause
Line 3 is the heart. Where does it use the factor $e^{-u^2}$, although there is none in the theorem?
+++
One splits $G(u) = G(0)e^{-u^2} + uH(u)$. The first part can be calculated exactly, as a bell with a complex width. The second has the factor $u$, and this is what one needs for integrating by parts at $0$. Any other function with the value $1$ at $0$ would do for the splitting, if one could calculate its integral.
:::

## What it does not say

- *Nothing about cut-off integrals.* If $g$ jumps at the end of an interval, the end gives a contribution of the size $\frac1\lambda$. This is as large as the error.
- *Nothing if $g(c) = 0$.* Then the integral is $O\bigl(\frac1\lambda\bigr)$, and that is all.
- *Nothing if $\varphi''(c) = 0$.* For $t^3$ the size is $\lambda^{-1/3}$, and for $t^4$ it is $\lambda^{-1/4}$.

::drills conditions

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write no-crest proof | A medium in which nothing comes apart
Let $\omega(k) = vk$ with a constant $v$. What does $\int g(k)\,e^{i(kx - \omega(k)t)}\,dk$ do in the course of time? Why does the theorem say nothing about large $t$ at $x = vt$?
+++ hint
Put all together that stands before $k$.
+++
It is $\int g(k)\,e^{ik(x - vt)}\,dk$, a function of $x - vt$ alone. The whole shape moves with the speed $v$ and is never changed. At $x = vt$ the phase is $0$ for all $k$. It stands still *everywhere*, so $\varphi'' = 0$, and nothing cancels. For sound in air this is nearly so. This is why one can understand a speaker at the other end of a hall.
:::

:::write spread proof | How the group grows thinner
Let $\omega''(k) \ne 0$ for all $k$, and let $\omega$ be infinitely often differentiable. Follow the waves of one kind $k_0$, that is, take $x = \omega'(k_0)\,t$, and suppose that $\omega'(k) \ne \omega'(k_0)$ for $k \ne k_0$. How does the size of $\int g(k)\,e^{i(kx - \omega(k)t)}\,dk$ fall with $t$? If the energy goes with the square of the size, why is this just right?
+++ hint
With $x = \omega'(k_0)t$ the phase is $t$ times a fixed function of $k$.
+++
The phase is $t\,\varphi(k)$ with $\varphi(k) = \omega'(k_0)k - \omega(k)$. Its only standstill is $k_0$, and $\varphi''(k_0) = -\omega''(k_0)$. So the size is about $|g(k_0)|\sqrt{\frac{2\pi}{t\,|\omega''(k_0)|}}$. Its square falls like $\frac1t$. The waves with $k$ between $k_0$ and $k_0 + h$ lie, at the time $t$, on a stretch of the length $t\,|\omega'(k_0 + h) - \omega'(k_0)|$, which grows like $t$. The same energy is spread over a length that grows like $t$.
:::

:::write next proof | Nothing at the standstill
Let $g(t) = t\,h(t)$ with $h$ infinitely often differentiable and $0$ outside a bounded interval. Show that $\int g\,e^{i\lambda t^2}\,dt$ is of the size $\lambda^{-3/2}$ at most, and find its leading part.
+++ hint
Integrate by parts once. What remains is an integral to which the theorem applies.
+++
$t\,e^{i\lambda t^2} = \frac1{2i\lambda}\bigl(e^{i\lambda t^2}\bigr)'$, so the integral is $-\frac1{2i\lambda}\int h'(t)\,e^{i\lambda t^2}\,dt$. By the theorem this is $-\frac1{2i\lambda}\Bigl(h'(0)\sqrt{\frac\pi\lambda}\,e^{i\pi/4} + O\bigl(\frac1\lambda\bigr)\Bigr)$. So the leading part is $\frac i2h'(0)\sqrt\pi\,e^{i\pi/4}\lambda^{-3/2}$. The next piece of information about $g$ appears one power further down.
:::

::problem x.ana.asymptotics.bessel
