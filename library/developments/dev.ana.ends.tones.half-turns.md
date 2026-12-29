---
id: dev.ana.ends.tones.half-turns
title: Which tones does an uneven string have?
status: draft
commission: the reading "which-tones" of the inquiry "two-ends" in docs/proposals/levels
checks: dev.ana.ends.tones.half-turns/checks/
mathematics: dev.ana.ends.tones.half-turns/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Shake a long rope at one end, slowly at first and then faster. For most rhythms nothing much happens. At one rhythm it swings in one large belly. Then, clearly faster, in two bellies with a still point between them. Then in three.

On a string that is the same everywhere these rhythms are as $1$ to $2$ to $3$. Now take the [rope in the stairwell](/read/dev.ana.ends.green.here-and-there), which is pulled eight times as strongly at the top as at the bottom. Its rhythms are as $1$ to $2.019$ to $3.034$. These numbers are not simple any more. And yet the bellies are still counted $1, 2, 3$.

:::write guess line
Why is there no rhythm with two and a half bellies, and none that is left out? Say what you would try to follow from one end of the rope to the other.
:::

## Shooting

If the rope swings as $u(x)\cos\omega t$, each piece is accelerated by $-\omega^2u$. The force on it is $(pu')'$, and its mass is $w(x)$ for each piece of length. So

$$-(pu')' = \lambda wu , \qquad \lambda = \omega^2 , \qquad u(0) = u(1) = 0 .$$

A number $\lambda$ for which some $u \ne 0$ does this is called an **eigenvalue**, here also a **tone**. In general there is only $u = 0$.

How does one find the tones? Forget the right end for a moment. Start on the left with $u = 0$ and $pu' = 1$, choose any $\lambda$, and let the equation run. Then look how it arrives.

:::pause
Do it for the even string, $p = w = 1$. For which $\lambda > 0$ does the shot hit $u(1) = 0$? How many zeros has it on the way?
+++
The shot is $u(x) = \frac{\sin\sqrt\lambda\,x}{\sqrt\lambda}$. It is $0$ at $1$ exactly if $\sqrt\lambda = n\pi$ with $n = 1, 2, 3, \ldots$ So $\lambda_n = n^2\pi^2$, and $\omega_n = n\pi$. Between the ends the zeros are $\frac1n, \frac2n, \ldots, \frac{n - 1}n$. There are $n - 1$ of them.
:::

Here one sees everything, because one knows the sine. For the rope with $p = \frac17 + x$ and $w = 1$ there is no such friend. But a computer can shoot. Turn $\lambda$, and watch the upper picture first.

::live ana-ends/shoot

## A comparison that says too little

The rope is pulled more strongly than an even string with the pull $\frac17$, and less strongly than one with the pull $\frac87$. More pull makes higher tones; you can prove this at the end. An even string with the pull $k$ has the tones $kn^2\pi^2$.

:::pause
What does this say about $\lambda_1$ and $\lambda_2$ of the rope? Is it enough to see that there is exactly one tone with one belly?
+++
$\frac17\pi^2 \approx 1.41$ and $\frac87\pi^2 \approx 11.28$, so $1.41 < \lambda_1 < 11.28$. In the same way $5.64 < \lambda_2 < 45.12$. The [two ranges overlap][^compare]. In this way one cannot tell the tones apart, and one learns nothing about their number.
:::

[^compare]: ![compare]
  What the comparison leaves open for the first three tones, and where they are.

We need a quantity that knows how far the shot has come. The height $u(1)$ at the right end is no such quantity: when $\lambda$ grows, it goes up and down.

## Follow the angle

The shot is described at each place $x$ by two numbers, $p\,u'$ and $u$. Draw them as a point in the plane, $pu'$ to the right and $u$ upwards. The two are never $0$ together, for then the shot would be $0$ everywhere. So [the point goes round the origin][^angle], and it has an angle $\theta(x)$:

$$pu' = r\cos\theta , \qquad u = r\sin\theta , \qquad \theta(0) = 0 .$$

[^angle]: ![angle]
  The shot for the third tone of the rope. It crosses the horizontal axis whenever the rope crosses the middle.

A zero of $u$ is a place where $\theta$ is a multiple of $\pi$. The right end is hit exactly if $\theta(1)$ is a multiple of $\pi$. The number of half turns counts the bellies.

:::pause
Find an equation for $\theta$ alone. (Use $r^2\theta' = pu' \cdot u' - u \cdot (pu')'$.)
+++
We have $u' = \frac{r\cos\theta}p$ and $(pu')' = -\lambda wu = -\lambda w\,r\sin\theta$. So
$$\theta' = \frac{\cos^2\theta}p + \lambda w\sin^2\theta .$$
The length $r$ has dropped out.
:::

::drills angle

## Two facts about the angle

*The first fact: the angle passes a multiple of $\pi$ only upwards.* There the sine is $0$, so $\theta' = \frac1p > 0$. The point crosses the horizontal axis always in the same direction. A half turn that has been made is never undone. So the number of zeros of the shot in $(0, 1)$ is the number of multiples $\pi, 2\pi, \ldots$ that lie below $\theta(1)$.

*The second fact: if $\lambda$ grows, $\theta(1)$ grows.* This is plausible, since $\lambda$ stands in the equation with a factor that is not negative. But it is not obvious: the larger $\lambda$ also leads to other places in the plane, and there the point may turn more slowly.

:::pause
Let $\lambda < \mu$, and let $\delta(x)$ be the angle for $\mu$ minus the angle for $\lambda$. Then $\delta(0) = 0$. Show that $\delta' = m\,\delta + (\mu - \lambda)\,w\sin^2\theta_\mu$ with a continuous function $m$. Why does $\delta(1) > 0$ follow?
+++
Let $F(\theta) = \frac{\cos^2\theta}p + \lambda w\sin^2\theta$, for fixed $x$. Then $\theta_\mu' = F(\theta_\mu) + (\mu - \lambda)w\sin^2\theta_\mu$ and $\theta_\lambda' = F(\theta_\lambda)$. The difference $F(\theta_\mu) - F(\theta_\lambda)$ is $\delta$ times the mean of $F'$ between the two angles, and this mean $m(x)$ is continuous in $x$.

Now multiply by $e^{-M}$ with $M(x) = \int_0^xm$. Then
$$\bigl(e^{-M}\delta\bigr)' = e^{-M}(\mu - \lambda)\,w\sin^2\theta_\mu \ge 0 .$$
The right side is $0$ only at single points, since the zeros of the shot are isolated. So $e^{-M}\delta$ grows from $0$ to a positive number.
:::

So $\theta(1, \lambda)$ is a quantity of the kind that we were looking for. Look at the lower picture of the tool again. The curve of the angle rises everywhere at once when $\lambda$ grows.

## Each half turn once

Now we only have to collect.

:::pause
What is $\theta(1)$ for $\lambda = 0$? What happens to $\theta(1)$ for $\lambda \to \infty$? (For the second question compare with an even string with the pull $p_+ = \max p$ and the weight $w_- = \min w$.)
+++
For $\lambda = 0$ we have $pu' = 1$ all the time, and $u$ grows. So $0 < \theta(1) < \frac\pi2$.

For large $\lambda$ we have $\theta' \ge \frac{\cos^2\theta}{p_+} + \lambda w_-\sin^2\theta$. An even string with these numbers makes a half turn on each piece of the length $\pi\sqrt{\frac{p_+}{\lambda w_-}}$. Our angle needs at most this length for each half turn. For $\lambda \to \infty$ this length tends to $0$, and so $\theta(1) \to \infty$.
:::

So $\theta(1, \lambda)$ starts below $\pi$, grows without a pause, changes continuously with $\lambda$, and has no bound. It takes each of the values $\pi, 2\pi, 3\pi, \ldots$ exactly once. The value $n\pi$ is taken at $\lambda_n$, and there the shot has made $n - 1$ half turns before the end. For $\lambda < 0$ there is no tone, since the shot only rises.

This is why the bellies are counted $1, 2, 3$, and why none is left out.

:::atom ana.ends.tones | The tones and their still points
Let $p, w > 0$, let $p'$, $q$ and $w$ be continuous on $[a, b]$, and let there be a condition $\alpha u + \beta u' = 0$ at each end, with real numbers that are not both $0$. The eigenvalues of $-(pu')' + qu = \lambda wu$ are real and form a sequence $\lambda_1 < \lambda_2 < \cdots$ with $\lambda_n \to \infty$. For $\lambda_n$ there is only one function $u_n$, up to factors, and it has exactly $n - 1$ zeros between the ends. For $n \ne m$ we have $\int_a^bw\,u_nu_m\,dx = 0$.
:::

Sturm published this in the 1830s. He did not have a computer to shoot with, and could not write down the solutions. He asked what one can know about them without having them.

::drills ends

## Far up it is nearly even

The three tones of the rope are $\lambda_1 = 5.035$, $\lambda_2 = 20.52$ and $\lambda_3 = 46.35$. Here are the angular speeds, divided by the number:

| $n$ | $1$ | $2$ | $3$ | $4$ |
| --- | --- | --- | --- | --- |
| $\sqrt{\lambda_n}/n$ | $2.244$ | $2.265$ | $2.269$ | $2.271$ |

They seem to settle. A short wave travels at the place $x$ with the speed $\sqrt{p/w}$. So it needs the time

$$\tau = \int_a^b\sqrt{\frac wp}\,dx$$

from one end to the other.

:::pause
Calculate $\tau$ for the rope, and then $\frac\pi\tau$.
+++
$\tau = \int_0^1\frac{dx}{\sqrt{1/7 + x}} = 2\left(\sqrt{\tfrac87} - \sqrt{\tfrac17}\right) \approx 1.3822$, and $\frac\pi\tau \approx 2.273$.
:::

:::atom ana.ends.far-tones | Only the time of travel counts
$\displaystyle\frac{\sqrt{\lambda_n}}n \to \frac\pi\tau$ for $n \to \infty$. The function $q$ and the conditions at the ends do not matter for the limit.
:::

A high tone has many short waves. On each short piece the rope is nearly even, and there the angle makes nearly $\frac1\pi\sqrt{\lambda w/p}$ half turns for each piece of length. Add up over the pieces.

::drills time

## Where it ends

The theorem speaks of an interval with one condition at *each* end. Both parts matter.

Take a ring instead of a string: the two ends are joined, $u(0) = u(1)$ and $u'(0) = u'(1)$. Then for $-u'' = 4\pi^2u$ there are two different shapes, $\sin2\pi x$ and $\cos2\pi x$. The conditions join the ends, and the shot from the left does not know with which slope to begin.

And take a square drum with the side $\pi$. The shape $\sin x\sin3y$ [falls into three pieces][^drum], and its tone is $1^2 + 3^2 = 10$. The tones of the drum are $j^2 + k^2$ with $j, k \ge 1$: $2, 5, 5, 8, 10, 10, \ldots$ So this is the fifth or the sixth tone, not the third. In the plane there is no angle to follow from one end to the other.

[^drum]: ![drum]
  $\sin x\sin3y$ on the square. The two still lines make three pieces.

:::recall guess
This was your guess about the bellies.
:::

:::write whole-proof proof | Exactly n − 1 still points, with nothing in front of you
Let $p, w$ be positive on $[0, 1]$, $p$ with a continuous derivative and $w$ continuous. For $\lambda \ge 0$ let $u$ be the solution of $-(pu')' = \lambda wu$ with $u(0) = 0$, $(pu')(0) = 1$. You may use that the pair $(pu', u)$ has an angle $\theta(x, \lambda)$ that depends continuously on both variables, with $\theta(0, \lambda) = 0$, and that $\theta(1, \lambda) \to \infty$ for $\lambda \to \infty$. Show that for each $n \ge 1$ there is exactly one $\lambda \ge 0$ for which $u(1) = 0$ and $u$ has exactly $n - 1$ zeros in $(0, 1)$, and that there are no other $\lambda \ge 0$ with $u(1) = 0$.
+++ hint
Derive the equation for $\theta$. What happens at multiples of $\pi$? What happens to $\theta(1, \lambda)$ if $\lambda$ grows, and where does it begin?
+++
With $pu' = r\cos\theta$ and $u = r\sin\theta$ we have $r^2\theta' = pu'u' - u(pu')'$, so
$$\theta' = \frac{\cos^2\theta}p + \lambda w\sin^2\theta .$$

*Zeros.* Where $\theta = k\pi$, $\theta' = \frac1p > 0$. So $\theta$ takes each value $k\pi$ at most once, and from then on it is larger. As it starts at $0$ with a positive slope, it is positive for $x > 0$. So the zeros of $u$ in $(0, 1)$ are the places where $\theta$ is $\pi, 2\pi, \ldots$, and those $k\pi$ with $k \ge 1$ are taken in $(0, 1)$ that are less than $\theta(1, \lambda)$. In particular the zeros are isolated.

*Growth.* Let $\lambda < \mu$ and $\delta = \theta(\cdot, \mu) - \theta(\cdot, \lambda)$. For fixed $x$ the function $F(\theta) = \frac{\cos^2\theta}p + \lambda w\sin^2\theta$ has a continuous derivative. So $\delta' = m\delta + (\mu - \lambda)w\sin^2\theta(x, \mu)$ with $m(x) = \int_0^1F'\bigl(\theta(x, \lambda) + t\,\delta(x)\bigr)\,dt$, a continuous function. With $M = \int_0^xm$ we get $(e^{-M}\delta)' = e^{-M}(\mu - \lambda)w\sin^2\theta(x, \mu)$. This is at least $0$, and it is $0$ only at isolated points. As $\delta(0) = 0$, we have $\delta(1) > 0$.

*Beginning.* For $\lambda = 0$ we have $pu' = 1$ and $u > 0$ on $(0, 1]$, so $0 < \theta(1, 0) < \pi$.

So $\lambda \mapsto \theta(1, \lambda)$ is continuous and strictly increasing on $[0, \infty)$, begins below $\pi$ and has no bound. It takes the value $n\pi$ at exactly one $\lambda_n$, for each $n \ge 1$. We have $u(1) = 0$ exactly if $\theta(1, \lambda)$ is a multiple of $\pi$, so exactly for these $\lambda_n$. For $\lambda_n$ the zeros in $(0, 1)$ belong to $\pi, \ldots, (n - 1)\pi$, so there are $n - 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find the tones, shoot from one end with any $\lambda$, and see how the shot arrives at the other.
- Do not look at the height there, look at the angle of $(pu', u)$. It crosses multiples of $\pi$ only upwards, and it grows with $\lambda$.
- So each number of half turns occurs exactly once: the $n$-th tone has $n - 1$ still points and one shape.
- High tones only know the time that a short wave needs from end to end: $\sqrt{\lambda_n} \approx \frac{n\pi}\tau$.
- For joined ends and for drums this counting fails.
:::

## Problems

:::write perpendicular proof | Shapes that share nothing
Let $u$ and $v$ be real shapes for two different tones $\lambda \ne \mu$ of $-(pu')' = \lambda wu$ with held ends. Show that $\int_0^1w\,uv\,dx = 0$. Why does it follow again that at most one tone has a shape without a zero between the ends?
+++ hint
Use $W = p\,(uv' - u'v)$.
+++
We have $W' = u(pv')' - v(pu')' = -\mu wuv + \lambda wuv = (\lambda - \mu)\,w\,uv$. As $u$ and $v$ are $0$ at both ends, $W(0) = W(1) = 0$. So $(\lambda - \mu)\int_0^1wuv = 0$, and the integral is $0$.

If $u$ and $v$ had no zero in $(0, 1)$, the product $uv$ would have one sign there. As $w > 0$, the integral would not be $0$.
:::

:::write between proof | The next tone has a zero in between
Let $u$ be a real shape for the tone $\lambda$ and $v$ one for the tone $\mu > \lambda$, with held ends. Let $c < d$ be two neighbouring zeros of $u$ in $[0, 1]$. Show that $v$ has a zero in $(c, d)$.
+++ hint
Suppose not. You may take both functions positive in $(c, d)$. Compare the values of $W = p\,(uv' - u'v)$ at $c$ and at $d$.
+++
Suppose that $v$ has no zero in $(c, d)$. Changing signs, we may assume $u > 0$ and $v > 0$ there. Then $W' = (\lambda - \mu)wuv < 0$ in $(c, d)$, so $W(d) < W(c)$.

At $c$ we have $u(c) = 0$ and $u'(c) \ge 0$, so $W(c) = -p(c)u'(c)v(c) \le 0$. At $d$ we have $u(d) = 0$ and $u'(d) \le 0$, so $W(d) = -p(d)u'(d)v(d) \ge 0$. So $W(d) \ge W(c)$, a contradiction.
:::

:::write stronger proof | More pull, higher tones
Let $0 < p \le P$ on $[0, 1]$, both with a continuous derivative, and let $w > 0$ be continuous. Let $\lambda_n$ be the tones for $p$ and $\Lambda_n$ those for $P$, with the same $w$ and held ends. Show that $\lambda_n \le \Lambda_n$ for all $n$.
+++ hint
Take the same $\lambda > 0$ for both and compare the two angles at the right end.
+++
For one $\lambda > 0$ let $\theta$ be the angle for $p$ and $\Theta$ the angle for $P$. Let $\delta = \theta - \Theta$, so $\delta(0) = 0$. With $F(\theta) = \frac{\cos^2\theta}p + \lambda w\sin^2\theta$ we have $\theta' = F(\theta)$ and $\Theta' = F(\Theta) - \left(\frac1p - \frac1P\right)\cos^2\Theta$. So
$$\delta' = m\,\delta + \left(\frac1p - \frac1P\right)\cos^2\Theta$$
with a continuous $m$. As before $e^{-M}\delta$ does not decrease, so $\delta(1) \ge 0$. More pull means a smaller angle.

Take $\lambda = \Lambda_n$. Then $\theta(1, \Lambda_n) \ge \Theta(1, \Lambda_n) = n\pi = \theta(1, \lambda_n)$. As $\theta(1, \cdot)$ is strictly increasing, $\Lambda_n \ge \lambda_n$.
:::
