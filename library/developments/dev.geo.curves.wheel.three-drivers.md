---
id: dev.geo.curves.wheel.three-drivers
title: Does the steering wheel know the road?
status: draft
commission: the reading "curvature-determine-curve" of the inquiry "curves" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.curves.wheel.three-drivers/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.ana.integral.fundamental-one.broken-milometer, dev.geo.motions.centre.impossible-brooch]
---

Three drivers start at the same place, in the same direction and with the same constant speed. All three sway with their steering wheels in the same rhythm. The first one steers as much to the left as to the right. The second one holds the wheel a little farther to the left all the time, and the third one still farther, so that this one never steers to the right at all.

Their records repeat again and again. Do their roads repeat too? *One of the three comes home, and the two others run away for ever.* To come home means here that after some length the place and the direction are as at the start and the record goes on as it did from the start, so that the whole road is driven again.

:::write guess line | Write your guess
Which of the three comes home? What stops the two others?
:::

::live geo-curves/own-drive

## What the wheel says

Let $\gamma(s)$ be the place after the length $s$. We write it as a complex number. The road is *parametrised by arc length*: the velocity $T(s) = \gamma'(s)$ has the length $1$, so it is only a direction. We suppose that $T$ has a continuous derivative.

:::pause
Why is $T'(s)$ always perpendicular to $T(s)$?
+++
$T\overline T = 1$. Differentiate: $T'\overline T + T\overline{T'} = 0$. So the real part of $T'\overline T$ is $0$, and this is the inner product of the vectors $T'$ and $T$. (It can be that $T' = 0$, as on a straight road.)
:::

So there is a real number $\kappa(s)$ with $T' = i\kappa T$. It is called the *curvature*. On a circle of radius $r$ that is run through to the left the direction has turned by the angle $\frac sr$ after the length $s$, so $T(s) = T(0)e^{is/r}$, $T' = \frac irT$ and $\kappa = \frac1r$. To the right it is $-\frac1r$. On a straight road it is $0$.

We take $\kappa$ as the record of the steering wheel. For a real car this is only nearly true: the curvature is about proportional to the angle of the front wheels as long as this angle is small.

::drills record

## Back from the record to the road

Now only the record $\kappa$ is given, a continuous function, and the start $p$ with the first direction $e^{i\theta_0}$.

:::pause
Let $\theta(s) = \theta_0 + \int_0^s\kappa(u)\,du$. Differentiate $T e^{-i\theta}$ for a road with this record. What does one learn about $T$?
+++
$(Te^{-i\theta})' = i\kappa Te^{-i\theta} - i\kappa Te^{-i\theta} = 0$. So $Te^{-i\theta}$ is constant, and at the start it is $1$. *So $T = e^{i\theta}$ all the time.* The direction is known.
:::

So $\theta$ is an angle of the direction, and $\kappa = \theta'$: the curvature says how fast the angle grows. One adds up the record and gets the angle. Then one adds up the directions and gets the road:

$$\begin{gathered}\theta(s) = \theta_0 + \int_0^s\kappa(u)\,du, \\ \gamma(s) = p + \int_0^s e^{i\theta(u)}\,du .\end{gathered}$$

There was no choice at any step. And the road that these formulas give has the record $\kappa$, [because area and slope are inverse to each other](/read/dev.ana.integral.fundamental-one.broken-milometer).

:::atom geo.curves.curvature | The record is enough
For every continuous record $\kappa$, every start and every first direction there is exactly one road, parametrised by arc length.
:::

*Two roads with the same record, the same start and the same first direction are one road.* This sentence looks like a mere addition to the formulas. We shall see that it does the whole work.

::drills back

## When the record repeats

The three records are $\cos s$, $\cos s + \frac13$ and $\cos s + 1$. All of them have the period $2\pi$. So one may think that all three roads repeat.

:::pause
Test this with the first driver, who begins at $0$ in the direction $1$. What is the angle $\theta(s)$? Does the road ever lead back?
+++
$\theta(s) = \sin s$, so it always lies between $-1$ and $1$. This is less than a right angle to both sides. So $\cos\theta(s) \ge \cos1 > 0$, and the driver goes to the right all the time. *This road never comes home.*
:::

But *something* repeats. In each period the wheel makes the same movements. So the same piece of road is built again, only from the place and the direction where the last piece ended. How can one say this exactly?

Let $L$ be a period of the record. Let $\alpha = \int_0^L\kappa$, the angle by which the direction turns in one period. Multiplying by $e^{i\alpha}$ turns the plane about $0$ by $\alpha$. So there is exactly one motion $M$ of the plane that turns all directions by $\alpha$ and carries $\gamma(0)$ to $\gamma(L)$:
$$M(z) = e^{i\alpha}\bigl(z - \gamma(0)\bigr) + \gamma(L) .$$
Look at the two roads $M(\gamma(s))$ and $\gamma(s + L)$. The first one is a moved copy of the whole road, and a motion that keeps left and right does not change the record. The second one is the same road, entered one period later.

:::pause
Compare the records, the starts and the first directions of these two roads. What follows?
+++
A turn multiplies $T$ and $T'$ by the same number, so $T' = i\kappa T$ stays true and the record does not change. So the records are $\kappa(s)$ and $\kappa(s + L)$, and they are equal. Both begin at $\gamma(L)$. The first directions are $e^{i\alpha}T(0)$ and $T(L)$, and these are equal, too. *So the two roads are one road:* $\gamma(s + L) = M(\gamma(s))$ for all $s$.
:::

Nothing had to be calculated. The road is the same piece again and again, and always the same motion carries it on.

:::figure drivers
The thick piece of each road is driven during one period of the record. The motion $M$ carries it to the next piece: a shift for the first driver, a turn by a third of a full turn for the second one, and a shift again for the third one.
:::

## Turn or shift

What a road with a repeating record does is now a question about one motion. We know [that such a motion is a turn about a point or a shift](/read/dev.geo.motions.centre.impossible-brooch).

:::pause
Let $\alpha$ be no multiple of $2\pi$. Which point does $M$ leave where it is? What does this say about the road?
+++
$M(z) = e^{i\alpha}z + b$ has the fixed point $z_0 = \frac{b}{1 - e^{i\alpha}}$, and $M$ is the turn about $z_0$ by $\alpha$. The distance of $\gamma(s)$ from $z_0$ is the same after each period. It is a continuous function, so in the first period it has a largest value, and this is its largest value for ever. *So the road is bounded.* It stays in a disc around $z_0$.
:::

For the second driver $\alpha = \frac{2\pi}3$. So $M^3$ is the turn by a full turn, and it moves nothing. After three periods this driver is home.

The third driver has $\alpha = 2\pi$. In each period this driver makes exactly one full turn. That sounds like coming home at once. But a motion that turns directions by $2\pi$ does not turn them at all. *So it is a shift, and it brings the road home only if it is the shift by $0$.*

:::pause
Here $\theta(s) = s + \sin s$. Show that the shift is not $0$. (Use $\cos(s + \sin s) = \cos s\cos(\sin s) - \sin s\sin(\sin s)$. One of the two integrals over a period can be seen at once.)
+++
The function $\cos s\cos(\sin s)$ is the derivative of $\sin(\sin s)$, so its integral over a period is $0$. And $\sin s\sin(\sin s)$ is never negative, because $\sin x$ has the same sign as $x$ for $|x| \le 1$. It is $0$ only at the multiples of $\pi$. So the first coordinate of the shift is negative. (A numerical calculation gives about $-2.76$.)
:::

So the third driver runs away, and backwards. In the drawing one sees a loop across each place where one piece ends and the next begins.

:::atom geo.roads.periodic | What a repeating record gives
Let the record have the period $L$ and let $\alpha = \int_0^L\kappa$.

If $\alpha$ is no multiple of $2\pi$, the road is bounded. If then $\frac\alpha{2\pi} = \frac mq$ with integers $m$ and $q > 0$, it is home after $q$ periods. If $\frac\alpha{2\pi}$ is irrational and $\kappa$ is not constant, it never comes home.

If $\alpha$ is a multiple of $2\pi$, the road is shifted by $\gamma(L) - \gamma(0)$ in each period. It comes home if this is $0$, and otherwise it is unbounded.
:::

That the road never comes home in the irrational case [needs one more thought](/atom/geo.roads.periodic.proof): two periods of a continuous record that is not constant have a common multiple.

The words "not constant" are needed. If the wheel stands still at $\kappa \ne 0$, the road is a circle and comes home, and one may take any number $L$ as a period of this record.

::drills repeat

:::write whole-proof proof | The same rhythm, the same motion
Let $\gamma\colon\mathbb R \to \mathbb C$ be parametrised by arc length, with a continuous curvature $\kappa$ that has the period $L$. Prove without looking back that there is a motion $M$ with $\gamma(s + L) = M(\gamma(s))$ for all $s \ge 0$, and that the road is bounded if $\int_0^L\kappa$ is no multiple of $2\pi$. You may use that the record, the start and the first direction determine a road.
+++ hint
Find two roads with the same record, the same start and the same first direction.
+++
Let $\alpha = \int_0^L\kappa$ and $M(z) = e^{i\alpha}(z - \gamma(0)) + \gamma(L)$. Both $s \mapsto M(\gamma(s))$ and $s \mapsto \gamma(s + L)$ are parametrised by arc length and begin at $\gamma(L)$. The direction of the first one is $e^{i\alpha}T(s)$. Its derivative is $i\kappa(s)e^{i\alpha}T(s)$, so its curvature is $\kappa(s)$. The second one has the curvature $\kappa(s + L) = \kappa(s)$. The first directions are $e^{i\alpha}T(0)$ and $T(L)$, and they are equal, because the angle has grown by $\alpha$. So the two roads are equal.

If $\alpha$ is no multiple of $2\pi$, then $e^{i\alpha} \ne 1$, so $M$ has a fixed point $z_0$. As $M$ keeps distances, $|\gamma(s + L) - z_0| = |M(\gamma(s)) - M(z_0)| = |\gamma(s) - z_0|$. So this distance has the period $L$. It is continuous, so it is bounded.
:::

:::recall guess
The second driver comes home, after three periods. The first one never turns by more than $1$ radian away from the first direction, and so it always gets on to the right. (Steering equally to both sides is not enough for this, as the last problem shows.) The third one turns around completely in each period, and so the small step that is left over is added up in the same direction again and again. This was your guess:
:::

## A road in space

A fly is not bound to a plane. Is one record enough for it, too?

Let $\gamma(s)$ be a way in space with $|\gamma'| = 1$. There the size of $T'$ still says how sharp the bend is, but "left" and "right" have lost their meaning. So one puts $\kappa = |T'| \ge 0$.

:::pause
A circle of radius $2$ has the curvature $\frac12$ everywhere. Compute the curvature of the screw line $(\cos t, \sin t, t)$. (Its speed is $\sqrt2$.)
+++
With $s = \sqrt2\,t$ the direction is $T = \frac1{\sqrt2}(-\sin t, \cos t, 1)$. Its derivative by $s$ is $\frac12(-\cos t, -\sin t, 0)$, and this has the length $\frac12$. *The same constant record, and one road comes home and the other one climbs for ever.*
:::

So the fly needs a second record. Let $\kappa$ be never $0$. Let $N$ be the unit vector in the direction of $T'$, and let $B$ be the unit vector perpendicular to $T$ and $N$ for which $T, N, B$ lie like the three axes. Then $B$ is perpendicular to the plane of the bend, and its change says how this plane turns:
$$T' = \kappa N, \quad B' = -\tau N .$$
The number $\tau$ is called the *torsion*. (Why is $B'$ a multiple of $N$? As $B$ has the length $1$, $B'$ is perpendicular to $B$. And from $\langle B, T\rangle = 0$ one gets $\langle B', T\rangle = -\langle B, \kappa N\rangle = 0$. So only the direction $N$ is left. We suppose that $N$ has a derivative.) For the circle $B$ is constant, so $\tau = 0$. For the screw line $N = (-\cos t, -\sin t, 0)$ and $B = \frac1{\sqrt2}(\sin t, -\cos t, 1)$. The derivative of $B$ by $s$ is $\frac12(\cos t, \sin t, 0) = -\frac12N$, so $\tau = \frac12$. Together the two records are enough again.

:::atom geo.curves.frenet | Two records in space
Curvature $\kappa > 0$ and torsion $\tau$ determine a curve in space, if the start and the first three directions are given: the direction $T$, the direction $N$ of the bend, and $T \times N$. For all such functions there is a curve, if $\kappa$ has a continuous derivative and $\tau$ is continuous.
:::

The proof is not another addition. Turns about different axes need not commute. It matters in which order they are done, so one cannot simply add up angles. One needs [a law of change that fixes the future](/read/dev.ana.contract.picard.one-future) for the three directions at once.

::drills space

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A statement of uniqueness is a tool. To show that two things are equal, show that both solve the same problem with the same start.
- If the cause repeats, the effect repeats up to a motion. Ask which motion.
- A full turn is no turn. What remains is a shift, and a small shift that is repeated leads as far as one likes.
- Before you use a theorem in one dimension more, ask which of its words still have a meaning there.
:::

## Problems

:::write five proof | Home after five periods
A driver has the record $\cos s + c$ with $0 < c < 1$. For which $c$ is the road closed? For which $c$ is the driver home after the length $10\pi$, but not after a shorter one?
+++ hint
The smallest period of the record is $2\pi$. How far does the direction turn in $b$ periods?
+++
Here $\alpha = 2\pi c$, and this is no multiple of $2\pi$. The record is not constant. So the road is closed exactly if $c$ is rational.

Let $c = \frac mq$ in lowest terms. After $q$ periods the driver is home. If the driver is home after some length, the record is as at the start, so this length is $2\pi b$ with a whole number $b \ge 1$. The direction has then turned by $2\pi bc$. So $bc$ is a whole number, and $q$ divides $b$. So the first time is $q$ periods, the length $2\pi q$. *This is $10\pi$ exactly for $q = 5$, that is, for $c = \frac15, \frac25, \frac35, \frac45$.*
:::

:::write mirror proof | Three changes of the record
A road $\gamma$ of length $L$ has the record $\kappa(s)$, $0 \le s \le L$. Which road has the record

(a) $-\kappa(s)$?

(b) $-\kappa(L - s)$?

(c) $\frac12\kappa\bigl(\frac s2\bigr)$ for $0 \le s \le 2L$?

Say it in words, and prove it.
+++ hint
Try each one first with a road that begins as a piece of a circle with the record $1$. Then the record falls evenly to $0$, and at last the road goes straight on.
+++
(a) The mirror image. For $\overline\gamma$ the direction is $\overline T$, and $\overline T{}' = \overline{i\kappa T} = -i\kappa\overline T$. So the curvature is $-\kappa$.

(b) The same road, driven backwards. For $\beta(s) = \gamma(L - s)$ the direction is $-T(L - s)$, and its derivative is $T'(L - s) = i\kappa(L - s)T(L - s)$. This is $i \cdot (-\kappa(L - s))$ times the direction. *A bend to the left becomes one to the right.*

(c) The road enlarged by the factor $2$. For $\beta(s) = 2\gamma\bigl(\frac s2\bigr)$ the direction is $T\bigl(\frac s2\bigr)$, of length $1$, and its derivative is $\frac12i\kappa\bigl(\frac s2\bigr)T\bigl(\frac s2\bigr)$.

By uniqueness every other road with one of these records is a moved copy of the one that we have named.
:::

:::write meander proof | The first driver can come home after all
A driver has the record $c\cos s$ with a number $c > 0$, and begins at $0$ in the direction $1$. The direction then has the angle $c\sin s$. (Roads of this kind have been used as a model for the bends of rivers.)

(a) Show that the shift of one period is the real number $4F(c)$ with $F(c) = \int_0^{\pi/2}\cos(c\sin s)\,ds$.

(b) Show that $F(1) > 0$ and $F(\pi) < 0$.

(c) Conclude that for some $c$ between $1$ and $\pi$ the road is closed, after one period, although the driver steers as much to the left as to the right.
+++ hint
In (b), for $c = \pi$, put $u = \sin s$. Compare the places $u$ and $1 - u$.
+++
(a) The shift is $\int_0^{2\pi}e^{ic\sin s}\,ds$. If one replaces $s$ by $s + \pi$, then $\sin s$ changes its sign. So the imaginary part $\int\sin(c\sin s)\,ds$ is $0$. In the real part the four quarters of the period give the same: $s \mapsto \pi - s$, $s \mapsto \pi + s$ and $s \mapsto 2\pi - s$ carry the first quarter to the three others without stretching, and they change $\sin s$ at most by its sign, so $\cos(c\sin s)$ stays the same.

(b) For $c = 1$ the function under the integral is at least $\cos1 > 0$. For $c = \pi$ put $u = \sin s$. Then $F(\pi) = \int_0^1\frac{\cos\pi u}{\sqrt{1 - u^2}}\,du$. (At $u = 1$ take it as a limit.) As $\cos\pi(1 - u) = -\cos\pi u$, we get
$$F(\pi) = \int_0^{1/2}\!\!\cos\pi u\,\bigl(g(u) - g(1 - u)\bigr)\,du$$
with $g(u) = \frac1{\sqrt{1 - u^2}}$. This function increases, so the bracket is negative for $u < \frac12$, and $\cos\pi u$ is positive there. So $F(\pi) < 0$.

(c) $F$ is continuous, because $|\cos(c\sin s) - \cos(c'\sin s)| \le |c - c'|$. So $F(c) = 0$ for some $c$ between $1$ and $\pi$. There the shift is $0$, and the road has the period $2\pi$. A numerical calculation gives such a value near $2.405$. In the drawing above hold the wheel at $\frac0{12}$ and try the strengths $2.40$ and $2.41$. *One sees almost a figure eight.*
:::
