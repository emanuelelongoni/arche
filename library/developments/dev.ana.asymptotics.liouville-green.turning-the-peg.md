---
id: dev.ana.asymptotics.liouville-green.turning-the-peg
title: What does a fast wave do in a medium that changes slowly?
status: draft
commission: the reading "fast-wave-slow-medium" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.liouville-green.turning-the-peg/checks/
mathematics: dev.ana.asymptotics.liouville-green.turning-the-peg/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A guitar string sounds. While it sounds, somebody turns the peg, slowly, until the tone has risen by an octave. Nobody plucks the string again. Let us neglect that the tone dies away.

:::write guess line
At the end, does the string swing as widely as before? Does it have the same energy as before, or more, or less?
:::

At the end the string swings less widely, by a factor near $\frac1{\sqrt2}$, and its energy is multiplied by a number near *two*. Both factors tend to these values if the same turning is done more and more slowly. In this limit it does not matter how the hand moved on the way: faster at the beginning or at the end, or with a rest in the middle, as long as it moved smoothly. How can so careless a hand give so exact a result?

## The equation

We look only at the simplest swing of an ideal string, in which all of it moves to the same side at a time. Then the deflection $u$ of its middle follows [the law of a spring](/read/dev.ana.rates.swing.the-shadow-of-a-wheel), but the stiffness changes with the time. Let the whole turning take the time from $0$ to $1$. Then
$$u'' + \lambda^2q(t)\,u = 0 .$$
Here $\lambda\sqrt{q(t)}$ is the frequency at the time $t$, in radians. The function $q$ says how the hand turns. Until we speak of jumps and of zeros, it is a fixed function on $[0, 1]$, positive and twice continuously differentiable, and it does not depend on $\lambda$. All solutions are real. The number $\lambda$ is large, since the string swings many times while the peg is turned. For an octave $\sqrt q$ rises from $1$ to $2$.

If $q$ is constant, we know the solutions: $B\cos(\lambda\sqrt q\,t + \theta)$.

:::pause energy
The energy, in a suitable unit, is $E = \frac12u'^2 + \frac12\lambda^2q\,u^2$, a part from the motion and a part from the tension. Differentiate it. Who does the work?
+++
$E' = u'(u'' + \lambda^2qu) + \frac12\lambda^2q'u^2 = \frac12\lambda^2q'u^2$. If $q$ is constant, the energy is constant. If the hand makes the string stiffer, $q' > 0$, it does work whenever the string is deflected, and the energy grows. Only at the moments with $u = 0$ the hand does no work. Nobody plucks, but somebody pulls.
:::

Now a rough calculation, for a string that is not at rest. During one swing $q$ hardly changes. If it did not change at all, half of the energy would be in the tension on the average over a swing: $\frac12\lambda^2qu^2$ would be $\frac E2$ on the average. This suggests that $E'$ is about $\frac{q'}q\cdot\frac E2$ on the average over a swing, and so, again on the average,
$$\frac{E'}E \approx \frac12\,\frac{q'}q , \qquad\text{so}\qquad \frac E{\sqrt q} \approx \text{constant} .$$
So one may expect that *energy divided by frequency changes little, compared with its value at the beginning*. The way of the hand has dropped out.

::live ana-large/peg

But is an average good enough, over very many swings? Small errors could add up. Let us look for the solution itself.

## A clock that runs unevenly

What should $u$ look like? A wave whose phase runs at the rate $\lambda\sqrt q$, and whose width changes slowly:
$$u(t) = a(t)\cos\bigl(\lambda S(t)\bigr) \qquad\text{with } S(t) = \int_0^t\sqrt{q(\tau)}\,d\tau .$$

:::write quarter proof | Which width?
Put this into the equation. Sort the terms by powers of $\lambda$. Which condition on $a$ makes the terms with $\lambda^2$ and with $\lambda$ vanish?
+++ hint
$S'^2 = q$. The terms with $\lambda$ are those with a sine.
+++
$$\begin{aligned}
u'' + \lambda^2qu = {}&\lambda^2a\,(q - S'^2)\cos(\lambda S) \\
&{} - \lambda\,(2a'S' + aS'')\sin(\lambda S) + a''\cos(\lambda S) .
\end{aligned}$$
The first term is $0$ by the choice of $S$. The second is $0$ if $2a'S' + aS'' = 0$. Multiplied by $a$ this says $(a^2S')' = 0$. So $a^2\sqrt q$ is constant, and $a$ is a constant times $q^{-1/4}$.
:::

Here is the power $-\frac14$. For the octave $q$ becomes four times as large, and the width is divided by $4^{1/4} = \sqrt2$.

What remains, $a''\cos(\lambda S)$, still swings with $\lambda$, but its size is at most $\max|a''|$, a bound without $\lambda$. The terms that cancel have the sizes $\lambda^2$ and $\lambda$. That is promising. But a small error in the equation is not yet a small error in the solution.

So let us do it exactly. We measure the time with the clock $s = S(t)$, which runs with the phase, and the deflection in the unit $p = q^{-1/4}$.

:::write clock proof | In the time of the clock
Let $u(t) = p(t)\,v(S(t))$ with $p = q^{-1/4}$, so that $S' = \frac1{p^2}$. Show that $u'' + \lambda^2qu = 0$ becomes
$$v'' + \lambda^2v + r\,v = 0 \qquad\text{with } r(S(t)) = p(t)^3p''(t) .$$
+++ hint
$u' = p'v + \frac1pv'$, with $v$ and $v'$ taken at $S(t)$. Two terms of $u''$ cancel.
+++
$u'' = p''v + p'\frac1{p^2}v' - \frac{p'}{p^2}v' + \frac1p\cdot\frac1{p^2}v'' = p''v + \frac1{p^3}v''$. And $\lambda^2qu = \lambda^2p^{-4}\,p\,v = \lambda^2p^{-3}v$. Multiply the equation by $p^3$. This gives $v'' + \lambda^2v + p^3p''v = 0$.
:::

This is wonderful. In the new time the stiffness is $\lambda^2 + r$. The large part $\lambda^2$ is *constant*, and the rest $r$ has nothing to do with $\lambda$. The string hardly notices that the peg is turned.

:::write near proof | Nothing adds up
Let $J = v'^2 + \lambda^2v^2$, twice the energy that a string with the constant stiffness $\lambda^2$ would have, with the $v$ of our string. Show that $|J'| \le \frac{|r|}\lambda J$. How much can $J$ change until the end, at most?
+++ hint
$J' = 2v'(v'' + \lambda^2v)$. And $2\lambda|v||v'| \le J$.
+++
$J' = 2v'(v'' + \lambda^2v) = -2r\,v\,v'$, and so $|J'| \le \frac{|r|}\lambda \cdot 2\lambda|v||v'| \le \frac{|r|}\lambda J$. Put $H(s) = \frac1\lambda\int_0^s|r|$. Then $Je^{-H}$ never rises and $Je^H$ never falls. So if $J$ were $0$ at one place, it would be $0$ after it, by the first, and before it, by the second. Hence if $u$ is not the function $0$, then $J > 0$ everywhere, and $|(\ln J)'| \le \frac{|r|}\lambda$. With $K = \int|r|\,ds$ over the whole time of the clock, $J$ changes at most by a factor between $e^{-K/\lambda}$ and $e^{K/\lambda}$. The number $K$ depends only on how the hand moves. For a large $\lambda$ both factors are near $1$.
:::

:::atom ana.asymptotics.liouville-green | The approximation of Liouville and Green
Let $q : [0, 1] \to (0, \infty)$ be twice continuously differentiable, and let $S(t) = \int_0^t\sqrt{q(\tau)}\,d\tau$. There are constants $C$ and $\Lambda$, which depend only on $q$, such that for every $\lambda \ge \Lambda$ and every real solution $u$ of $u'' + \lambda^2q(t)\,u = 0$ on $[0, 1]$ the following holds.

(a) There are $B \ge 0$ and $\theta$ with
$$\Bigl|u(t) - B\,q(t)^{-1/4}\cos\bigl(\lambda S(t) + \theta\bigr)\Bigr| \le \frac{CB}\lambda \quad\text{for } 0 \le t \le 1 .$$

(b) If $u$ is not the function $0$, the energy $E(t) = \frac12u'(t)^2 + \frac12\lambda^2q(t)u(t)^2$ satisfies
$$\Bigl|\frac{E(t)}{\sqrt{q(t)}}\Big/\frac{E(0)}{\sqrt{q(0)}} - 1\Bigr| \le \frac C\lambda \qquad\text{for all } t \in [0, 1] .$$
:::

:::recall guess
This was your guess about the string. Compare:
:::

Physicists call the method WKB, after three of them who used it in 1926 for electrons. Liouville and Green had it in 1837, [the one for heat and the other for waves in a canal][^canal].

[^canal]: A wave comes from the sea into a canal that slowly becomes narrower and less deep. Green found how its height grows.

::drills peg

## Where it matters that the hand is slow

[How slow is slow?][^swings] Let the frequency be $\lambda(1 + 3t^2 - 2t^3)$, so that the hand begins and ends softly. Count the swings by the clock: $N = \frac\lambda{2\pi}\int_0^1\sqrt q\,dt = \frac{3\lambda}{4\pi}$. (For a small $N$ the string itself need not be back after one such swing.) Here is the quotient of the energies, at the end and at the beginning, for all states of the string at the start except rest in the middle, [computed numerically][^extremes]:

| swings of the clock, $N$ | energy at the end : energy at the beginning |
|---|---|
| $\frac12$ | between $1.54$ and $2.60$ |
| $1$ | between $1.80$ and $2.22$ |
| $2$ | between $1.94$ and $2.06$ |
| $5$ | between $1.99$ and $2.01$ |

[^extremes]: Let $z = \bigl(u, \frac{u'}\lambda\bigr)$. Then $z' = \lambda(z_2, -qz_1)$, and as $1 \le q \le 4$, this speed is at most $4\lambda|z|$ and has the Lipschitz constant $4\lambda$. So by [the theorem of Picard and Lindelöf](/atom/ana.contract.picard), on the ball with the radius $\max(1, |z_0|)$ round a state $z_0$, there is exactly one solution for a time $\frac1{8\lambda}$, and then for the next one, and so on up to the time $1$. The equation is linear. So $z(1) = Fz(0)$ with a matrix $F$, whose columns are the states at the end for the starts $(1, 0)$ and $(0, 1)$. With $D = \operatorname{diag}(4, 1)$ the quotient is $\frac{z(0)^{\mathsf T}F^{\mathsf T}DF\,z(0)}{|z(0)|^2}$. This is a weighted average of the two eigenvalues of $F^{\mathsf T}DF$, and they are its smallest and its largest value. The numbers in the table are rounded outwards.

[^swings]: ![octave]
  The string while its frequency is doubled, during twelve swings of the clock. The thin curves are $\pm q^{-1/4}$.

Another smooth motion of the hand gives other numbers, but they close in on $2$ as well, if this motion is kept and only $\lambda$ grows. How many swings are enough depends on the whole motion. It is not only the fastest part that counts: many small changes can add up if they come again and again at the same moment of the swing. A string makes some hundred swings per second. So a hand that turns evenly for a second is slow.

:::pause jerk
Now the frequency is doubled *at once*, so that $q$ jumps from $1$ to $4$. Position and speed cannot jump. What happens to the energy if this occurs just as the string passes through the middle? And if it occurs at the end of a swing, when the string stands still for a moment?
+++
In the middle $u = 0$, all the energy is motion, and it stays the same. The quotient is $1$. At the end of a swing all the energy is $\frac12\lambda^2q\,u^2$, and it becomes four times as large. So any quotient between $1$ and $4$ is possible, and the moment decides. With a smooth turning the moment matters less and less, the slower it is, and the quotient tends to $2$.
:::

There is a second limit. The formula contains $q^{-1/4}$, and this explodes where $q = 0$. There the clock stands still. If $q$ also changes its sign there, the swinging ends. This happens, with $q$ passing through $0$ at a slope that is not $0$, [at the border between light and dark](/read/dev.ana.asymptotics.airy.inside-the-rainbow), and there Airy's function has to help.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Take a fast wave, not $0$, in a fixed smooth medium. From the beginning to a later time its energy is multiplied by nearly the same factor as its frequency, and its width by nearly the same factor as $q^{-1/4}$. These factors are wrong by at most a constant times $\frac1\lambda$.
- One finds this by letting the largest terms cancel, first those with $\lambda^2$, then those with $\lambda$.
- One proves it with a clock that runs with the phase. In its time the stiffness is constant, up to a term without $\lambda$.
- It can fail for a sudden change, and the formula makes no sense where $q = 0$.
:::

## Problems

:::write exact proof | When it is exact
For which functions $q$ is there no error at all, so that every $B\,q^{-1/4}\cos(\lambda S + \theta)$ is a solution, for every $\lambda$?
+++ hint
When is $r = p^3p''$ the function $0$?
+++
This is so exactly if $v'' + \lambda^2v = 0$ has the same solutions as the equation for $v$, which means $rv = 0$ for all solutions $v$, that is $r = 0$. As $p > 0$, this says $p'' = 0$, so $p(t) = \alpha t + \beta$ and $q(t) = \frac1{(\alpha t + \beta)^4}$, with $\alpha t + \beta > 0$ on $[0, 1]$.
:::

:::write airy proof | Airy's stripes from the clock
The function $w(X) = \operatorname{Ai}(-X)$ satisfies $w'' + Xw = 0$. Take $q(X) = X$ and $\lambda = 1$. What do the clock and the width become, and what does this explain? What is $r$? Why may one hope for a good approximation for large $X$, although $\lambda = 1$?
+++ hint
$p = X^{-1/4}$. Express $r = p^3p''$ through $X$, and compare it with $1$.
+++
$S(X) = \frac23X^{3/2}$ and $q^{-1/4} = X^{-1/4}$. So the approximation is $B\,X^{-1/4}\cos\bigl(\frac23X^{3/2} + \theta\bigr)$, as we had found by adding two waves. Only $B$ and $\theta$ the clock does not know. We have $p'' = \frac5{16}X^{-9/4}$, and $r = \frac5{16}X^{-3}$. In the time $s = S(X)$ this is a constant times $\frac1{s^2}$, whose integral from $s_0$ to infinity is as small as one likes for large $s_0$. So from there on hardly any error is added, for all time. Here the distance from the border plays the part of the large number.
:::

:::write shadowside proof | Behind the border
For $u'' = \lambda^2q\,u$ with $q > 0$ there is no swinging. Try $u = a(t)\,e^{\lambda S(t)}$ and $u = a(t)\,e^{-\lambda S(t)}$ with $S' = \sqrt q$. Which $a$ makes the terms with $\lambda^2$ and $\lambda$ vanish? Compare with $\operatorname{Ai}(x)$ for $x > 0$.
+++ hint
It is the same calculation as for the swinging string, with $e^{\pm\lambda S}$ for the cosine.
+++
For $u = ae^{\pm\lambda S}$ we get $u'' - \lambda^2qu = \bigl(\lambda^2a(S'^2 - q) \pm \lambda(2a'S' + aS'') + a''\bigr)e^{\pm\lambda S}$. Again $(a^2S')' = 0$, so $a = \text{constant} \cdot q^{-1/4}$. For $q(x) = x$ and $\lambda = 1$ this gives $x^{-1/4}e^{\pm\frac23x^{3/2}}$. These are not exact solutions: a rest $\frac5{16x^2}$ times the function is left in the equation. But they show the leading shape for large $x$. With the minus sign it is that of Airy's function, $\operatorname{Ai}(x) \sim \frac1{2\sqrt\pi}x^{-1/4}e^{-\frac23x^{3/2}}$, and with the plus sign one expects that of a growing solution. This suggests why the power $\frac14$ stands on both sides of the border.
:::
