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

At the end the string swings less widely, by the factor $\frac1{\sqrt2}$, and it has *twice* the energy, up to an error that is the smaller, the slower the hand. It does not matter how the hand moved on the way: fast at the beginning or at the end, or with a rest in the middle. How can so careless a hand give so exact a result?

## The equation

The deflection $u$ of the string at its middle follows [the law of a spring](/read/dev.ana.rates.swing.the-shadow-of-a-wheel), but the stiffness changes with the time. Let the whole turning take the time from $0$ to $1$. Then
$$u'' + \lambda^2q(t)\,u = 0 .$$
Here $\lambda\sqrt{q(t)}$ is the frequency at the time $t$, in radians. The function $q > 0$ says how the hand turns. The number $\lambda$ is large, since the string swings many times while the peg is turned. For an octave $\sqrt q$ rises from $1$ to $2$.

If $q$ is constant, we know the solutions: $B\cos(\lambda\sqrt q\,t + \theta)$.

:::pause energy
The energy is $E = \frac12u'^2 + \frac12\lambda^2q\,u^2$, a part from the motion and a part from the tension. Differentiate it. Who does the work?
+++
$E' = u'(u'' + \lambda^2qu) + \frac12\lambda^2q'u^2 = \frac12\lambda^2q'u^2$. If $q$ is constant, the energy is constant. If the hand makes the string stiffer, $q' > 0$, it does work against a string that is stretched just then, and the energy grows. Nobody plucks, but somebody pulls.
:::

Now a rough calculation. During one swing $q$ hardly changes. On the average over a swing half of the energy is in the tension: $\frac12\lambda^2qu^2$ is $\frac E2$ on the average. So $E'$ is on the average $\frac{q'}q\cdot\frac E2$, and this means
$$\frac{E'}E \approx \frac12\,\frac{q'}q , \qquad\text{so}\qquad \frac E{\sqrt q} \approx \text{constant} .$$
*Energy divided by frequency stays the same.* The way of the hand has dropped out.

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

What remains, $a''\cos(\lambda S)$, does not contain $\lambda$ any more, while the terms that cancel have the sizes $\lambda^2$ and $\lambda$. That is promising. But a small error in the equation is not yet a small error in the solution.

So let us do it exactly. We measure the time with the clock $s = S(t)$, which runs with the phase, and the deflection in the unit $p = q^{-1/4}$.

:::write clock proof | In the time of the clock
Let $u(t) = p(t)\,v(S(t))$ with $p = q^{-1/4}$, so that $S' = \frac1{p^2}$. Show that $u'' + \lambda^2qu = 0$ becomes
$$v'' + \lambda^2v + r\,v = 0 \qquad\text{with } r(S(t)) = p(t)^3p''(t) .$$
+++ hint
$u' = p'v + \frac1pv'$, with $v$ and $v'$ taken at $S(t)$. Two terms of $u''$ cancel.
+++
$u'' = p''v + p'\frac1{p^2}v' - \frac{p'}{p^2}v' + \frac1p\cdot\frac1{p^2}v'' = p''v + \frac1{p^3}v''$. And $\lambda^2qu = \lambda^2p^{-4}\,p\,v = \lambda^2p^{-3}v$. Multiply the equation by $p^3$. This gives $v'' + \lambda^2v + p^3p''v = 0$.
:::

This is wonderful. In the new time the stiffness is *constant*, up to the term $r$, which has nothing to do with $\lambda$. The string does not notice that the peg is turned.

:::write near proof | Nothing adds up
Let $J = v'^2 + \lambda^2v^2$, twice the energy in the time of the clock. Show that $|J'| \le \frac{|r|}\lambda J$. How much can $J$ change until the end, at most?
+++ hint
$J' = 2v'(v'' + \lambda^2v)$. And $2\lambda|v||v'| \le J$.
+++
$J' = 2v'(v'' + \lambda^2v) = -2r\,v\,v'$, and so $|J'| \le \frac{|r|}\lambda \cdot 2\lambda|v||v'| \le \frac{|r|}\lambda J$. If $u$ is not the function $0$, then $J > 0$ everywhere, and $|(\ln J)'| \le \frac{|r|}\lambda$. With $K = \int|r|\,ds$ over the whole time of the clock, $J$ changes at most by a factor between $e^{-K/\lambda}$ and $e^{K/\lambda}$. The number $K$ depends only on how the hand moves. For a large $\lambda$ both factors are near $1$.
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

[How slow is slow?][^swings] Let the frequency be $\lambda(1 + 3t^2 - 2t^3)$, so that the hand begins and ends softly, and let the string make $N$ swings on the way. One can compute the quotient of the energies, at the end and at the beginning, for all positions of the string at the start:

| swings during the turning | energy at the end : energy at the beginning |
|---|---|
| $\frac12$ | between $1.54$ and $2.60$ |
| $1$ | between $1.80$ and $2.22$ |
| $2$ | between $1.94$ and $2.06$ |
| $5$ | between $1.99$ and $2.01$ |

[^swings]: ![octave]
  Twelve swings of the string while its frequency is doubled. The thin curves are $\pm q^{-1/4}$.

Another smooth motion of the hand gives other numbers, but they close in on $2$ in the same way. A string makes some hundred swings per second. So a hand is always slow.

:::pause jerk
Now the frequency is doubled *at once*, so that $q$ jumps from $1$ to $4$. Position and speed cannot jump. What happens to the energy if this occurs just as the string passes through the middle? And if it occurs at the end of a swing, when the string stands still for a moment?
+++
In the middle $u = 0$, all the energy is motion, and it stays the same. The quotient is $1$. At the end of a swing all the energy is $\frac12\lambda^2q\,u^2$, and it becomes four times as large. So any quotient between $1$ and $4$ is possible, and the moment decides. The slow hand gives $2$, always.
:::

There is a second limit. The formula contains $q^{-1/4}$, and this explodes where $q = 0$. There the swinging ends, and the clock stands still. This happens [at the border between light and dark](/read/dev.ana.asymptotics.airy.inside-the-rainbow), and there Airy's function has to help.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A fast wave in a slowly changing medium keeps the quotient of energy and frequency. Its width goes like $q^{-1/4}$.
- One finds this by letting the largest terms cancel, first those with $\lambda^2$, then those with $\lambda$.
- One proves it with a clock that runs with the phase. In its time the stiffness is constant, up to a term without $\lambda$.
- It fails for a sudden change, and where $q = 0$.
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
For $u = ae^{\pm\lambda S}$ we get $u'' - \lambda^2qu = \bigl(\lambda^2a(S'^2 - q) \pm \lambda(2a'S' + aS'') + a''\bigr)e^{\pm\lambda S}$. Again $(a^2S')' = 0$, so $a = \text{constant} \cdot q^{-1/4}$. For $q(x) = x$ and $\lambda = 1$ this gives $x^{-1/4}e^{\pm\frac23x^{3/2}}$. With the minus sign it is the shadow of Airy's function, with the plus sign the growing solution. This explains why the power $\frac14$ stands on both sides of the border.
:::
