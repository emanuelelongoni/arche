---
id: dev.nt.oscillation.littlewood.no-table
title: Why would no table have shown it?
status: draft
commission: docs/commissions/primes-on-trust/README.md
mathematics: dev.nt.oscillation.littlewood.no-table/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Count the primes up to $x$, and compare the number $\pi(x)$ with the smooth guess

$$\operatorname{li}(x) = \int_0^x \frac{du}{\ln u} .$$

| $x$ | $\pi(x)$ | $\operatorname{li}(x)$ |
|---|---|---|
| $10^3$ | $168$ | $177.6$ |
| $10^5$ | $9592$ | $9629.8$ |
| $10^7$ | $664579$ | $664918.4$ |

The guess is good, and it is always a little too large. Jan Büthe showed in 2018, with a long calculation, that $\pi(x) < \operatorname{li}(x)$ for all $x$ from $2$ to $10^{19}$. There is no exception among ten million million million numbers.

And yet the primes overtake the guess. John Littlewood proved it in 1914: $\pi(x) - \operatorname{li}(x)$ [changes its sign for ever](/atom/nt.oscillation.littlewood).

:::write guess line
What could keep the primes behind for so long, if nothing keeps them behind in the end? Guess in one line.
:::

## A drift and many waves

The distance between $\pi(x)$ and $\operatorname{li}(x)$ is about as large as $\frac{\sqrt x}{\ln x}$. So divide by that, and take $u = \ln x$ as the time:

$$d(u) = \frac{\pi(x) - \operatorname{li}(x)}{\sqrt x}\,\ln x , \qquad x = e^u .$$

In the tables [$d$ sways about a line below zero][^lead]. Riemann knew why. His formula has one term for each zero $\rho = \beta + i\gamma$ of the zeta function in the strip $0 < \beta < 1$. Suppose for now that all these zeros have $\beta = \frac12$, as Riemann thought very likely. Then [the formula says][^formula]

[^lead]: ![lead]
  The number $d(u)$ from $x = 10^2$ to $10^7$. The broken line is at $-1$. The drift is still a little larger than $1$ here, and tends to it slowly.

[^formula]: See [the formula for $\pi(x)$ itself](/atom/nt.explicit.prime-count). At the jumps of $\pi$ take the mean of the two limits.

$$d(u) \approx -1 - \sum_{\gamma > 0}\frac2{|\rho|}\cos(\gamma u - \varphi),$$

and the error tends to $0$ as $u$ grows. Here $\varphi$ is the angle of $\rho$, a little less than a right angle.

The $-1$ is a drift. It has a simple cause. What the zeros know about is not the number of primes, but the number of prime powers, where a square $p^2$ counts one half, a cube one third, and so on. That number has no drift. To get the primes alone one has to take away half the number of primes up to $\sqrt x$, which is about $\frac12 \cdot \frac{\sqrt x}{\ln\sqrt x} = \frac{\sqrt x}{\ln x}$.

::drills drift

The rest is waves. The first zero has $\gamma = 14.13\dots$, and its wave has the height $\frac2{|\rho|} = 0.141\dots$ The next two have $0.095$ and $0.080$. Each of them is feeble against a drift of $1$. If only the first twenty waves existed, the primes could not get ahead for large $x$, not even if all twenty pulled in the same direction at the same moment. With [twenty-one they could, by a hair][^sum].

[^sum]: The heights of the first $20$ add up to less than $1$, and those of the first $21$ to $1.007$. This is a calculation with computed zeros.

So the question is whether many waves ever pull together.

## In step at the start

There is one moment at which they do. Look at $u = 0$. The angle $\varphi$ is nearly a right angle, so $\cos(\gamma u - \varphi)$ is nearly $\sin\gamma u$. Every wave passes through zero there, and every wave is on its way up. Just after $0$ all of them are positive, and just before $0$ all of them are negative.

::live nt-oscillation/start

The time $u = 0$ means $x = 1$, where there are no primes to be counted. The formula for $d$ says nothing there. We look only at the sum of the waves.

How high does it climb near $0$, if we take more and more of them? One might fear that the high waves are too weak to matter. Take a mean over the times $v > 0$, with a weight $b\,e^{-bv}$ that looks closer to $0$ the larger $b$ is. The mean of one wave can be computed, and for all waves together it is

$$\frac bs\sum_\rho\frac s{\rho(s - \rho)}, \qquad s = b + \tfrac12 .$$

Here the zeta function helps in an unexpected way. All its zeros together determine [its logarithmic derivative](/atom/nt.oscillation.all-zeros):

$$\begin{aligned} \frac{\zeta'(s)}{\zeta(s)} = {} & \ln2\pi - \frac s{s - 1} + \sum_\rho\frac s{\rho(s - \rho)} \\ & - \sum_{k \ge 1}\frac s{2k(2k + s)} . \end{aligned}$$

For large $s$ the left side is nearly $0$. The last sum belongs to the zeros $-2, -4, -6, \dots$, which one calls trivial. It is nearly half a harmonic sum up to $\frac s2$, and grows like $\frac12\ln s$. Nothing else in the equation can make up for this but the sum over the $\rho$.

:::atom nt.oscillation.all-zeros | The sum over the zeros grows
There is a constant $C$ such that $\sum_\rho\frac s{\rho(s - \rho)}$ differs from $\frac12\ln s$ by at most $C$, for all real $s \ge 2$.
:::

So the mean has no bound as $b$ grows, and a sum whose means have no bound has none either. The trivial zeros, at which nobody looks, force the others to be loud together. Just after $0$ enough waves climb above any height, and just before $0$ they fall below any depth. [Before is as good as after][^mirror].

[^mirror]: The sums at $v$ and at $-v$ add up to $\sum\frac{2\cos\gamma v}{|\rho|^2}$ over $\gamma > 0$, which is never larger than $\sum\frac2{|\rho|^2} < \frac1{20}$. So one is large and positive where the other is large and negative.

## What they did once they do again

Take finitely many waves, say those that reach $-2$ just before $0$. When will they do so again? It is enough to find a late time $w$ at which each of them has nearly completed a whole number of turns. Then [everything that happened near $0$ happens again near $w$][^return], nearly.

[^return]: ![return]
  Four waves near $0$, and the same four near $8.04$.

Such a $w$ exists. Cut the circle into $Q$ equal arcs. For $k$ waves this makes $Q^k$ boxes. Note at the times $h, 2h, 3h, \dots$ in which box the $k$ waves are. After $Q^k + 1$ notes some box has occurred twice, say at $mh$ and at $nh$. In the time between, each wave has made whole turns, up to an error of $\frac1Q$ of a turn. This is [Dirichlet's argument](/atom/nt.good-fractions.simultaneous), and since $h$ may be as large as we like, $w$ is as late as we like.

::drills boxes

The argument also tells what we have to pay for it.

::live nt-oscillation/again

Each new wave may multiply the waiting time by $Q$. Twenty waves are too few to beat the drift, and already seven, wanted back within a tenth of a turn, keep us waiting for more than $u = 900$. The time in a table is the logarithm of $x$. Up to $10^{19}$ this is $43.7$. [A table is short][^short], however many pages it has: to see twice as much of the time $u$, one has to square $x$.

[^short]: ![short]
  The tables end at $u = 43.7$. In 2010 Kuok Fai Chao and Roger Plymen showed by calculation that $d(u) > 0$ for some $u < 727.96$. Nobody has named such a number $x$.

:::pause
We do not need a perfect return. How exact must it be?
+++
Let the sum of the first $N$ waves be below $-2$ at some $v < 0$. If each wave comes back up to $\frac1Q$ of a turn, its value changes by at most $\frac{2\pi}Q$ times its height. So the sum changes by at most $\frac{2\pi}Q$ times the sum of the heights, and it is enough that this is less than $\frac12$, say. A rough return is enough.
:::

## A listener who hears only the low notes

Something is missing. We have an eye on finitely many waves, but there are infinitely many. While the first thousand pull upwards, the rest might pull downwards, and the heights of the rest have an infinite sum.

So let us not look at a single moment. Suppose that the primes stayed behind from some time on, or that they got ahead only by a bounded amount: $d(u) \le K$ for all large $u$. Then $K - d$ is not negative there. Multiply it by a weight $P(u) \ge 0$ and take the mean over a very long time. The mean of something that is not negative is not negative.

If $P$ is itself a finite sum of waves, this mean hears only the frequencies that occur in $P$, because the product of two waves with different frequencies has the mean $0$. All the high waves are silent, no matter how loud they are together. We need a sum of waves that is nowhere negative, has only low frequencies, and still contains each of the wanted ones at nearly full strength.

A square is nowhere negative. If all frequencies were multiples of one number $\alpha$, we could take

$$\begin{aligned} P(u) &= \frac1N\left|1 + e^{i\alpha u} + \dots + e^{i(N-1)\alpha u}\right|^2 \\ &= \sum_{|n| < N}\left(1 - \frac{|n|}N\right)e^{in\alpha u} . \end{aligned}$$

[The frequencies fade out linearly][^weight], and beyond $N\alpha$ there is nothing. The zeros do not do us the favour of being multiples of one number. But finitely many real numbers are always whole combinations of a few that are independent, and a mean of such squares does the same for them.

[^weight]: ![weight]
  The weight for $N = 6$ over two periods. It is large where the six waves are in step, and nowhere negative.

::drills weight

:::atom nt.oscillation.returning-waves | What the waves can do, a function above zero must bear
Let $g$ be a real function that is nowhere negative from some time on, and let $r_\lambda$ be the strength with which it contains the wave $e^{i\lambda u}$ in the long run. Then for all $T > 0$ and all real $v$
$$\sum_{|\lambda| < T}\left(1 - \frac{|\lambda|}T\right)r_\lambda\,e^{i\lambda v} \ge 0 .$$
:::

The exact conditions, and what "strength" means, are [in the statement itself](/atom/nt.oscillation.returning-waves). The important word is *all* before $v$. We learn that $g \ge 0$ far out. We conclude something for every $v$, also for those near $0$, where $g$ may be anything.

Now take $g = K - d$. The constant part is $K + 1$, and the waves come with a plus sign. For all $T$ and $v$

$$\begin{aligned} & K + 1 \\ & + \sum_{0 < \gamma < T}\left(1 - \frac\gamma T\right)\frac2{|\rho|}\cos(\gamma v - \varphi) \ge 0 . \end{aligned}$$

But just before $v = 0$ this sum falls below any depth. The slow fading at the end does no harm, because in the limit $T \to \infty$ the means near $0$ are the same with it as without it. So there is no such $K$. In the same way there is no $K$ with $d(u) \ge -K$ for all large $u$. The primes get ahead by as much as one likes, on the scale $\frac{\sqrt x}{\ln x}$, and they fall behind by as much as one likes. The drift of $-1$ makes them late, and no more than that.

## If a zero lies elsewhere

All this rests on $\beta = \frac12$ for every zero, and nobody knows whether that is true. It does not matter. If it is false, there is a zero with $\beta > \frac12$, because with $\rho$ also $1 - \rho$ is a zero. Its wave has the height $\frac{2x^\beta}{|\rho|\ln x}$ and leaves $\frac{\sqrt x}{\ln x}$ far behind. That should make things easier.

It does, but there could be many such zeros, and again we have to show that they do not cancel. This time an older idea is enough. Consider

$$\int_0^\infty\bigl(K - d(u)\bigr)e^{-zu}\,du .$$

If $K - d(u)$ is not negative for large $u$, then the integral converges for all real $z$ to the right of some point, and at this point itself its value [cannot continue as a holomorphic function](/atom/nt.oscillation.landau-integral). For a function without a sign this would be wrong, since much may cancel. But the value of this integral is known. It is made from $\zeta$, and on the real line it runs into no obstacle before $z = 0$, because $\zeta$ has no real zeros between $0$ and $1$. So the integral converges for all $z > 0$, hence for all complex $z$ with a positive real part, and is holomorphic there. A zero with $\beta > \frac12$ would be an obstacle at $z = \rho - \frac12$. So there is none.

In other words, [a bound on one side](/atom/nt.oscillation.one-sided) already implies that all zeros have the real part $\frac12$, and then the waves of the last section refute the bound.

:::atom nt.oscillation.littlewood | The lead changes for ever (Littlewood)
For $x \to \infty$ the quotient $\dfrac{(\pi(x) - \operatorname{li}(x))\ln x}{\sqrt x}$ is bounded neither above nor below. In particular there are arbitrarily large $x$ with $\pi(x) > \operatorname{li}(x)$, and arbitrarily large $x$ with $\pi(x) < \operatorname{li}(x)$.
:::

Whether Riemann was right or wrong, the primes overtake. But the proof names no number. It says that a certain peace cannot last, and leaves the hour open.

:::recall guess
This was your guess. How much of it was the drift, and how much the long wait?
:::

:::write in-step proof | Why they must overtake, with nothing in front of you
Assume that all zeros have the real part $\frac12$. Explain why $d(u) \le K$ cannot hold for all large $u$. Say where the start $v = 0$ comes in, although there are no primes there.
+++ hint
Which function is not negative? What are its constant part and its waves?
+++ hint
What can a finite sum of these waves do just before $0$, and why?
+++
Let $d(u) \le K$ for all large $u$. Then $g = K - d$ is not negative there. Its constant part is $K + 1$, and it contains the waves $\frac2{|\rho|}\cos(\gamma u - \varphi)$.

Multiply $g$ by a finite sum of waves that is nowhere negative and take the mean over a long time. This gives $K + 1 + S(v) \ge 0$ for every real $v$, where $S(v)$ is the sum of the waves with $\gamma < T$, faded out linearly. The number $v$ comes from the choice of the weight, not from a time at which primes are counted.

Near $v = 0$ the waves are in step. A mean of $S(v)$ over small $v > 0$ is, for large $T$, nearly $\frac bs\sum_\rho\frac s{\rho(s - \rho)}$ with $s = b + \frac12$. It has no bound, since the sum grows like $\frac12\ln s$. And $S(v) + S(-v)$ is bounded above. So $S$ falls below $-K - 1$ just before $0$, for a suitable $T$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A table of numbers up to $x$ has seen only $\ln x$ of the time in which waves in $\ln x$ move.
- Many small waves can beat a constant, if their heights have an infinite sum and they are in step somewhere.
- What finitely many waves did once they do again, as nearly and as late as one likes.
- To hear only some of the waves, take a mean with a weight. If the weight is a square, no sign is lost.
- A function with a sign cannot hide a divergent integral.
:::

## Problems

:::write balanced proof | Waves without a constant
Let $h(u) = \sum_{j=1}^n a_j\cos(\gamma_ju - \varphi_j)$ with real numbers $a_j$, $\varphi_j$ and positive numbers $\gamma_j$. Let $h(u) \ge 0$ for all large $u$. Prove that $h(u) = 0$ for all $u$.
+++ hint
What is the mean of $h$ over a long time?
+++ hint
Compare $h^2$ with $h$.
+++
Put waves with the same frequency together and write $h(u) = \sum_\lambda c_\lambda e^{i\lambda u}$ with finitely many different $\lambda \ne 0$. The mean of $e^{i\lambda u}$ over a long time tends to $0$, so the mean of $h$ does. Let $M$ be an upper bound of $|h|$. For large $u$ we have $0 \le h(u)^2 \le M\,h(u)$. So the mean of $h^2$ tends to $0$ too.

But $h$ is real, so $h^2 = h\,\overline h = \sum_{\lambda,\kappa}c_\lambda\overline{c_\kappa}\,e^{i(\lambda - \kappa)u}$, and its mean tends to $\sum_\lambda|c_\lambda|^2$. So all $c_\lambda$ are $0$. Without a constant, waves cannot stay on one side.
:::

::problem x.nt.oscillation.mobius
