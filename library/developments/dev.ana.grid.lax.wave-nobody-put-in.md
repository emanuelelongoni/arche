---
id: dev.ana.grid.lax.wave-nobody-put-in
title: What must be proved besides exactness?
status: draft
commission: the reading "stability-is-all" of the inquiry "grid" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.grid.lax.wave-nobody-put-in/checks/
mathematics: dev.ana.grid.lax.wave-nobody-put-in/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Two people calculate how a sine wave travels round a ring. They use the same rule on the same grid, and both make as many steps as the ring has places. In each step the wave moves by half a column. One of them keeps $7$ digits of every number, and the other one $16$.

| places | error with $7$ digits | error with $16$ digits |
|---|---|---|
| $100$ | $0.052$ | $0.051$ |
| $200$ | $170$ | $0.025$ |
| $400$ | $6 \cdot 10^{11}$ | $1400$ |

The first person fails with $200$ places, and the second one with $400$. Yet there is nothing wrong with the rule as far as this wave is concerned. [Without any rounding][^exact] the errors would be $0.051$, $0.025$ and $0.012$.

[^exact]: These are the largest errors after the last step. The first two columns come from one run on one machine. Another machine rounds in another way and gets other large numbers.

:::write guess line
The first person has changed each number by less than a millionth of its size. Where does an error of $170$ come from?
:::

## What a rule does to a wave

The rule is the one that asks both neighbours,

$$\begin{aligned} \text{new}(x) = \text{old}(x) &- \frac r2\,\text{old}(x + h) \\ &+ \frac r2\,\text{old}(x - h) , \end{aligned}$$

with $r = \frac12$. As $r$ is the number of columns that the wave should move in a step, the rule [hears far enough](/read/dev.ana.grid.reach.news-too-late). It does the same at every place, and this makes one kind of function very simple for it. Take a pure wave $e^{\mathrm i\theta j}$, where $j$ counts the columns and $\theta$ is the angle by which the wave turns from one column to the next. The value at the left neighbour is $e^{-\mathrm i\theta}$ times the value at the place itself, and the one at the right neighbour is $e^{\mathrm i\theta}$ times this value. So the whole rule only multiplies the wave by a number:

$$g(\theta) = 1 - \frac r2\bigl(e^{\mathrm i\theta} - e^{-\mathrm i\theta}\bigr) = 1 - \mathrm i\,r\sin\theta .$$

:::pause
How large is $|g(\theta)|^2$? For which waves is it largest, and how do they look on the grid?
+++
$|g|^2 = 1 + r^2\sin^2\theta$. It is largest for $\theta = \pm\frac\pi2$. Such a wave has four columns to a period, and its real part has the values $1, 0, -1, 0, 1, \dots$
:::

For $r = \frac12$ [the wave with four columns to a period][^four] is multiplied by $\sqrt{1.25} \approx 1.118$ in each step. This looks harmless. After $200$ steps it is $1.25^{100}$, which is about five billion.

[^four]: ![four]
  Four columns to a period. This wave should only move, and in each step the rule makes it higher by $12$ percent.

The wave that the two people wanted is not in danger. On a ring with $N$ places the angle is $\theta = \frac{2\pi}N$, and the factor of all $N$ steps together is close to $1$. But nobody has only this wave in the table. The numbers are rounded, and the small changes are a mixture of all waves. With $7$ digits there is about $10^{-8}$ of the bad one. Multiply this by five billion.

:::pause
Why does the second person fail with $400$ places?
+++
The table has $400$ steps, and $1.25^{200}$ is about $2 \cdot 10^{19}$. With $16$ digits the rounding leaves about $10^{-16}$ of the bad wave. The product is in the thousands.
:::

More digits only put off the disaster. With a finer grid there are more steps, and the factor $1.118$ stays.

::drills factor

## All rules at once

Every rule that does the same at each place can be tested in this way. It is $\text{new}(x) = \sum_m a_m\,\text{old}(x - mh)$ with some numbers $a_m$, and it multiplies the wave by $g(\theta) = \sum_m a_me^{-\mathrm im\theta}$. How large may $|g|$ be? If it is at most $1$, nothing grows. But a little more is allowed. A factor of $1 + k$, with the length $k$ of a step, gives $(1 + k)^{T/k}$ after the time $T$, and this is less than $e^T$ for every $k > 0$. After all, there are laws under which the truth itself grows.

For steps of the length $k$ call the rule $S_k$. The rules are called *stable* on the time from $0$ to $T$ if there is one number $K$ such that [$n$ steps enlarge nothing][^norm] by more than the factor $K$, for all small $k$ and all $n$ with $nk \le T$.

[^norm]: One has to say how the size of a function is measured. Here it is the mean of $|v|^2$ over a period, and its root. For this size the pure waves are perpendicular to each other, and that makes the test so simple.

:::atom ana.grid.waves-test | A rule is tested by pure waves
Let functions with period $2\pi$ be measured by the mean of their squares. For each small $k$ let a rule $S_k$ on a grid with the distance $h(k)$ be given, with the factors $g_k(\theta)$. The rules are stable on $[0, T]$ if and only if there is a number $C \ge 0$ with

$$|g_k(jh(k))| \le 1 + Ck$$

for all whole numbers $j$ and all small $k$.
:::

One direction we have just seen. In the other one, let $n$ be about $\frac Tk$. If $|g_k|^n \le K$, then $|g_k| \le K^{k/T}$ up to a small change, and this is about $1 + \frac{\ln K}T\,k$.

In the plane of complex numbers the test becomes a picture. As $\theta$ runs through all angles, $g(\theta)$ runs along a curve. If the numbers in the rule stay the same while the grid becomes finer, the rules are stable exactly if [the curve does not leave the unit circle][^curves]. The truth is on the circle: a shape that moves by $r$ columns multiplies the wave by $e^{-\mathrm ir\theta}$.

[^curves]: ![curves]
  Two curves for $r = \frac12$. The rule that asks the left neighbour stays inside. The one that asks both runs up and down on a line that touches the circle.

Here are four rules for the same river, two of them old friends. The third one takes, in place of the old value, the mean of the two neighbours. The fourth one reads the new value [from a parabola][^names] through three old ones.

[^names]: The third rule is called after Lax and Friedrichs, the fourth after Lax and Wendroff.

::live ana-grid/own-wave

::drills stable

## Two demands, and nothing else

The bad rule was *exact* in the sense that one step is nearly right. That was not enough. And a stable rule can be plainly wrong: the rule "leave everything as it is" is as stable as one can wish. So there are two demands. Is there a third one that we have not yet met?

Let the true motion be $E(t)$, which leads from the state at the time $0$ to the state at the time $t$. In the first step the calculation has $S_kx$ in place of $E(k)x$, and so on. Compare after $n$ steps, and exchange the true steps for the calculated ones [one after the other][^chain]. For $n = 3$, with $S = S_k$ and $E = E(k)$, this is

$$\begin{aligned} S^3x - E^3x = {}& S^2(S - E)x \\ &+ S(S - E)Ex \\ &+ (S - E)E^2x . \end{aligned}$$

[^chain]: ![chain]
  From each point of the true path the calculation could begin again. Neighbouring calculations differ by the error of one step, carried on to the end.

Each line contains the error $(S - E)$ of a single step, made at a point of the *true* path. What stands before it is a power of $S$, which carries the error on.

:::pause
Suppose that each single error is at most $k\,\omega$, where $\omega$ is small, and that no power of $S$ enlarges anything by more than $K$. How large can the error be at the time $T = nk$?
+++
There are $n$ lines, and each is at most $K \cdot k\,\omega$. Together this is at most $nk\,K\omega = TK\omega$.
:::

So for a start for which one step is wrong by less and less *compared with the length of the step*, the error goes to $0$. Usually one can show this only for smooth starts. But every start is near to a smooth one, and stability says that near starts stay near. So the result comes out right for all starts.

:::atom ana.grid.lax | One step, and no enlargement
(Lax) Let a linear law of change be given on a Banach space, and let the rules $S_k$ be *consistent*: for the starts of a dense set the error of one step, divided by $k$, goes to $0$ with $k$, uniformly along the true path. Then the calculated values converge to the true ones for every start, uniformly on $[0, T]$, if and only if the rules are stable.
:::

We have proved the useful half: consistent and stable gives convergent. The other half says that there is no way around stability. This is a stronger claim than it seems.

## A start that finds the fault

One could object: the rule explodes because of the rounding. That is the fault of the machine. Somebody who calculates with exact fractions has nothing to fear.

But look at the start. The sine wave contains nothing of the bad wave. Take instead a function with a corner, falling and rising in straight lines once on the ring. It contains a little of every second wave, however fast. With the same rule, and with numbers so exact that rounding plays no role, the largest errors are now

| places | $20$ | $40$ | $80$ | $100$ |
|---|---|---|---|---|
| error | $0.34$ | $0.81$ | $24$ | $170$ |

Nobody has put a bad wave in on purpose. With $20$ and $100$ places the wave with four columns to a period was part of the shape. With $40$ and $80$ places it was not, but its two neighbours were, and they grow almost as fast. One can even find [a perfectly smooth start](/atom/ana.grid.false-reach) that contains a trace of the bad wave on infinitely many grids, and for which the errors grow without bound.

Must there be such a start whenever a family of rules is not stable? Suppose not. Then for each single start $x$ the values $S_k^nx$ stay bounded, since they converge to something bounded. For each $x$ there is a bound, and for different $x$ perhaps different ones. The [principle of uniform boundedness](/atom/ana.fourier.uniform-boundedness) says that on a complete space [there is then one bound for all][^principle] continuous linear maps $S_k^n$ together. And that is stability.

[^principle]: Its proof is not constructive: it does not tell which start goes wrong. For the rule of this story one can write one down.

:::pause
For the sine wave alone the unstable rule converges, if nothing is rounded. Is this against the theorem?
+++
No. The theorem speaks of convergence for *every* start. If the rules are not stable, some start goes wrong. Others may go right.
:::

We have met the same discovery with [steps in time that remember](/read/dev.ana.steps.memory.minus-five): there too a rule that was more exact in each step could be useless, because it enlarged what it was given. On a grid the second demand has a face. One can see which wave it is that grows.

::drills lax

:::recall guess
Where did you look for the error of $170$?
:::

:::write whole-proof proof | The useful half
Let $S$ and $E$ be linear maps of a normed space into itself, $n \ge 1$, and let $x$ be a vector. Suppose that $\|S^jv\| \le K\|v\|$ for all $v$ and $0 \le j < n$, and that $\|(S - E)E^jx\| \le \delta$ for $0 \le j < n$. Prove that $\|S^nx - E^nx\| \le nK\delta$.
+++ hint
Look at the vectors $S^{n - j}E^jx$ for $j = 0, 1, \dots, n$. What are the first and the last one?
+++
Let $y_j = S^{n-j}E^jx$. Then $y_0 = S^nx$ and $y_n = E^nx$. So
$$S^nx - E^nx = \sum_{j=0}^{n-1}(y_j - y_{j+1}) .$$
Now $y_j - y_{j+1} = S^{n-1-j}(S\,E^jx - E\,E^jx) = S^{n-1-j}(S - E)E^jx$, because $S^{n-1-j}$ is linear. As $0 \le n - 1 - j < n$, this has at most the norm $K\delta$. There are $n$ terms.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A result can be destroyed by something that nobody put in. Rounding puts in a little of everything, and a corner does it too.
- A rule that is the same everywhere multiplies each pure wave by a number. Look at these numbers before you calculate.
- For linear laws a right step and no enlargement are together enough, and neither can be left out.
- An error of many steps is a sum of errors of single steps, each carried on to the end.
:::

## Problems

:::write short-steps proof | The bad rule with very short steps
For a river with the speed $1$ take the rule that asks both neighbours, but with steps of the length $k = h^2$. Show that the rules are now stable on each interval of time. Why does one not use them in this way?
+++ hint
What is $r$ now? Compare $\sqrt{1 + r^2}$ with $1 + Ck$.
+++
Here $r = \frac kh = h$. So $|g(\theta)|^2 = 1 + h^2\sin^2\theta \le 1 + h^2 = 1 + k$, and $|g(\theta)| \le \sqrt{1 + k} \le 1 + \frac k2$. This is the condition of the test with $C = \frac12$. So the rules are stable.

The price is the number of steps. For a grid that is ten times as fine one needs a hundred times as many steps, and each has ten times as many places. With the rule that asks the left neighbour, ten times as many steps are enough.
:::

:::write mean-rule proof | The rule with the mean
Let $\text{new}(x) = \frac{1 + r}2\,\text{old}(x - h) + \frac{1 - r}2\,\text{old}(x + h)$ with a fixed real $r$. Find $g(\theta)$ and $|g(\theta)|^2$. For which $r$ are the rules stable while the grid becomes finer? Compare with the condition that the grid hears far enough.
+++ hint
Collect the terms with $\cos\theta$ and with $\sin\theta$.
+++
$g(\theta) = \frac{1 + r}2e^{-\mathrm i\theta} + \frac{1 - r}2e^{\mathrm i\theta} = \cos\theta - \mathrm ir\sin\theta$. So
$$\begin{aligned} |g|^2 &= \cos^2\theta + r^2\sin^2\theta \\ &= 1 - (1 - r^2)\sin^2\theta . \end{aligned}$$
For $|r| \le 1$ this is at most $1$, and the rules are stable. For $|r| > 1$ it is $r^2 > 1$ at $\theta = \frac\pi2$. For fine grids some angle $jh$ is as near to $\frac\pi2$ as one likes, and there the factor is greater than a fixed number greater than $1$. So the rules are not stable.

The rule asks one column to each side, so it hears far enough exactly for $|r| \le 1$. For this rule, unlike for the first one, the two conditions agree.
:::
