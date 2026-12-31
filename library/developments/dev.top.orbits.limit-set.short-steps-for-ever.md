---
id: dev.top.orbits.limit-set.short-steps-for-ever
title: Where does an orbit go if it never repeats?
status: draft
commission: the reading "where-to" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.limit-set.short-steps-for-ever/checks/
mathematics: dev.top.orbits.limit-set.short-steps-for-ever/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the number $0.5$, square it and subtract the result from $1$. Do the same with what you get, again and again. Rounded to four decimals, this gives
$$0.5,\ 0.75,\ 0.4375,\ 0.8086,\ 0.3462,\ \dots$$
The exact numbers never repeat, although their rounded values do in the end. And they do not seem to settle either. Start with $2$ instead, and [they run away][^away]: $2, -3, -8, -63, \dots$

[^away]: If $|t| \ge 2$, then $t^2 - 1 \ge |t| + 1$, since $t^2 - |t| - 2 = (|t| - 2)(|t| + 1) \ge 0$. So the size grows by at least $1$ at each step.

:::write guess line
What will become of the numbers that began with $0.5$? And if numbers cannot run away, must they come close to something?
:::

[In a finite set](/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six) an orbit has no choice: it must come back to a place where it was. In an interval of positive length there are infinitely many places. So it may never come back to a place that it has visited. The question is whether there must still be places to which it comes *near* again and again.

## Every second number

Let $T(x) = 1 - x^2$. Look only at every second number, again rounded: $0.5,\ 0.4375,\ 0.3462,\ 0.2253,\ \dots$ The exact numbers get smaller each time.

:::pause second
Two steps together are $T(T(x)) = 1 - (1 - x^2)^2 = 2x^2 - x^4$. Show that this is smaller than $x$ and positive for $0 < x \le \frac12$. What follows for the orbit of $0.5$?
+++
$2x^2 - x^4 = x\,(2x - x^3)$, and $0 < 2x - x^3 < 2x \le 1$. So the numbers at the even times fall and stay positive. A sequence of this kind has a limit $l$ with $0 \le l < \frac12$. As two steps are a continuous map, $l = 2l^2 - l^4$, and by what we have just shown this excludes $0 < l \le \frac12$. So $l = 0$. The numbers at the odd times are $1$ minus the squares of these, and they tend to $1$.
:::

So the orbit never settles, and yet we know everything about its end. It comes nearer and nearer to the two places $0$ and $1$, in turns. And these two places form a cycle: $T(0) = 1$ and $T(1) = 0$. *The orbit never repeats, but it comes to resemble one that does.*

::live top-orbits/where

## The places that are approached again and again

What should one ask of a place $p$ in order to say that the orbit of $x$ keeps coming near to it? Not that the orbit stays near. In our example it is near $0$ at late even times and near $1$ at late odd times, so it stays near neither. Only that it comes back: *however small the neighbourhood of $p$, and however late it is, at some later time the orbit is in this neighbourhood.*

:::atom top.orbits.limit-set | The limit set
Let $T : X \to X$ be a map of a metric space and $x \in X$. The *limit set* $\omega(x)$ consists of all points $p$ such that for each $\varepsilon > 0$ and each $N$ there is some $n \ge N$ with $d(T^n(x), p) < \varepsilon$.
:::

One can also say: there are times $n_1 < n_2 < n_3 < \cdots$ along which the orbit converges to $p$.

:::pause examples
Find the limit sets: of $5$ under $x \mapsto \frac x2$ on the line, of $0$ under $x \mapsto x + 1$ on the line, and of a point with a tail and a cycle in a finite set.
+++
$\{0\}$, since the orbit converges to $0$. The empty set, since the orbit runs away from every place. And the cycle: its points are visited again and again, and the points of the tail are not.
:::

One also says *omega-limit set*, after the letter $\omega$. The limit set forgets how the orbit began. One may leave out the first thousand steps and start later on the same orbit: $\omega(T^m(x)) = \omega(x)$ for each $m \ge 0$. (Another start with another orbit can of course have another limit set.) What it keeps is the end. But the second example warns us: there may be nothing to keep.

::drills find

## If one cannot run away

On the line the orbit of $0$ under $x \mapsto x + 1$ escapes. Suppose now that the space $X$ is [compact](/read/dev.top.compact.three-forms.one-more-axis), so that every sequence has a subsequence that converges to a point of $X$. Then the limit set is not empty, and this is just what the word says: the orbit is a sequence, and the limit of a convergent subsequence is approached again and again.

And something more is true if the step $T$ is continuous. Then it maps the limit set into itself: if the orbit comes near $p$ again and again, then one step later it comes near $T(p)$ again and again. For $T(x) = 1 - x^2$ and the orbit of $0.5$, the point $0$ goes to $1$ and $1$ goes to $0$.

Does the step reach *every* point of the limit set in this way? Let $p$ be in the limit set. Where did the orbit come from when it came near $p$?

:::write onto proof | One step back
Let $X$ be compact and $T$ continuous. Show that each $p \in \omega(x)$ is $T(q)$ for some $q \in \omega(x)$.
+++ hint
Take times $n_1 < n_2 < \cdots$ along which the orbit tends to $p$. Look at the orbit one step before each of them.
+++
Let $T^{n_k}(x) \to p$ with $1 \le n_1 < n_2 < \cdots$ We do not know whether the points $T^{n_k - 1}(x)$ converge. But $X$ is compact, so some of them, along a subsequence of the times, converge to a point $q$. The times still grow beyond every bound, so $q \in \omega(x)$. By continuity the points one step later converge to $T(q)$ along these times. But one step later they are some of the points $T^{n_k}(x)$, and these tend to $p$. So $T(q) = p$.
:::

:::atom top.orbits.limit-set-basics | What the limit set is
Let $T$ be a continuous map of a metric space to itself. The limit set $\omega(x)$ is closed, and $T$ maps it into itself. If the orbit converges to $p$, then $T(p) = p$. If the space is compact, $\omega(x)$ is not empty, $T$ maps it *onto* itself, and the distance from $T^n(x)$ to $\omega(x)$ tends to $0$.
:::

In a finite set the end of an orbit is a cycle, a set that the step maps onto itself. In a compact space the limit set takes the place of the cycle. This is why one likes compact spaces when one speaks about repeated steps, and why some books call [only a continuous map of a compact space](/atom/top.dynamics.system) a dynamical system.

::drills basics

## Shorter and shorter steps

Here is a claim that sounds safe. *If the steps of an orbit in a compact space become as short as one likes, the orbit converges.* For how could it still get anywhere?

:::pause believe
Do you believe it? Compare with a sum whose terms tend to $0$.
+++
A sum whose terms tend to $0$ need not converge. $1 + \frac12 + \frac13 + \cdots$ [grows beyond every bound](/read/dev.ana.series.blocks.over-the-edge). A walker with these steps goes as far as you like. In a compact space there is no "far away", but one can walk round and round.
:::

So let a point go round. Take [a cylinder][^cylinder] with its rim, and let the step be
$$T(s, \theta) = \Bigl(\frac s{1 + s},\ \theta + s\Bigr) ,$$
where $s$ from $0$ to $1$ is the height above the rim and $\theta$ the place around the cylinder, measured in full turns. [The cylinder is compact, and $T$ is continuous][^metric]. From the height $1$ one comes to $\frac12, \frac13, \frac14, \dots$, and at the same time one is carried round by $1, \frac12, \frac13, \dots$ of a full turn. The heights tend to $0$, and the steps tend to $0$ as well.

[^metric]: The distance of two points is the difference of their heights plus the shorter way round between their places. If one bends a square so that two opposite sides meet, one gets the cylinder. So it is a continuous image of a compact set, and it is compact. The first coordinate of $T$ is continuous, and so is the sum of $\theta$ and $s$, taken round the circle. The step from the height $\frac1n$ has at most the length $\frac1n - \frac1{n+1} + \frac1n$, and this tends to $0$.

[^cylinder]: ![cylinder]
  The point sinks to the rim and is carried round for ever, by smaller and smaller parts of a turn.

::live top-orbits/cylinder

The way round is as long as $1 + \frac12 + \frac13 + \cdots$, so there are infinitely many rounds. And as the steps become short, no place on the rim is jumped over by more than the length of a step. *The whole rim is the limit set.* The orbit does not converge, although each point of the rim stays put under $T$, and although the orbit moves more and more slowly past each of them.

What saves an orbit from this? If the limit set has only finitely many points, it cannot wander.

:::pause nearest
Let $T$ be a continuous map of a compact space, and let the limit set be finite. From some time on the orbit is as close to it as we like. At such a time $n$ let $q$ be the point of the limit set that is near. Which point is near at the time $n + 1$?
+++
$T(q)$. To see this, choose $r > 0$ such that any two different points of the limit set are at least $2r$ apart. There are finitely many points $q$ in it. So by continuity there is one $\delta$ with $0 < \delta \le r$ for all of them: if $y$ is closer to $q$ than $\delta$, then $T(y)$ is closer to $T(q)$ than $r$. Now let the orbit be closer to the limit set than $\delta$ from some time on. At the time $n + 1$ it is closer than $r$ to $T(q)$, which belongs to the limit set, and also to the point that is near then. These two are less than $2r$ apart, so they are the same.
:::

So from some time on the near point runs along an orbit of its own, and the true orbit runs beside it. In a finite set this is a cycle in the end, and as every point of $\omega(x)$ must be approached again and again, it is all of $\omega(x)$.

:::atom top.orbits.finite-limit-set | Finitely many places
Let $T$ be a continuous map of a compact metric space to itself, and let $\omega(x)$ be finite. Then $\omega(x)$ is a single cycle, and there is a point $q$ in it with $d(T^n(x), T^n(q)) \to 0$. If $\omega(x)$ is a single point, the orbit converges to it, and it is a fixed point.
:::

:::recall guess
This was your guess about the orbit of $0.5$. Compare:
:::

It cannot run away from the interval, so it must come close to something again and again. Its limit set consists of the two points $0$ and $1$. Other steps have longer cycles as limit sets, or infinite sets as on the cylinder. Did you use the tool to find a step for which you cannot say what the limit set is?

:::write whole-proof proof | It must come near, with nothing in front of you
Let $X$ be a compact metric space that is not empty, $T : X \to X$ continuous and $x \in X$. Prove that there is a closed set $K \subseteq X$ that is not empty, with $T(K) = K$, such that for each $\varepsilon > 0$ all but finitely many points of the orbit have a distance less than $\varepsilon$ from some point of $K$.
+++ hint
You know the set. Prove the last claim by contradiction, with one more subsequence.
+++
Let $K$ be the set of all limits of subsequences $T^{n_k}(x)$ with $n_1 < n_2 < \cdots$ As $X$ is compact, $K$ is not empty.

*$K$ is closed.* Let every ball around $q$ contain a point of $K$. For $k = 1, 2, \dots$ take $p_k \in K$ with $d(p_k, q) < \frac1k$ and a time $n_k > n_{k-1}$ with $d(T^{n_k}(x), p_k) < \frac1k$. Then $T^{n_k}(x) \to q$, so $q \in K$.

*$T(K) = K$.* If $T^{n_k}(x) \to p$, then $T^{n_k + 1}(x) \to T(p)$ by continuity, so $T(p) \in K$. Conversely let $T^{n_k}(x) \to p$ with $n_1 \ge 1$. A subsequence of the points $T^{n_k - 1}(x)$ converges to some $q \in K$. By continuity $T(q) = p$.

*The orbit approaches $K$.* Suppose that for some $\varepsilon > 0$ there are infinitely many $n$ such that $T^n(x)$ has a distance of at least $\varepsilon$ from each point of $K$. A subsequence of these points converges to a point $q$. By the choice of $K$ it lies in $K$. But then some of these points are closer to it than $\varepsilon$, a contradiction.
:::

To find the limit set one had to follow the orbit. Sometimes this is not necessary, because some quantity is kept or falls: [How can one know the end without following the way?](/read/dev.top.orbits.watched-quantity.kept-and-falling)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An orbit that never repeats still has an end: the set of the places that it approaches again and again.
- In a compact space this set is never empty. If the step is continuous as well, it maps the set onto itself.
- To go one step back, go along the times and pass to a subsequence once more.
- Short steps do not mean that one arrives. Ask for the sum of the steps, or for finitely many places where one can rest.
:::

## Problems

:::write golden proof | All starts at once
Let $T(x) = 1 - x^2$ on the interval from $0$ to $1$. Find the limit set of every point of the interval.
+++ hint
Which numbers stay where they are after two steps? $2x^2 - x^4 - x$ has the factors $x$ and $x - 1$.
+++
$2x^2 - x^4 - x = -x(x - 1)(x^2 + x - 1)$. So the numbers that are back after two steps are $0$, $1$ and $g = \frac{\sqrt5 - 1}2$. The number $g$ is fixed by $T$, since $g^2 = 1 - g$. Its limit set is $\{g\}$.

Let $F(x) = 2x^2 - x^4$. It is increasing on the interval: for $0 \le x < y \le 1$ we have $F(y) - F(x) = (y^2 - x^2)(2 - x^2 - y^2) > 0$. For $0 < x < g$ the product above is negative, so $F(x) < x$, and also $F(x) > 0$. So the numbers at the even times fall and stay positive, and their limit is fixed by $F$ and less than $g$. It is $0$. For $g < x < 1$ we have $F(x) > x$ and $F(x) < F(1) = 1$. So the numbers at the even times rise, and their limit is $1$. The numbers at the odd times tend to $T(0) = 1$ or to $T(1) = 0$. So for all points except $g$ the limit set is $\{0, 1\}$.
:::

:::write monotone proof | Steps that keep the order
Let $T$ be a continuous map of the interval $[a, b]$ to itself. Show that every orbit converges if $T$ never decreases, that is, if $x \le y$ implies $T(x) \le T(y)$. What can one say if $T$ never increases?
+++ hint
Compare $x$ with $T(x)$. In the second case look at $T \circ T$.
+++
Let $x \le T(x)$. Apply $T$: $T(x) \le T(T(x))$, and so on. So the orbit never falls, and it stays in $[a, b]$. Hence it converges. If $x \ge T(x)$, it never rises and converges, too. The limit is a fixed point.

If $T$ never increases, $T \circ T$ never decreases. So the points at the even times converge to some $p$, and those at the odd times to $T(p)$. The limit set is $\{p, T(p)\}$, a fixed point or a cycle with two points.
:::

::problem x.top.orbits.short-steps
