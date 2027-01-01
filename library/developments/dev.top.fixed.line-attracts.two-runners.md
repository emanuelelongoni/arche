---
id: dev.top.fixed.line-attracts.two-runners
title: If everything near a point ends up there, does it stay near on the way?
status: draft
commission: the reading "attract-or-hold" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.fixed.line-attracts.two-runners/checks/
mathematics: dev.top.fixed.line-attracts.two-runners/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A round track has one gate. Measure the place on it by a number $x$ from $0$ to $1$, where $0$ and $1$ are the same place: the gate. In each step a runner goes from $x$ to
$$x + \tfrac12\,x(1 - x) .$$
At the gate the runner stands still. Everywhere else the runner moves forward, but never past the gate.

One runner starts at $0.99$ and another one at $0.01$. Both are one hundredth of the track away from the gate.

:::write guess line
Where are the two after five steps, and where after twenty?
:::

## Two ways to be near

The first one is at $0.995$, $0.9975$, $0.9987$, and has practically arrived. The second one takes its time: $0.015$, $0.022$, $0.033$, $0.049$, $0.073$. After ten steps this runner is at $0.41$ and after eleven at $0.53$, on the far side of the track. After nineteen steps the place is $0.994$. Both runners tend to the gate. In fact *every* runner does, wherever the start is.

::live top-fixed/track

So the gate attracts everything. But does it hold what is near? A runner that starts at $0.01$, or at $0.0001$, passes the opposite side of the track before coming home. So here is a resting place to which everything tends, and from which some points as near as you like first go far away.

These are two different properties, and [they have two names][^words]. The gate is *attracting*: what is near tends to it. It is not *stable*: what is near does not stay near.

[^words]: A fixed point $p$ is *stable* if for every $\varepsilon > 0$ there is $\delta > 0$ such that whatever starts closer than $\delta$ to $p$ stays closer than $\varepsilon$ for ever. It is *attracting* if there is $\delta > 0$ such that whatever starts closer than $\delta$ tends to $p$. With both it is *asymptotically stable*. [The number that decides](/read/dev.top.fixed.multiplier.cosine-key)

:::pause turn
And the other way round? Name a step on the line that holds what is near its resting point $0$ but does not attract it.
+++
$x \mapsto -x$, or the step that leaves every point where it is. All distances from $0$ are kept.
:::

:::recall guess
This was your guess about the two runners. Compare:
:::

After five steps they are at about $0.9997$ and at $0.073$, after twenty at $1.0000$ and at $0.997$. The same distance at the beginning, and two different fates on the way. How could this happen? Behind the gate and in front of it the track looks different. The slope of the step is $\frac12$ at $x = 1$ and $\frac32$ at $x = 0$. The gate pulls on one side and pushes on the other, and what is pushed away comes back from behind.

::drills words

## On a line there is no way round

The trick needs the round track. What if the runners live on a line, and the step $f$ is continuous? Suppose that $0$ attracts, so that $f^n(x) \to 0$ for all $x$ with $|x| < \delta$. Can a small $x > 0$ be moved further to the right?

:::write caught proof | Somebody would be caught
Let $f : \mathbb R \to \mathbb R$ be continuous with $f(0) = 0$, and let $f^n(x) \to 0$ for all $|x| < \delta$. Show that $f(x) < x$ for $0 < x < \delta$.
+++ hint
If not, then $f(x) > x$ for all these $x$. Why? The orbit of such a point climbs, and it must come back. To come back it has to jump over a certain point.
+++
No $x$ with $0 < |x| < \delta$ is a fixed point, since its orbit tends to $0$. So the continuous function $f(x) - x$ has no zero between $0$ and $\delta$, and [it has one sign there](/read/dev.top.connected.intervals.nobody-at-a-border). Suppose that $f(x) > x$ for all $x$ from $0$ to $\delta$.

Let $0 < a < \delta$. The orbit of $a$ climbs as long as it meets no point $x$ with $f(x) \le x$. As it tends to $0$, it must meet such points, so there are fixed points to the right of $0$. Let $q$ be the first of them. It is at least $\delta$. Below $q$ each step goes up, so before the orbit can come down it has to reach or pass $q$: there is $n$ with $f^n(a) \ge q$.

Now $f^n$ is continuous, $f^n(0) = 0$ and $f^n(a) \ge q$. So some $y$ between $0$ and $a$ has $f^n(y) = q$. This $y$ is *caught*: it stays at $q$ for ever. But $0 < y < \delta$, so its orbit tends to $0$. This is a contradiction.
:::

This is the heart of the matter. *To get far away and come back, some runner in between would have to land exactly on another resting place and be stuck there.* On the round track there is no other resting place, because the way home does not lead back.

So near $0$, on the right of it each step goes to the left, and on the left of $0$ each step goes to the right. Is $0$ stable now?

:::pause jump
Not yet. Which step moves every point towards the other side of $0$ and may still carry it further away?
+++
For example $-2x$ for $x \ge 0$. From $0.1$ one gets to $-0.2$. This is less than $0.1$, as it has to be, but further from $0$. If the step for $x < 0$ is $-\frac x4$, one then gets to $0.05$. So every second step halves the distance, and $0$ attracts.
:::

Two steps together are a continuous map as well, and it attracts too. So the same argument gives $f(f(x)) < x$ on the right and $f(f(x)) > x$ on the left. From these two facts one builds a house [that nobody leaves][^house].

[^house]: ![house]
  The points from $0$ to $e$ land somewhere between $-u$ and $e$. And what lands on the left has gone two steps from a point of $[0, e]$ after the next step, so it is back below $e$.

:::pause house
Let $e > 0$ be small and let $-u$ be the least value of $f$ on $[0, e]$. Why does $f$ carry $[-u, e]$ into itself?
+++
Take $x$ in $[0, e]$. Then $f(x) \ge -u$ by the choice of $u$, and $f(x) \le x \le e$.

Take $y$ in $[-u, 0]$. Then $f(y) \ge y \ge -u$. And by the intermediate value theorem $y = f(x)$ for some $x$ in $[0, e]$. So $f(y) = f(f(x)) \le x \le e$.
:::

As $f$ is continuous, $u$ is small if $e$ is small. In the same way one gets such a house $[-e, v]$ around the points on the left. The two together form an interval around $0$, as small as one likes, that no orbit leaves. So $0$ holds what is near.

:::atom top.fixed.line-attracts | On the line, what attracts also holds
Let $f : \mathbb R \to \mathbb R$ be continuous and let $p$ be an attracting fixed point. Then $p$ is stable. If all orbits that start closer than $\delta$ to $p$ tend to $p$, then $f(x) < x$ for $p < x < p + \delta$ and $f(x) > x$ for $p - \delta < x < p$.
:::

Nothing is asked of $f$ but continuity. It may throw the points from side to side in each step.

::drills line

## What the runners lack

On the track every runner arrives in the end. What is missing? Ask not *whether* they arrive, but *when*. The runner from $0.01$ needs nineteen steps to come within one hundredth of the gate for good. From $0.0001$ it takes thirty, and from $10^{-6}$ forty-one.

There is no time at which all runners who started near the gate have come home. And this is the whole difference.

:::pause together
Suppose that there is one $\delta > 0$, and for *every* $\varepsilon > 0$ a time $N$, such that from the time $N$ on all orbits that started closer than $\delta$ are closer than $\varepsilon$ to $p$. Why is $p$ then stable, if the step $T$ is continuous?
+++
Let $\varepsilon$ be given. From the time $N$ on nothing has to be shown. Before it there are only finitely many maps, $T, T^2, \dots, T^{N-1}$, and each of them is continuous and fixes $p$. So one finds one $\delta'$, at most as large as $\delta$ and $\varepsilon$, such that all of them carry the points closer than $\delta'$ to points closer than $\varepsilon$.
:::

:::atom top.fixed.common-time | A common time
Let $T$ be a continuous map of a metric space to itself with the fixed point $p$. If there is $\delta > 0$ such that for every $\varepsilon > 0$ there is *one* time $N$ from which on all orbits that start closer than $\delta$ to $p$ are closer than $\varepsilon$ to it, then $p$ is asymptotically stable.

If some closed ball around $p$ is [compact](/read/dev.top.compact.three-forms.one-more-axis), the converse holds as well.
:::

Why does the converse hold? Each point of a small compact ball needs some time to come so near to $p$ that stability holds it there. Points close to it need no more time, by continuity. Finitely many such neighbourhoods cover the ball, so finitely many times are enough, and the longest of them serves for all. Here stability is needed: once a point has come near enough, it stays near, and so do its neighbours. At the gate this fails, and there the times have no longest one.

::drills time

## In the plane

What about steps in the plane, or motions without steps? There one can go round. Put the track into the plane as a circle, and let all points outside and inside drift towards the circle while they run. Then everything except the centre tends to the gate, and [the gate still does not hold what is near][^plane].

[^plane]: ![plane]
  In polar coordinates $r' = r(1 - r)$ and $\theta' = 1 - \cos\theta$. Everything comes to the point $(1, 0)$, and what starts a little above it goes all the way round.

This is an example of a differential equation, and it has infinitely many derivatives away from the centre. Smoothness does not help. [The refuted claim and its example](/atom/ana.plane-flows.false-attracting)

So in the plane *stable* and *attracting* have to be proved separately, or one proves something that contains both. [What do the eigenvalues promise?](/read/dev.top.fixed.eigenvalues.beyond-a-million)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To hold and to attract are two things. $-x$ holds and does not attract. The gate of the round track attracts and does not hold.
- On the line a continuous step that attracts also holds. The way back would lead over another resting point, and by the intermediate value theorem somebody would be caught there.
- To arrive is a promise to each point. To hold what is near one needs a common time.
:::

## Problems

:::write smooth proof | Without the corner
The step of the runners has the slope $\frac32$ just after the gate and $\frac12$ just before it. Show that $T(x) = x + \frac1{10}(1 - \cos 2\pi x)$ has the same two properties on the circle and no corner: every orbit tends to the gate, and the gate is not stable.
+++ hint
Show first that $T$ increases on $[0, 1]$. How long is a step at most?
+++
The slope is $1 + \frac\pi5\sin 2\pi x > 0$, since $\frac\pi5 < 1$. At $0$ and $1$ it has the same value $1$, so there is no corner. For $0 < x < 1$ we have $x < T(x) < T(1) = 1$. So the orbit climbs and stays below $1$. Its limit is a point with $T(x) = x$ and $0 < x \le 1$, so it is $1$, the gate.

A step has at most the length $\frac15$. An orbit that starts at a small $x > 0$ and tends to $1$ therefore cannot jump over the interval from $\frac14$ to $\frac34$. At some time its distance from the gate is at least $\frac14$, however small $x$ was.
:::

:::write not-continuous proof | One jump is enough
Find a step $f : \mathbb R \to \mathbb R$ with $f(0) = 0$ that is not continuous, such that every orbit tends to $0$ but $0$ is not stable.
+++ hint
Send small points far away, and bring far points home.
+++
Let $f(x) = 1$ for $0 < |x| < 1$, and $f(x) = 0$ for $x = 0$ and for $|x| \ge 1$. Each orbit is at $0$ after at most two steps. But a point as near to $0$ as you like goes to $1$ first.
:::

:::write order proof | Keep the order
Let $f : \mathbb R \to \mathbb R$ be continuous and increasing, with $f(0) = 0$ and $f(x) < x$ for $0 < x < \delta$, $f(x) > x$ for $-\delta < x < 0$. Show without any house that $0$ is stable and attracting.
+++ hint
On which side does the orbit of $x > 0$ stay?
+++
Let $0 < x < \delta$. As $f$ does not reverse the order, $0 = f(0) \le f(x) < x$. So the orbit falls and stays at least $0$. It has a limit $l$ with $0 \le l < \delta$, and by continuity $f(l) = l$. So $l = 0$. The orbit is never further from $0$ than its start. For $x < 0$ the same holds with the sides exchanged. So $0$ is attracting, and it is stable with $\delta' = \min(\delta, \varepsilon)$.
:::

::problem x.top.fixed.every-second-step
