---
id: dev.top.loops.group.forget-the-timetable
title: Why do loops form a group?
status: draft
commission: the reading "why-loops-form-group" of the inquiry "loops-first" in docs/proposals/levels
mathematics: dev.top.loops.group.forget-the-timetable/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Choose a point $b$ of a space $X$. A *loop* at $b$ is a walk that begins and ends at $b$ and takes the time $1$. Two loops can be joined: go through the first one and then through the second, each at double speed, so that everything again takes the time $1$.

Now join three loops $\alpha$, $\beta$, $\gamma$. In $(\alpha \cdot \beta) \cdot \gamma$ one has finished $\alpha$ and $\beta$ after half of the time. In $\alpha \cdot (\beta \cdot \gamma)$ one has finished only $\alpha$. *These can be two different walks.* On the circle let $\alpha$ go round once evenly, and let $\beta$ and $\gamma$ stand still. After a quarter of the time the first walk is home, and the second one is opposite. Now let any loop follow after this $\alpha$. After half of the time the joined walk is home, and $\alpha$ alone is opposite. So no loop changes nothing when it is joined, not even standing still. And after a quarter of the time the joined walk is opposite. So no loop that follows, not even the way back, turns the whole into standing still.

So as a rule none of the laws of [a group][^group] holds for loops.

[^group]: Brackets do not matter, there is an element that changes nothing, and each element has an inverse.

:::write guess line | How much may be ignored?
If loops count as the same when one can be deformed into the other, all these laws will hold. What must such a deformation be able to do? And what should it not be allowed to do?
:::

## Too much freedom

Think of the loop as a string. It lies in $X$, and both ends are at $b$. Pull it in: at the time $t$ of the deformation let only the part of the walk up to the place $1 - t$ be left,
$$\text{the walk } s \mapsto \alpha((1 - t) s).$$
At $t = 0$ this is $\alpha$, and at $t = 1$ nobody moves. So *every* walk can be deformed into standing still at its beginning. If this is allowed, all loops at $b$ count as the same.

:::pause
What happens during this deformation to the ends of the string?
+++
The beginning stays at $b$. The end is at the place $\alpha(1 - t)$, and it moves back along the whole walk. At times in between, the walk is in general not a loop.
:::

So we forbid it. [*Both ends must stay where they are.*][^fixed]

:::atom top.loops.group | Loops up to deformation
A *path* from $a$ to $b$ in $X$ is a continuous map $\alpha$ from $[0, 1]$ to $X$ with $\alpha(0) = a$ and $\alpha(1) = b$. Two paths from $a$ to $b$ are *homotopic* if there is a continuous map $H$ from the square to $X$ with $H(s, 0) = \alpha(s)$, $H(s, 1) = \beta(s)$, $H(0, t) = a$ and $H(1, t) = b$ for all $s$ and $t$.

The classes $[\alpha]$ of homotopic loops at $b$ form the set $\pi_1(X, b)$.
:::

One may speak of classes, for every path is homotopic to itself, by a deformation in which nothing happens. A deformation can be run backwards. And two deformations, from $\alpha$ to $\beta$ and from $\beta$ to $\gamma$, can be run one after the other, each at double speed. They agree in the middle, and the ends stay where they are.

[^fixed]: When we [counted turns](/read/dev.top.loops.degree-homotopy.four-bearings), the beginning of a loop was allowed to move, together with its end. Here it is not. What difference this makes we shall see at the end.

## Only the timetable

The walks $(\alpha \cdot \beta) \cdot \gamma$ and $\alpha \cdot (\beta \cdot \gamma)$ follow the same route with different timetables. A timetable is a continuous function $\varphi$ from $[0, 1]$ to $[0, 1]$ with $\varphi(0) = 0$ and $\varphi(1) = 1$. It says which place of the route is reached at which time.

*Average the timetables.* The function $(1 - t) \varphi(s) + t s$ is a timetable for each $t$. So
$$H(s, t) = \alpha \bigl( (1 - t) \varphi(s) + ts \bigr)$$
is a homotopy from $\alpha \circ \varphi$ to $\alpha$, and the ends stay where they are.

Look at where this takes place. *The averages are taken in the interval, not in the space.* In $X$ there may be holes everywhere. No average of points of $X$ is needed, for the string never leaves its route.

::live top-loops/timetable

So the first two laws hold for classes. [Brackets do not matter][^strips], and joining with standing still changes nothing.

[^strips]: ![strips]
  The square of a homotopy from $(\alpha \cdot \beta) \cdot \gamma$, below, to $\alpha \cdot (\beta \cdot \gamma)$, above. In each strip one walks through one of the three loops. Here the times at which the loops change move evenly, so the borders are straight. If one averages the timetables, the right border is slightly bent.

:::pause
The third law speaks about $\alpha$ followed by the same way back, $\overline\alpha$. Which deformation makes this disappear? Think of the string.
+++
Pull in the string *at its far end*. At the time $t$ go only up to the place $1 - t$, and then turn back. Now both ends stay at $b$, and at each moment one has a loop. For $t = 1$ nobody moves.
:::

This is the forbidden pulling from before. *With a way back it is allowed*, and it proves the last law.

:::atom top.loops.group-laws | Loops form a group
For homotopic $\alpha \simeq \alpha'$ and $\beta \simeq \beta'$ also $\alpha \cdot \beta \simeq \alpha' \cdot \beta'$. With the product $[\alpha] [\beta] = [\alpha \cdot \beta]$ the set $\pi_1(X, b)$ is a group. The neutral element is the class of standing still, and $[\alpha]^{-1} = [\overline\alpha]$.
:::

It is called the *fundamental group* of $X$ at $b$. [A continuous map][^maps] $f$ from $X$ to $Y$ sends loops to loops and homotopies to homotopies. So it gives a homomorphism $f_*$ from $\pi_1(X, b)$ to $\pi_1(Y, f(b))$, with $f_*[\alpha] = [f \circ \alpha]$.

[^maps]: Paths between different points can be joined too, if the one begins where the other ends. The laws hold for their classes. With the points as objects and the classes of paths with fixed ends as arrows one gets a [groupoid](/atom/cat.maps.groupoid) in place of a group.

::drills which-law

## The circle

In a convex part of the plane any two loops at $b$ are homotopic: average the places. So the group has only one element. On the circle one can average the *angles*.

Let $\alpha$ and $\beta$ be loops at $b$ on the circle, with the same first angle $x$. If both turn $n$ times, both angles end at $x + n$. So the averages of the two angles all begin at $x$ and end at $x + n$, and they give a homotopy with fixed ends. If two loops are homotopic, they turn equally often, as we know. And if one joins two loops, the angle of the second goes on where that of the first ended.

:::atom top.turns.circle-integers | The circle
$[\alpha] \mapsto \deg \alpha$ is an isomorphism from $\pi_1(S^1, b)$ to the group of the whole numbers.
:::

:::pause
A loop on the circle turns three times forwards, then five times back, then twice forwards. Is it homotopic to standing still? How can one see the homotopy?
+++
Yes, for $3 - 5 + 2 = 0$. Its angle is a function on $[0, 1]$ that begins and ends at $x$. Pull its graph straight to the constant $x$.
:::

## Another base point

What if we choose another point $a$? If a path $\gamma$ leads from $a$ to $b$, each loop $\alpha$ at $a$ gives a loop at $b$: go back along $\gamma$, run through $\alpha$, and [return along $\gamma$][^lasso].

[^lasso]: ![lasso]
  A loop at $a$ becomes a loop at $b$, with a handle.

:::atom top.loops.base-point | The way matters a little
$T_\gamma[\alpha] = [\overline\gamma \cdot \alpha \cdot \gamma]$ is an isomorphism from $\pi_1(X, a)$ to $\pi_1(X, b)$. For another path $\delta$ from $a$ to $b$ one has $T_\delta(x) = g^{-1} \, T_\gamma(x) \, g$ with $g = [\overline\gamma \cdot \delta]$.
:::

So if any two points of $X$ are joined by a path, we may speak of *the* group of $X$, but only up to isomorphism. If the group is commutative, $g^{-1} x g = x$, and the way does not matter at all.

Now we can answer the last question. *What if the beginning may move during the deformation?* Let it move along the path $\gamma$, from $a$ to $b$. The whole motion is a map from a square. Two sides of the square are the loops $\alpha$ and $\beta$, and the two others are both $\gamma$. In the square itself one can deform the way "below and then up" into the way "up and then above". So $\alpha \cdot \gamma \simeq \gamma \cdot \beta$.

:::atom top.turns.free-homotopy | If the beginning may move
A loop $\alpha$ at $a$ can be deformed into a loop $\beta$ at $b$ with a moving beginning if and only if $[\beta] = [\overline\gamma \cdot \alpha \cdot \gamma]$ for some path $\gamma$ from $a$ to $b$. For $a = b$ this says that $[\alpha]$ and $[\beta]$ are conjugate in the group.
:::

On the circle the group is commutative, and conjugate elements are equal. So there it made no difference. [In other spaces it does.](/read/dev.top.turns.two-nails.picture-on-two-nails)

:::recall guess
Did you allow that the timetable changes? Without this not even the associative law holds. And did you forbid that one end moves alone? Otherwise every walk could be pulled in to its beginning, and all loops at $b$ would be the same. If both ends move together, so that every stage is a loop, something is remembered, for example the number of turns on the circle.
:::

::drills move-the-base

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Loops at a point form a group if one counts loops as equal that can be deformed into each other with fixed ends.
- Two walks along the same route with different timetables are homotopic. One averages the timetables, and this works in every space.
- A way out and the same way back can be pulled in. If the end were free to move while the beginning stays, every path could be pulled in to its beginning, and all loops at the same point would count as equal.
- For the circle the group is the group of the whole numbers.
- A path to another base point gives an isomorphism of the two groups. Two such paths give isomorphisms that differ by a conjugation in the second group.
:::

## Problems

:::write clock-that-runs-on proof | A clock that runs on
Let walks last as long as they like. A *walk* at $b$ is a pair $(r, \alpha)$ of a number $r \ge 0$ and a continuous map $\alpha$ from $[0, r]$ to $X$ with $\alpha(0) = \alpha(r) = b$. To join $(r, \alpha)$ and $(q, \beta)$, first follow $\alpha$ for the time $r$, and then $\beta$ for the time $q$. The result lasts $r + q$.

(a) Show that brackets do not matter, and that there is a walk that changes nothing if it is joined to another. Here equal means equal, not homotopic.

(b) Which walks have an inverse?

(c) Let $\Phi(r, \alpha)$ be the class of the loop $s \mapsto \alpha(rs)$ in $\pi_1(X, b)$. Show that $\Phi$ respects products, and that each element of the group is a value of $\Phi$.

(d) What has one gained with this clock, and what not?
+++ hint
For (b), how long does a product last?
+++
(a) Both $(uv)w$ and $u(vw)$ follow $u$, then $v$, then $w$, each at its own speed, and last as long as all three together. The walk with $r = 0$ changes nothing.

(b) Only this one. If $wv$ is the walk of duration $0$, the durations of $w$ and $v$ add up to $0$, and neither is negative. So both are $0$, and there is only one walk of this duration.

(c) If $r + q = 0$, both walks have the duration $0$, and $\Phi(w)$, $\Phi(v)$ and $\Phi(wv)$ are all neutral. Otherwise let $\sigma$ be the loop on $[0, 1]$ that belongs to the product $wv$ of $w = (r, \alpha)$ and $v = (q, \beta)$. It reaches the end of $\alpha$ at the time $\frac r{r + q}$. The product of the loops of $w$ and $v$ follows the same route, but it is there at the time $\frac12$. So it is $\sigma \circ \varphi$ with the timetable that is linear from $0$ to $\frac12$ and from $\frac12$ to $1$, with $\varphi(\frac12) = \frac r{r + q}$. Hence both are homotopic. Each loop on $[0, 1]$ is a walk with $r = 1$, so all classes occur.

(d) The first two laws hold without any deformation. The third does not: a walk of positive duration has no inverse, for time is never given back. One gets inverses by passing to classes, as $\Phi$ does. There the way back is an inverse, because a way out and back can be pulled in with fixed ends.
:::

:::write memory proof | From memory
Prove that the classes of homotopic loops at a point $b$ of a space $X$ form a group. Show first that a product of classes is well defined.
+++ hint
Two lemmas do almost everything: a change of the timetable, and pulling in a way out and back.
+++
*Well defined.* If $H$ is a homotopy from $\alpha$ to $\alpha'$ and $K$ one from $\beta$ to $\beta'$, both with fixed ends, then for each $t$ first run through $H(\cdot, t)$ and then through $K(\cdot, t)$, each at double speed. In the middle both are at $b$. So this is continuous and a homotopy from $\alpha \cdot \beta$ to $\alpha' \cdot \beta'$.

*Timetables.* Let $\varphi : [0, 1] \to [0, 1]$ be continuous with $\varphi(0) = 0$ and $\varphi(1) = 1$. Then $H(s, t) = \alpha((1 - t) \varphi(s) + ts)$ is a homotopy with fixed ends from $\alpha \circ \varphi$ to $\alpha$.

*Associative.* $(\alpha \cdot \beta) \cdot \gamma$ is $\alpha \cdot (\beta \cdot \gamma)$ with another timetable: $\varphi$ is linear between the values $\varphi(0) = 0$, $\varphi(\frac14) = \frac12$, $\varphi(\frac12) = \frac34$, $\varphi(1) = 1$.

*Neutral element.* Let $c$ be the constant loop. $c \cdot \alpha$ is $\alpha$ with the timetable that is $0$ up to $\frac12$ and then $2s - 1$, and $\alpha \cdot c$ is $\alpha$ with $\min(2s, 1)$.

*Inverses.* Let $H(s, t)$ be $\alpha(2s(1 - t))$ for $s \le \frac12$ and $\alpha((2 - 2s)(1 - t))$ for $s \ge \frac12$. Both agree at $s = \frac12$. For $t = 0$ this is $\alpha \cdot \overline\alpha$, for $t = 1$ it is constant, and the ends are $\alpha(0) = b$ for all $t$. For $\overline\alpha \cdot \alpha$ exchange $\alpha$ and $\overline\alpha$.
:::

:::write all-ways-agree proof | When all ways agree
Let $X$ have at least one point, and let any two points of $X$ be joined by a path. Show that the following say the same.

(i) For any two points $a$ and $b$, any two paths from $a$ to $b$ are homotopic with fixed ends.

(ii) For some point $b$ the group $\pi_1(X, b)$ has only one element.

(iii) Every continuous map from the circle to $X$ extends to a continuous map from the closed disc to $X$.
+++ hint
From two paths with the same ends one can make a loop.
+++ hint
For (iii), a map on the disc gives a deformation of the rim to the centre, during which the beginning may move.
+++
*From (i) to (ii).* Take $a = b$. Every loop is homotopic to the constant one.

*From (ii) to (i).* The groups at all points are isomorphic to that at $b$, so all have one element. Let $\alpha$ and $\beta$ lead from $a$ to $b'$. Then $\alpha \cdot \overline\beta$ is homotopic to standing still at $a$, so $[\alpha] = [\alpha \cdot \overline\beta \cdot \beta] = [\beta]$.

*From (ii) to (iii).* Let $f$ be a map from the circle, and $\alpha(s) = f(e(s))$, a loop at $a = f(1)$. It is homotopic to a constant loop, by a map $H$ with $H(0, t) = H(1, t) = a$ and $H(s, 1) = a$. So $F(r \, e(s)) = H(s, 1 - r)$ is well defined on the disc, also at the centre. It is continuous. For let $q(s, r) = r \, e(s)$, a map from the square onto the disc. The square is compact, so $q$ sends closed sets to compact sets, and these are closed in the disc. If $C$ is a closed subset of $X$, then $(F \circ q)^{-1}(C)$ is closed in the square, since $F \circ q$ is the continuous map $(s, r) \mapsto H(s, 1 - r)$. And $F^{-1}(C)$ is its image under $q$, since $q$ reaches every point. So $F^{-1}(C)$ is closed. And $F = f$ on the rim.

*From (iii) to (ii).* Let $\alpha$ be a loop at $b$, and let $f$ be the map of the circle with $f(e(s)) = \alpha(s)$. If $F$ extends it to the disc, then $(s, t) \mapsto F((1 - t) e(s))$ deforms $\alpha$ into a constant loop with a moving beginning. So $[\alpha]$ is $T$ of a neutral element for some isomorphism $T$ that belongs to a path. Hence it is neutral.
:::
