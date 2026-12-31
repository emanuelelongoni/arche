---
id: dev.top.orbits.map-of-systems.shadow-of-a-circle
title: When do two motions differ only in the names of the points?
status: draft
commission: the reading "same-motion" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.map-of-systems.shadow-of-a-circle/checks/
mathematics: dev.top.orbits.map-of-systems.shadow-of-a-circle/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Let $c(t) = 2t^2 - 1$. Start with some number $t$ and take three steps: $c(t)$, then $c(c(t))$, then $c(c(c(t)))$. For which $t$ are you back where you began?

Written out, this is an equation of degree eight:
$$128\,t^8 - 256\,t^6 + 160\,t^4 - 32\,t^2 - t + 1 = 0 .$$

:::write guess line
How many real solutions would you expect, and how would you look for them?
:::

The formula for quadratic equations does not help here directly. And yet the solutions of this equation fit on one line, and one can find them without looking at the equation at all. One only has to notice that on the numbers from $-1$ to $1$ the map $c$ is the shadow of a very simple motion on a circle. A shadow can come back even when the point on the circle has not.

## Other names

Take the four remainders $1, 2, 3, 4$ modulo $5$. The step multiplies by $2$ and takes the remainder. From $1$ one gets $1, 2, 4, 3, 1, \dots$ Now take the remainders $0, 1, 2, 3$ modulo $4$. The step adds $1$ and takes the remainder. From $0$ one gets $0, 1, 2, 3, 0, \dots$ One motion multiplies and the other adds, but as motions they are the same: four places, visited in a circle. The dictionary [is a power of two][^dictionary]: $h(k)$ is the remainder of $2^k$ modulo $5$. It leads from $0, 1, 2, 3$ to $1, 2, 4, 3$.

[^dictionary]: ![dictionary]
  Above, the step adds $1$. Below, it multiplies by $2$. One may first step and then translate, or first translate and then step.

What makes $h$ a good dictionary? If one first takes a step and then translates, one gets the same as if one first translates and then takes the step on the other side: $h(k + 1) = 2 \cdot h(k)$, modulo $5$. And $h$ is a bijection: every place on either side has exactly one name on the other. Nothing else is needed.

:::atom top.orbits.map-of-systems | Maps of systems
Let $T : X \to X$ and $S : Y \to Y$ be steps. A *map of systems* from $(X, T)$ to $(Y, S)$ is a map $h : X \to Y$ with $h(T(x)) = S(h(x))$ for all $x \in X$. If $h$ is a bijection, the two systems are called *conjugate*.
:::

One equation about a single step, and it holds for all later times by itself: $h(T^n(x)) = S^n(h(x))$. If $h$ is a bijection, one can also translate back, and then everything that can be said about the motion in $X$ can be said about the motion in $Y$, with other words.

:::pause logistic
Let $L(x) = 4x(1 - x)$. Show that $h(t) = \frac{1 - t}2$ translates $c$ into $L$.
+++
$L(h(t)) = 4 \cdot \frac{1 - t}2 \cdot \frac{1 + t}2 = 1 - t^2$, and $h(c(t)) = \frac{1 - (2t^2 - 1)}2 = 1 - t^2$. The map $h$ is a bijection of the line, and it leads the interval from $-1$ to $1$ onto the one from $0$ to $1$. So the two formulas are one motion.
:::

But a map of systems need not be a bijection. It may join points. If it still reaches all points of $Y$, one calls $(Y, S)$ a *factor* of $(X, T)$. This will be the more useful case.

## What a map may do to an orbit

Let us first look at the simplest systems of all. In one of them one only counts: the points are $0, 1, 2, \dots$, and the step adds $1$. Let $h$ be a map of systems from this one to any system $(X, T)$. If $h(0) = x$, then $h(1) = T(x)$, $h(2) = T(T(x))$, and so on. So $h$ is known as soon as one knows where $0$ goes, and $0$ may go anywhere. *A point is the same thing as a map out of counting*, and this map is the orbit of the point.

Now count on a round clock with $p$ hours, where the hour $p$ is the hour $0$.

:::pause clock
Take a map of systems from the clock with $p$ hours to $(X, T)$. To which points $x$ can it send the hour $0$? And how many such maps are there for each of these points?
+++
To those with $T^p(x) = x$, for the clock comes back to $0$ after $p$ steps, and its image must do the same. If this is so, $h(k) = T^k(x)$ does not depend on whether one calls an hour $k$ or $k + p$. So for each such $x$ there is exactly one map with $h(0) = x$. The map joins no two hours exactly if $p$ is the *least* number of steps after which $x$ is back.
:::

:::atom top.orbits.orbit-as-map | Points are maps
For each point $x$ of a system $(X, T)$ there is exactly one map of systems from the counting $0, 1, 2, \dots$ to $(X, T)$ that sends $0$ to $x$. The points with $T^p(x) = x$ correspond in the same way to the maps out of the clock with $p$ hours.
:::

So what can a map $h$ of systems do to an orbit that repeats? The orbit is [a tail and a cycle](/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six). It cannot tear the orbit, since the step is respected. It can only lay points on each other.

:::write shorter proof | Shorter, but not in any way you like
Let the orbit of $x$ have a tail of the length $t$ and a cycle of the length $p$. Show that the orbit of $h(x)$ also repeats, that its tail is at most as long, and that the length of its cycle divides $p$.
+++ hint
When do two times show the same point? What does this say after $h$?
+++
The times $t$ and $t + p$ show the same point of the orbit of $x$: $T^t(x) = T^{t+p}(x)$. Apply $h$. Then $S^t(h(x)) = S^{t+p}(h(x))$, so the orbit of $h(x)$ shows the same point at the times $t$ and $t + p$. By the theorem on tail and cycle this happens exactly if $t$ is at least the length of the new tail and $p$ is a multiple of the length of the new cycle. These are the two claims.
:::

:::atom top.orbits.what-maps-keep | What maps keep
A map of systems sends orbits onto orbits. A tail can only become shorter, and the length of a cycle can only be replaced by one of its divisors. If the map is injective, both lengths are kept.
:::

::drills maps

## The shadow of a circle

Back to $c(t) = 2t^2 - 1$. Where have you seen $2t^2 - 1$ before? In the formula
$$\cos 2\varphi = 2\cos^2\varphi - 1 .$$
If $t$ is the cosine of an angle, $c(t)$ is the cosine of twice the angle. So let the angle be $x$ full turns, and $h(x) = \cos 2\pi x$. The formula says $h(2x) = c(h(x))$. This is a map of systems, from [doubling on the circle][^shadow] to the step $c$. It is not a bijection. The angles $x$ and $-x$ have the same cosine, and no others do.

[^shadow]: ![shadow]
  Points of the circle and their shadows on the diameter. The fifths of a full turn go round in four steps. Their shadows need only two.

::live top-orbits/shadow

Let us try the smaller equation first, $c(c(t)) = t$. For $t = \cos 2\pi x$ it says that $4x$ and $x$ have the same cosine. So $4x$ is $x$ or $-x$, up to full turns.

:::pause two-steps
Find all $x$, and from them all solutions $t$ between $-1$ and $1$. Which solutions are fixed by $c$?
+++
$4x = x$ up to full turns says that $3x$ is whole: $x = 0, \frac13, \frac23$. And $4x = -x$ says that $5x$ is whole: $x = 0, \frac15, \frac25, \frac35, \frac45$. As $x$ and $-x$ give the same $t$, there remain $x = 0, \frac13, \frac15, \frac25$, that is
$$t = 1, \quad -\tfrac12, \quad \cos 72^\circ, \quad \cos 144^\circ .$$
$c(1) = 1$ and $c(-\frac12) = -\frac12$. The other two change places.
:::

These are four different solutions of an equation of degree four, so there are no others, nor any outside the interval.

Look at the fifths. On the circle the orbit is $\frac15, \frac25, \frac45, \frac35, \frac15, \dots$, a cycle of length four. Its image has length two, because $\frac45$ is $-\frac15$, and both have the same shadow. The third, too, lies on a cycle of length two, $\frac13, \frac23$, and has a single point as its shadow. The theorem allows a divisor of the old length, and here one sees where it comes from. *A cycle becomes shorter exactly if it contains two different points $x$ and $-x$*, for only such points have the same shadow.

:::recall guess
This was your guess about the equation. Compare:
:::

All eight solutions are real. After three steps the angle is multiplied by $8$, so $8x = x$ or $8x = -x$. That is, $7x$ or $9x$ is whole. Besides $0$ this gives six angles and eight angles, in pairs with the same cosine. So there are $1 + 3 + 4 = 8$ solutions, all between $-1$ and $1$. The last of the problems asks you to write them down.

::drills shadow

## Can one tell from outside?

Suppose that you cannot see the points of a system, but for each $n$ somebody tells you *how many points are back after $n$ steps*. A conjugacy does not change these numbers. So they can show that two systems are different.

:::pause doubling-tripling
Compare $x \mapsto 2x$ and $x \mapsto 3x$ on the circle. And compare $x \mapsto 2x$ on the circle with $c$ on the interval from $-1$ to $1$.
+++
$2x = x$ up to full turns has one solution, $0$. For $3x = x$ there are two, $0$ and $\frac12$. So the two are not conjugate.

One point of the circle is fixed under doubling, but $c$ has two fixed points, $1$ and $-\frac12$. So these are not conjugate either. The shadow is another motion, only closely related.
:::

Can they also show that two systems are the same? Suppose that two finite systems have the same number of points, and for each $n$ the same number of returns.

:::pause false-counts
Find two systems with three points each that have the same numbers of returns and are not conjugate.
+++
Let one of the three points be fixed. Either both others go straight to it, or one goes to the other and this one goes to the fixed point. In both systems exactly one point is back after $n$ steps, for every $n$. But only the second has a tail of the length $2$.
:::

For a finite system of known size the numbers of returns tell how many points lie on no cycle. But in general they do not tell how the tails are arranged. If the step is a bijection, there are no tails, and then the numbers say everything.

:::atom top.orbits.counts-decide | Counting returns
Let $X$ and $Y$ be finite sets with bijective steps $T$ and $S$. The systems are conjugate exactly if for each $n \ge 1$ as many points $x$ satisfy $T^n(x) = x$ as points $y$ satisfy $S^n(y) = y$.
:::

::drills counts

:::write whole-proof proof | The theorem, with nothing in front of you
Prove it. You may use that a bijection of a finite set consists of cycles only.
+++ hint
Which cycles contribute to the number of points that are back after $n$ steps, and how much?
+++ hint
Find the number of cycles of the length $1$ first, then of the length $2$, and so on.
+++
If $h$ is a conjugacy, then $T^n(x) = x$ exactly if $S^n(h(x)) = h(x)$. So $h$ pairs the points that are back after $n$ steps.

Now suppose that the numbers agree. Let $z_p$ be the number of cycles of $T$ with exactly $p$ points. A point on such a cycle is back after $n$ steps exactly if $p$ divides $n$. So the number of points that are back after $n$ steps is
$$\sum_{p \mid n} p\,z_p .$$
For $n = 1$ this is $z_1$. If $z_p$ is known for all $p < n$, the sum gives $n z_n$, and so $z_n$. Hence the numbers of returns determine all $z_p$, and $S$ has the same number of cycles of each length as $T$.

Pair the cycles of $T$ with those of $S$, always two of the same length. In a pair choose a point $x$ in the one and a point $y$ in the other, and let $h(T^k(x)) = S^k(y)$. This makes sense and is a bijection between the two cycles, because both have the same length. All points of $X$ lie on exactly one cycle, and so do those of $Y$. So $h$ is a bijection from $X$ to $Y$, and $h(T(z)) = S(h(z))$ holds for every point.
:::

For [permutations of the same points](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names) this is an old friend: two of them are conjugate exactly if their cycles have the same lengths. New is only the way in which the lengths are found, from outside.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two motions are the same up to names if a bijection turns the one step into the other. For this one checks a single step, at every point.
- A point is a map out of counting. A point that is back after $p$ steps is a map out of the clock with $p$ hours.
- Under a map of systems tails can become shorter and cycles can fold up. Nothing is torn.
- If a step looks complicated, look for a simple motion of which it is the shadow.
:::

## Problems

:::write no-square-root proof | No square root
Let $T$ be a bijection of a set with $6$ points that has one cycle with $4$ points and one with $2$. Is there a step $R$ with $R(R(x)) = T(x)$ for all $x$? Which bijections of finite sets have such a root?
+++ hint
$R$ is a map of systems from $(X, T)$ to itself. What does it do with the cycle of length $4$?
+++
There is none. $R$ commutes with $T$, for $R(T(x)) = R(R(R(x))) = T(R(x))$. And $R$ is a bijection, since $R \circ R$ is one. So it sends the only cycle with four points onto itself. On this cycle, whose points we call $0, 1, 2, 3$ with $T(k) = k + 1$, we have $R(k) = R(0) + k$. So $R(R(k)) = 2R(0) + k$, and $2R(0)$ should be $1$ modulo $4$. This is impossible.

In general there is a root exactly if for each even $p$ the number of cycles with $p$ points is even. If $p$ is odd, $R(k) = k + \frac{p+1}2$ is a root on a cycle. Two cycles with $p$ points each are joined by a root that jumps to and fro between them: from $k$ in the first to $k$ in the second, and from there to $k + 1$ in the first. Conversely let $p$ be even. As above, no cycle with $p$ points is sent onto itself. $R$ sends cycles onto cycles of the same length, and $R \circ R = T$ sends each to itself. So the cycles with $p$ points fall into pairs.
:::

:::write factor-of-doubling proof | Multiplying by three
Let $h(x) = 3x$ on the circle. Show that $h$ is a map of systems from doubling to doubling. Find a point with a cycle of length $6$ whose image has a cycle of length $3$, and one with a cycle of length $2$ whose image is fixed. Can the image of a point with a tail lose its tail?
+++
$h(2x) = 6x = 2h(x)$. The least $p \ge 1$ for which $q$ divides $2^p - 1$ is $6$ for $q = 9$, $3$ for $q = 7$ and $6$ for $q = 21$. So $\frac1{21}$ has a cycle of the length $6$, and its image $\frac17$ one of the length $3$. And $\frac13$ has a cycle of the length $2$, while its image is $0$.

A tail is not lost here. A point with a tail has an orbit that repeats, so it is a fraction. Write it as $\frac km$ in lowest terms. The length of the tail is the exponent of $2$ in $m$. In $\frac{3k}m$ only a factor $3$ can cancel, since $k$ and $m$ have no common factor. So the exponent of $2$ stays the same, and with it the length of the tail.
:::

::problem x.top.orbits.equation-of-degree-eight
