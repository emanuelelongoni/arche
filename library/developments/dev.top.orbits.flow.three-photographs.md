---
id: dev.top.orbits.flow.three-photographs
title: What changes when time does not come in steps?
status: draft
commission: the reading "flow" of the inquiry "first-orbits" in docs/proposals/levels
checks: dev.top.orbits.flow.three-photographs/checks/
mathematics: dev.top.orbits.flow.three-photographs/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A lamp moves in a dark room. The law of its motion never changes: from any place at which the lamp may be, it always goes on in the same way. Three photographs are taken, one now, one after $1$ second and one after $\sqrt2$ seconds. All three show the lamp at the same place.

:::write guess line
What did the lamp do between the photographs? Would you say the same if the third had been taken after $\frac32$ seconds?
:::

## A law without steps

Let $\varphi_t(x)$ be the place at which the lamp is $t$ seconds after it was at $x$. If one lets it move for $t$ seconds and then for another $s$ seconds, this is the same as $s + t$ seconds at once. So
$$\varphi_0(x) = x, \qquad \varphi_s\bigl(\varphi_t(x)\bigr) = \varphi_{s+t}(x).$$
If this holds for all times $s$ and $t$, negative ones as well, and if $\varphi_t(x)$ depends continuously on $t$ and $x$ together, we call $\varphi$ a *flow*. A differential equation $x' = f(x)$ gives a motion of this kind if every start has exactly one solution, if this solution lasts for all times, and if it depends continuously on the time and the start together. The law then holds because a solution that starts later is again a solution.

From here on the lamp moves in a *Hausdorff space*. This means that two different places have neighbourhoods without a common point. In a metric space this is always so.

:::pause examples
Which flows are these: $\varphi_t(x) = x + t$ on the circle of the length $1$, and $\varphi_t(x) = e^tx$ on the line? What do the single points do?
+++
In the first all points run round the circle, and each is back after $1$ second.

In the second $0$ stays where it is. All other points move away from $0$ for ever, and they never come back. One checks $e^se^tx = e^{s+t}x$.
:::

Note one difference from the steps that we had so far. A flow can be run backwards: $\varphi_{-t}$ undoes $\varphi_t$. So two points never meet, and there are no [tails](/read/dev.top.orbits.tail-and-cycle.one-by-fifty-six).

## The times of return

Let us collect all times at which the lamp is back at $x$:
$$G = \bigl\{t \in \mathbb R : \varphi_t(x) = x\bigr\}.$$
We know that $0$, $1$ and $\sqrt2$ belong to $G$.

:::pause group
Suppose that $s$ and $t$ belong to $G$. Show that $s + t$ and $s - t$ do as well.
+++
If the lamp is back after $t$ seconds, then from there it is back after another $s$ seconds: $\varphi_{s+t}(x) = \varphi_s(\varphi_t(x)) = \varphi_s(x) = x$.

From $\varphi_t(x) = x$ one gets $x = \varphi_{-t}(x)$ by going back $t$ seconds. So $-t$ belongs to $G$, and then $s - t$ too.
:::

So $\sqrt2 - 1 \approx 0.414$ is a time of return, one that no photograph has shown. And now one can go on: all numbers $m + n\sqrt2$ with whole $m$ and $n$ are times of return.

::live top-orbits/returns

:::pause powers
Look at the powers of $\sqrt2 - 1$. Are they times of return? What do they tell us?
+++
$(\sqrt2 - 1)^2 = 3 - 2\sqrt2$ is of the form $m + n\sqrt2$, and if one multiplies two numbers of this form, one gets such a number again. So all powers of $\sqrt2 - 1$ belong to $G$. As $\sqrt2 - 1 < \frac12$, they become as small as one likes.

So there are times of return $g > 0$ as small as one likes. With $g$ all multiples of $g$ belong to $G$. Hence every interval of time, however short, contains a time of return.
:::

The lamp is at $x$ at moments that come near every moment. And it moves continuously. So it is at $x$ all the time: it has not moved at all.

With $\frac32$ in place of $\sqrt2$ this argument breaks down.

:::pause three-halves
Which times of return follow from $1$ and $\frac32$? Describe a motion of the lamp that agrees with the photographs.
+++
The numbers $m + \frac32n$ are the multiples of $\frac12$. The smallest one that is positive is $\frac12$, and nothing smaller follows. The lamp may run round a circle, once in half a second. It may also run round $3$ times, or any whole number of times, in half a second.
:::

::drills times

## Three kinds of motion, and no more

What did we use about the numbers $1$ and $\sqrt2$? The set $G$ is a subgroup of $\mathbb R$, and it is closed: if the times $t_n$ belong to $G$ and converge to $t$, then $\varphi_{t_n}(x) = x$ converges to $\varphi_t(x)$ and to $x$. In a Hausdorff space a sequence has at most one limit, so $\varphi_t(x) = x$. There are not many such sets.

:::write closed-groups proof | The closed groups of numbers
Let $G$ be a closed subgroup of $\mathbb R$. Show that $G$ is $\{0\}$, or all of $\mathbb R$, or consists of the multiples of one number $p > 0$.
+++ hint
Does $G$ contain positive numbers as small as one likes?
+++
Suppose that $G \ne \{0\}$. Then it contains a positive number, since with $t$ it contains $-t$.

If $G$ contains positive numbers as small as one likes, their multiples come near every number. As $G$ is closed, $G = \mathbb R$.

Otherwise there is a gap: no member of $G$ lies between $0$ and some $\delta > 0$. Two members of $G$ are then at least $\delta$ apart, since their difference is a member. So there is a smallest positive member $p$. Let $t$ belong to $G$, and let $np$ be the greatest multiple of $p$ with $np \le t$. Then $t - np$ belongs to $G$ and is less than $p$. So it is $0$.
:::

[So a point under a flow has only three possibilities.][^kinds] It rests for ever. Or it goes round, always with the same least period $p$. Or it is never twice at the same place.

[^kinds]: ![kinds]
  A resting point, a round trip, and a way that never meets itself.

In the second case the orbit is a circle. More exactly, going along the orbit for the time from $0$ to $p$ describes each of its places once, and at the end one is back at the beginning.

:::atom top.orbits.three-orbits | Three kinds of orbits
Let $\varphi$ be a flow on a Hausdorff space and $x$ a point. Exactly one of these is true: $x$ is fixed; or there is a $p > 0$ such that $\varphi_s(x) = \varphi_t(x)$ exactly if $s - t$ is a multiple of $p$, and the orbit is homeomorphic to a circle; or $\varphi_s(x) \ne \varphi_t(x)$ for all $s \ne t$.
:::

In the third case the lamp never comes back *exactly*. It may still come as close as one likes, again and again. For example, on the surface of a ring one can go round in both directions at once, with speeds whose quotient is not a fraction. [Such a way never closes, and it comes near every place of the surface.][^winding]

[^winding]: Measure both directions in turns, up to whole turns, and let the lamp be at $(t, \alpha t)$ at the time $t$, with $\alpha$ irrational. If it were back at a time $t \ne 0$, then $t$ and $\alpha t$ would both be whole, and $\alpha$ would be a fraction.
  Now let $(u, v)$ be any place. At the times $t = u + n$ with whole $n$ the first number is exactly right. The second is $\alpha u + \alpha n$. The numbers $\alpha n + m$ with whole $n$ and $m$ form a group. It is not made of the multiples of one number, since $1$ and $\alpha$ have an irrational quotient. So it has positive members as small as one likes, and its members come as near to $v - \alpha u$ as one likes.

## Which steps are photographs of a flow?

If one looks at a flow only once a second, one sees the step $T = \varphi_1$. The film shows a system in steps. Can every reversible step be filmed in this way?

:::pause roots
Let $T = \varphi_1$. Find a map $S$ with $S \circ S = T$. And let $x$ be a point with $T^2(x) = x$ and $T(x) \ne x$. Is it the only one, together with $T(x)$?
+++
$S = \varphi_{1/2}$: half a second twice is one second.

No. Under the flow $x$ is back after $2$ seconds, and it is not at rest. So its orbit is a circle. All points of this circle have the same times of return as $x$. So they all come back after two steps and not after one. There are infinitely many of them.
:::

:::atom top.orbits.step-of-a-flow | What the steps of a flow have in common
Let $\varphi$ be a flow on a Hausdorff space and $T = \varphi_1$. For every $m \ge 1$ there is a homeomorphism $S$ with $S^m = T$. If $T$ has a point with the least period $n \ge 2$, then the orbit of this point under the flow is a circle, and all points of the circle have the least period $n$ under $T$. So there are infinitely many of them.
:::

So a step with exactly one cycle of two points does not come from a flow, however smooth it is.

:::pause mirror
Every point of the line except $0$ has the least period $2$ under $T(x) = -x$. So there are infinitely many. Is $T$ a photograph of a flow on the line?
+++
No. The point $1$ would have to move continuously to $-1$ within one second. On the line it would pass $0$ on its way, say at the time $s$, so $\varphi_s(1) = 0$. But $0$ is a resting point of $T$. From $\varphi_s(-1) = \varphi_s(\varphi_1(1)) = \varphi_1(\varphi_s(1)) = T(0) = 0$ one sees that $-1$ would be at $0$ at the same time. Two points would have met, and this is impossible under a flow.
:::

[In the plane there is room.][^room] There $x \mapsto -x$ is a half turn, and turning the plane is a flow. So whether a step can be filmed depends on the space in which it takes place.

[^room]: ![room]
  On the line $1$ and $-1$ would have to pass through each other. In the plane they walk round.

::drills film

:::recall guess
This was your guess about the lamp. Compare:
:::

With $1$ and $\sqrt2$ the lamp did not move. With $1$ and $\frac32$ it may have run round, with a period of $\frac12$ second or a part of it like $\frac14$ or $\frac16$, or it may have rested as well. What decides is whether the quotient of the two times is a fraction.

:::write whole-proof proof | The lamp, with nothing in front of you
Let $\varphi$ be a flow on a metric space and $\varphi_1(x) = \varphi_a(x) = x$ with an irrational number $a$. Prove that $\varphi_t(x) = x$ for all $t$.
+++ hint
Among the numbers $0, a, 2a, \dots, Na$, taken without their whole parts, two are close together.
+++
Let $G$ be the set of all $t$ with $\varphi_t(x) = x$. With $s$ and $t$ it contains $s + t$ and $-t$. So it contains all $m + na$ with whole $m$, $n$.

Let $N \ge 1$. Take away from each of the numbers $0, a, 2a, \dots, Na$ its whole part. This gives $N + 1$ numbers of $G$ from $0$ up to, but without, $1$. Divide this interval into $N$ parts of the length $\frac1N$. Two of the numbers lie in the same part, so their difference $g$ belongs to $G$ and $|g| < \frac1N$. It is not $0$, for otherwise $ka$ would be whole for some $k \ge 1$, and $a$ would be a fraction.

The multiples of $g$ belong to $G$, and each $t$ has a distance of less than $\frac1N$ from one of them. So for every $t$ there are $t_N$ in $G$ with $t_N \to t$. By continuity $\varphi_t(x) = \lim \varphi_{t_N}(x) = x$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The times of return form a group, and by continuity a closed one. There are only three kinds of closed groups of numbers, and so only three kinds of motion.
- Two return times whose quotient is not a fraction mean rest.
- A flow has no tails, and two points never meet.
- The steps of a flow have roots, and their cycles with two or more points come in whole circles.
- To show that something is *not* the step of a flow, look for a cycle of two or more points that stands alone among the cycles of its length, or for two points that would have to meet.
:::

## Problems

::problem x.top.orbits.two-photographs

:::write filming proof | Film it
Find a flow on the line whose step $\varphi_1$ is

(a) $x \mapsto 2x + 1$,

(b) $x \mapsto x^3$.

Then show that no flow on the line has a point that goes round, whatever its step is.
+++ hint
(a) Which point rests? Measure from there. (b) $T^n(x) = x^{3^n}$. For the last part: a round trip is at its rightmost place at some time.
+++
(a) The point $-1$ rests, and $2x + 1 = 2(x + 1) - 1$. So let $\varphi_t(x) = 2^t(x + 1) - 1$. Then $\varphi_s(\varphi_t(x)) = 2^s \cdot 2^t(x + 1) - 1 = \varphi_{s+t}(x)$, and $\varphi_1(x) = 2x + 1$.

(b) For $x \ge 0$ let $\varphi_t(x) = x^{3^t}$, and let $\varphi_t(-x) = -\varphi_t(x)$. From $\bigl(x^{3^t}\bigr)^{3^s} = x^{3^{s+t}}$ one gets the law of a flow, and $\varphi_1(x) = x^3$. It is continuous, also at $0$: when $t$ stays bounded, $3^t$ stays above a positive number, and so $x^{3^t}$ goes to $0$ with $x$.

*No round trips.* Suppose that $x$ goes round with the least period $p$. The continuous function $t \mapsto \varphi_t(x)$ has a greatest value on the interval from $0$ to $p$, and since it repeats after $p$, this is its greatest value for all times. Let it be taken at the time $u$. Within less than half a period before and after $u$ it takes only smaller values, because no place is visited twice within one period. So by the intermediate value theorem some value a little below the greatest is taken once shortly before $u$ and once shortly after $u$. The two times are less than $p$ apart, and this contradicts that $p$ is the least period.
:::
